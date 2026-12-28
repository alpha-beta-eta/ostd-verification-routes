# 任务切换的规约：一个局部例子

[汇编的规约](asm-spec.md)从原则上讨论了能否给 OSTD 的全部汇编写出规约。本文挑一处
实际写出来：RISC-V 的任务切换 `context_switch`，以及调用它的
`switch_to_task`。这一处汇编只有 29 条指令，但它的规约离不开全局不变量，是高阶
一类里最典型的例子。本文顺带回答另一个问题：调度器能不能单独验证。

以下行号都对应 asterinas `2912c5390`。

## 结论

1. **能写明白，而且 Rust 一侧只需要一阶的线性令牌。** 本文用 Verus 写出了
   `context_switch` 在 Rust 一侧的规约，并验证了 `switch_to_task`、
   `after_switching_to` 和 `exit_current` 的模型（4 个函数通过）。五个变体各去掉
   一个前提，都验证失败，说明这些前提都起作用。高阶的部分（保存的上下文是一个
   代码指针加一段栈，恢复它就是继续执行一段 Rust 代码）被藏进一个抽象令牌
   `Suspended(t, k)`，它的含义只在机器码一层定义。这为 asm-spec 第 3 节“Rust 一侧
   多数是一阶”的判断提供了一个实例，但只是一例。
2. **全局不变量有三条，都能明确写出。** 一是每个任务的 `switched_to_cpu` 为
   `false` 时，它的上下文“停放”在这个原子变量里，谁都不能碰；二是 CPU-local 的
   `PREVIOUS_TASK_PTR` 恰好指向把本 CPU 切过来的那个任务；三是已退出的任务不会
   再被选中，这一条要由调度器保证。
3. **机器码一层需要 Iris 式的高阶断言。** `Suspended` 的定义里有“恢复后的代码
   满足某个最弱前置条件”，而那个前置条件又提到别的任务的 `Suspended`，必须用
   later 模态（`▷`）断开递归。规约本身写得出来；真正缺的是连接定理，即“编译后的
   Rust 代码满足它在 Rust 一侧的规约”能推出它在机器码一侧满足对应的最弱前置
   条件。
4. **写规约时看出三个依赖调度器的地方。** 调度器若交回已退出的任务，OSTD 会
   走到 `unreachable!()`；调度器若在让出时交回当前任务本身，CPU 会在关中断的状态
   下永远自旋；`gp` 寄存器在任务迁移后会变，这一点 Rust 侧碰巧安全。前两条是
   panic 或挂死，不是 UB。
5. **调度器在 No-UB 上可以单独验证，在 panic-free 上要写出调度器契约。** OSTD 的
   设计本意是对任意 safe 的调度器都 sound，`switched_to_cpu` 的运行时检查保证了
   这一点；kernel 的调度器 crate 禁止 unsafe。panic-free 和不挂死则依赖调度器的
   若干契约，目前都没有写成 `# Safety` 或规约。需要全局不变量的是 OSTD 内部的
   `switch_to_task`、任务上下文、内核栈、`CurrentTask` 和 RCU，而不是调度器。

## 1. 代码

`ostd/src/arch/riscv/task/switch.S` 的主体：

```asm
context_switch:        # (nxt: *const TaskContext, cur: *mut TaskContext)
  sd  ra, 0x68(a1)     # 把当前任务的 ra、sp、s0..s11 存进 cur
  sd  sp, 0x0(a1)
  sd  s0, 0x8(a1)      # ... s1 到 s11 同理
first_context_switch:  # (nxt: *const TaskContext)
  ld  ra, 0x68(a0)     # 从 nxt 恢复 ra、sp、s0..s11
  ld  sp, 0x0(a0)
  ld  s0, 0x8(a0)      # ...
  ret                  # 跳到 nxt 保存的 ra
```

Rust 一侧把它声明成 `extern "C"` 函数（`ostd/src/arch/riscv/task/mod.rs:76-80`）。
调用者 `switch_to_task`（`ostd/src/task/processor.rs:40-91`）依次做这些事：

1. 关中断，用 CAS 把下一个任务的 `switched_to_cpu` 从 `false` 改成 `true`，失败
   就自旋（`processor.rs:101-109`）；
2. 把 `CURRENT_TASK_PTR` 换成下一个任务，把旧值存进 `PREVIOUS_TASK_PTR`
   （`:54-57`）；
3. 调用 `context_switch`。它“返回”时，已经是很久以后另一个 CPU 把当前任务切回
   来了；
4. 调用 `after_switching_to`：取出 `PREVIOUS_TASK_PTR`，把那个任务的
   `switched_to_cpu` 置回 `false`（Release），再开中断（`:118-150`）。

新任务的上下文由 `TaskOptions::build` 准备：`ra` 是
`kernel_task_entry_wrapper`，`sp` 是内核栈顶减 16，其余寄存器为零
（`ostd/src/task/mod.rs:229-241`）。

## 2. Rust 一侧：用 Verus 写出的规约

模型在 [`routes/switch-spec/switch.rs`](../routes/switch-spec/switch.rs)。它不是
OSTD 代码本身，而是按 `processor.rs` 的控制流重写的模型，汇编和外部函数都是可信
规约。

### 三种令牌

| 令牌 | 含义 |
| --- | --- |
| `Running(t)` | 本 CPU 正在执行任务 t 的 Rust 代码，独占 t 的 `TaskContext` |
| `Suspended(t, k)` | t 的 `TaskContext` 保存着可以恢复的快照，恢复后做 k 规定的事；令牌拥有这块上下文内存和 t 内核栈上的活跃栈帧 |
| `IrqOff` | 本 CPU 的中断已关 |

`k` 有三种：`Fresh`（新建任务，恢复后进入 `kernel_task_entry`）、`InSwitch`
（在 `switch_to_task` 中保存，恢复后从 `context_switch` 返回）、`Exited`（在
`exit_current` 中保存，恢复后会走到 `unreachable!()`）。

### `context_switch` 的规约

```rust
fn context_switch(nxt: &Task, cur: &Task,
    Tracked(next): Tracked<Suspended>, Tracked(me): Tracked<Running>,
    Tracked(irq): Tracked<IrqOff>, Ghost(cont): Ghost<Cont>) -> (r: Tracked<Resumed>)
  requires
    next.task() == nxt.id@, next.cont() != Cont::Exited,
    me.task() == cur.id@, next.task() != me.task(),
    cont != Cont::Fresh, cont == Cont::Exited ==> has_exited(cur.id@),
  ensures
    r@.me.task() == cur.id@,                  // 切回来的是自己
    r@.prev.task() != cur.id@,                // 外加把自己切回来的那个任务的令牌
    r@.prev.cont() == Cont::Exited ==> has_exited(r@.prev.task()),
    cont == Cont::InSwitch;                   // 能返回，说明自己没有退出
```

读法：调用时交出自己的 `Running(cur)`，它在汇编里变成 `Suspended(cur, cont)`，
交给以后运行的人；同时消耗下一个任务的 `Suspended(nxt)`。如果有一天它返回，
就拿回 `Running(cur)`，外加前一个任务的令牌，调用者负责把它停放回去。

最后一条 `ensures` 只靠全局不变量成立：没有人会恢复一个已退出的任务。

### 全局不变量

每个任务的 `switched_to_cpu` 是一个带 ghost 内容的原子变量
（`switch.rs` 中的 `struct_with_invariants!`）：

```text
switched_to_cpu == false  <==>  里面停放着 Suspended(t, k)
                                且 k == Exited ==> has_exited(t)
switched_to_cpu == true   <==>  里面什么也没有（上下文归某个 CPU）
```

这正是 vstd 的 `basic_lock2` 例子里那种锁：CAS 成功就取走令牌，Release 存储就
放回令牌。`before_switching_to` 是加锁，`after_switching_to` 是解锁，只是加锁
和解锁发生在两个不同任务、甚至两个不同 CPU 上。

另外两条写成可信规约：

- `take_previous_task`：`PREVIOUS_TASK_PTR` 持有的 `Arc` 恰好是交过来的令牌所属
  的任务，每次切换只读一次。
- `switch_to_task` 的前提 `!has_exited(next)`：调度器不会选中已退出的任务。

### 验证了什么

[`probes.py`](../routes/switch-spec/probes.py) 先验证原模型，再对五个变体各去掉
一个前提，期望全部失败。结果在
[`results/switch-spec.jsonl`](../results/switch-spec.jsonl)：

| 变体 | 去掉的前提 | 结果 |
| --- | --- | --- |
| 原模型 | 无 | 4 个函数通过，0 个错误 |
| `no-scheduler-contract` | `switch_to_task` 不再要求下一个任务没有退出 | 失败，1 个错误 |
| `no-exited-conjunct` | 原子不变量不再把 `Exited` 令牌和 `has_exited` 联系起来 | 失败，1 个错误 |
| `no-exclusion-lemma` | 不再用 `Running` 与 `Suspended` 互斥推出“不会切换到自己” | 失败，1 个错误 |
| `exit-without-mark` | `exit_current` 不再要求任务已标记为退出 | 失败，1 个错误 |
| `no-parking` | `after_switching_to` 不把前一个任务的令牌放回原子变量 | 失败，1 个错误 |

可信的部分共 9 处 `external_body`：三种令牌类型、`context_switch`、
`first_context_switch`、`take_previous_task`、关中断，以及 `Running` 与
`Suspended` 互斥的引理。互斥引理在真正的证明里应当由“两者都拥有同一块上下文
内存”推出，这里直接假设。

模型没有覆盖的：`Arc` 的引用计数和任务对象的释放、内核栈的映射、
`CURRENT_TASK_PTR` 和 `CurrentTask`（已知有问题，见
[asterinas#3897](https://github.com/asterinas/asterinas/issues/3897)）、
`kernel_task_entry` 一侧、RCU。自旋循环不要求终止，活性不在范围内。

## 3. 编译器约定这一层

`context_switch` 声明为 `extern "C"`，编译器按 RISC-V 调用约定对待它。对照约定
逐项看：

- **callee-saved 寄存器（`sp`、`s0`–`s11`）**：返回时与调用前相同，因为恢复的
  正是同一个任务当初保存的值。这里要求上下文在停放期间没有被改动，这由全局不变量
  保证。
- **`ra`**：调用约定允许被调函数破坏，没问题。
- **`gp`**：OSTD 用 `gp` 存放 CPU-local 基址（`ostd/src/arch/riscv/cpu/local.rs`）。
  任务迁移到另一个 CPU 后，`context_switch` 返回时 `gp` 已经变了。Rust 代码安全，
  是因为编译器不使用 `gp`，而读取基址的 `asm!` 没有标 `pure`，编译器不会把它
  在调用前后合并。规约里要写明“`gp` 不保持”，而且这依赖“没有人把读基址的汇编
  标成 `pure`”这条全局约定。
- **内存**：作为外部函数调用，它可以读写调用者可达的任何内存。实际只写 `cur`、
  只读 `nxt`，规约用令牌精确描述了这一点。

x86 版本还有一处差别：`first_context_switch` 把返回地址写到下一个任务的
`[rsp]`（`ostd/src/arch/x86/task/switch.S`），所以新任务的 `sp` 下方必须留有
空间。`build` 中“减 16”的注释说的就是这件事，它属于 `Suspended(t, Fresh)` 在
x86 上的含义。

## 4. 机器码一侧：`Suspended` 的含义

在机器码一层，`Suspended` 不能再是抽象的。用 Iris 风格的记号（`↦` 是指向，
`∗` 是分离合取，`▷` 是 later，`wp` 是最弱前置条件）可以这样定义：

```text
Suspended(t, k) ≜ ∃ regs.
    t.ctx ↦ regs                               -- 上下文内存
  ∗ Frames(t, regs.sp)                         -- t 内核栈上的活跃栈帧
  ∗ ▷ ( Pre_k(t) -∗ wp (pc := regs.ra, sp := regs.sp, s := regs.s) { False } )

Pre_InSwitch(t) = Pre_Fresh(t) ≜ Running(t) ∗ IrqOff ∗ PrevSlot(p) ∗ Suspended(p, _)
Pre_Exited(t)   ≜ False
```

后置条件是 `False`，因为任务的执行不会以“返回”结束，只会再次切走。`Pre_k` 里
提到了另一个任务的 `Suspended`，所以定义是递归的，要靠 `▷` 断开，这需要
Iris 的高阶断言（impredicative invariants）和步进索引。`Exited` 的含义是
“前置条件为假”，恢复它就违反了规约，这正好对应 Rust 一侧
`next.cont() != Cont::Exited` 的要求。

`context_switch` 在机器码一层的规约大致是：

```text
{ a0 = &nxt.ctx ∗ a1 = &cur.ctx ∗ ra = r ∗ sp = σ ∗ s = s̄
  ∗ cur.ctx ↦ _ ∗ Suspended(nxt, k) ∗ k ≠ Exited ∗ Pre_k(nxt) 所需的资源
  ∗ ▷ (Pre_cont(cur) -∗ wp (pc := r, sp := σ, s := s̄) { False }) }
context_switch
{ False }
```

证明它只需要 29 条指令的符号执行：前 14 条把调用者的续延打包成
`Suspended(cur, cont)`，后 14 条加 `ret` 把 `Suspended(nxt, k)` 拆开并跳过去。
难点不在汇编本身，而在于前提中的 `wp (pc := r, …)`：它要求调用点之后那段编译出来
的 Rust 代码在机器码一层满足规约。这就是 asm-spec 第 5 节说的连接定理，目前没有
针对 Rust 和真实指令集的先例。

内存模型方面：保存上下文的 `sd` 是普通存储，之后同一个 hart 上的下一个任务做
Release 存储，另一个 CPU 的 CAS 做 Acquire。在 RVWMO 下，Release 之前的同 hart
存储对 Acquire 之后的读可见，所以上下文的交接是安全的。MachCSL 的内存模型是
TSO 加 load-load 重排，不是 RVWMO（见 [MachCSL 调研](machcsl.md)），所以照搬到
RVWMO 还需要额外的论证。

## 5. 写规约时看出的问题

这些都是读代码得出的。只有第 1 条后来构造了反例运行。

1. **调度器交回已退出的任务会导致 panic。** `exit_current` 调用
   `context_switch` 时同样会保存上下文；下一个任务在 `after_switching_to` 中照常把
   已退出任务的 `switched_to_cpu` 置回 `false`。如果调度器之后又选中它，它会从
   `exit_current` 中返回，走到 `unreachable!()`
   （`ostd/src/task/scheduler/mod.rs:545`）。`Task::start` 里的 `started` 标志只
   挡住了重复启动（[asterinas#4296](https://github.com/asterinas/asterinas/issues/4296)
   修的就是这个），挡不住调度器自己持有已退出任务的 `Arc` 再交回来。在模型里，
   这一点表现为必须由调度器保证的前提 `!has_exited(next)`。后来用只含 safe 代码的客户内核
   在 QEMU 中复现了这个 panic：泄漏 `Waiter`，任务退出后再唤醒它，见
   [`exited-wake/`](../routes/exited-wake/README.md)。内核自身没有找到触发路径。
2. **调度器在让出时交回当前任务本身，会在关中断状态下永远自旋。** 当前任务的
   `switched_to_cpu` 是 `true`，CAS 永远失败。`park_current` 检查了这种情况
   （`mod.rs:477`），`yield_now` 没有检查。在模型里，`Running` 与 `Suspended`
   互斥正好排除了切换到自己，所以模型要求这条契约，而代码只能靠调度器自觉。
3. **`gp` 在任务迁移后会变。** 见第 3 节。现在是安全的，但这是一条没有写下来的
   约定。

## 6. 调度器能否单独验证

这一节由一个子代理读代码整理，我们抽查了其中的关键引用（`kernel/core/src/lib.rs`
的 `#![deny(unsafe_code)]`、`scheduler/mod.rs` 开头的 Safety Impact 说明、
`pick_next` 的 `# Panics`、#4296 和 #3895 的状态），其余没有逐条核对。

接口是 `Scheduler<T>`（`enqueue`、`local_rq_with`、`mut_local_rq_with`，
`mod.rs:144-159`）和 `LocalRunQueue<T>`（`current`、`update_current`、
`pick_next`、`try_pick_next`、`dequeue_current`，`mod.rs:360-401`）。实现者是
OSTD 内置的 FIFO（只在没有注入时用）和 kernel 的 `ClassScheduler`。

**No-UB：可以单独验证。** `scheduler/mod.rs` 开头写明 OSTD 会检查调度器的决定，
保证“一个任务不会同时在两个 CPU 上运行”（`mod.rs:56-66`），检查就是
`switched_to_cpu` 的 CAS。kernel 的调度器 crate 不能用 unsafe。子代理没有找到
“safe 但写错的调度器能让 OSTD 出 UB”的路径。

**panic-free 和不挂死：要先写出调度器契约。** 目前明文写出的只有一条：
`pick_next` 只在 `update_current` 返回 `true` 后调用（`mod.rs:378-383`）。其余
都是隐式的：

| 契约 | 违反的后果 |
| --- | --- |
| `update_current` 返回 `true` 时队列非空 | 默认 `pick_next` 中 `unwrap` panic（`mod.rs:385`） |
| `update_current(Wait)` 为真时 `dequeue_current` 返回 `Some` | `unwrap` panic（`mod.rs:477`） |
| 不交回已退出的任务 | `unreachable!()` panic（`mod.rs:545`）；调度器守约也不够，safe 代码泄漏 `Waiter` 就能触发，见 [`exited-wake/`](../routes/exited-wake/README.md) |
| 让出或抢占时不交回当前任务 | 关中断下永远自旋（源码先关中断，再等 `switched_to_cpu`） |
| `mut_local_rq_with` 恰好调用一次闭包，前后抢占计数和中断状态不变 | panic、死锁，或 `exit_current` 走到 `unreachable!()` |

公平性和唤醒不丢失只影响活性，可以不写进规约。

**需要全局不变量的地方在 OSTD 内部，不在调度器。** 就是本文第 2 节的三条不变量，
加上内核栈映射有效（mm）、“原子模式下没有 RCU 读者”（RCU，抢占计数回绕时会被
破坏，见 [asterinas#3895](https://github.com/asterinas/asterinas/issues/3895)），
以及 `CurrentTask` 不会活得比任务长（#3897）。

建议的分层：

| 层 | 内容 | 现状 |
| --- | --- | --- |
| L0 | `switch.S` 的机器码规约（第 4 节） | 没有 |
| L1 | 任务上下文的所有权协议加 `processor.rs`（第 2 节） | 本文的 Verus 模型 |
| L2 | `scheduler/mod.rs`，以调度器契约为前提 | 已在 vostd 的副本里验证，见 [`asm-vostd/switch/`](../routes/asm-vostd/switch/README.md) |
| L3 | 每个调度器实现证明自己满足契约（FIFO 可以证，kernel 的可选） | 只证了 FIFO 的运行队列（`FifoRunQueue`） |

规模：`ostd/src/task` 共 1,735 行（含文档注释），子代理估计核心可执行代码不到
600 行；直接依赖（wait、RCU、IRQ guard、timer、smp、cpu-local）约 2,800 行；
kernel 调度器 1,545 行。vostd（`d31b644c7`）里 `scheduler/mod.rs`、
`processor.rs` 和 FIFO 调度器都还是没有验证的普通 Rust；有“一个任务对应一个
CPU”的纯 ghost 模型，但没有接到可执行代码上。

## 7. 下一步

1. 把模型接到 vostd 的真实 `processor.rs` 上。用 `PointsTo<TaskContext>` 实现令牌、去掉互斥引理这条假设，先在
   [`asm-rust/`](../routes/asm-rust/README.md) 的模型里做到，又在 vostd 的副本里接到了真实代码上（x86），
   见 [`asm-vostd/switch/`](../routes/asm-vostd/switch/README.md)。
2. 第 6 节的调度器契约已写成 `LocalRunQueue` 的 Verus 规约，`scheduler/mod.rs` 在此前提下得到验证，见同一目录。
   还没有做的：`Scheduler::enqueue` 和 `mut_local_rq_with` 的契约仍是信任的；kernel 的 `ClassScheduler` 没有验证。
3. 在 MachCSL 里证明第 4 节的机器码规约，连接定理先作为假设。
4. 核对第 5 节第 1、2 条是否有 kernel 代码路径能触发，再决定是否报告上游。

## 局限

- 第 2 节的规约写强了一处：它保证返回时总有前一个任务的令牌。任务若由另一个 CPU 的 `first_context_switch` 恢复，就没有前一个任务。
  现有的调度器不会触发，源码也处理了空指针。修正后的写法见 [`asm-rust/`](../routes/asm-rust/README.md)。
- Verus 模型是按源码手写的，不是从 OSTD 抽取的；它和真实代码之间的对应靠人工
  核对。
- 第 4 节的机器码规约只写在纸上，没有机器检查。
- 只看了 RISC-V，x86 只提了一处差别；LoongArch 和 Arm 没有看。
- 第 6 节主要来自子代理的阅读，只抽查了部分引用。

## 版本与复现

| 对象 | 版本 |
| --- | --- |
| Asterinas | `2912c5390` |
| Verus | 0.2026.12.24.7398a6c（主线，与 [unsafe-Verus](unsafe-verus.md) 探针用的 fork 不同） |
| vostd（对照） | `d31b644c7` |

```bash
export VERUS_Z3_PATH=/path/to/verus/source/z3
python3 routes/switch-spec/probes.py /path/to/verus/source/target-verus/release/verus \
  > results/switch-spec.jsonl
```

`probes.py` 只接受上表中的 Verus 版本，遇到别的版本会报错退出。
