# 任务切换和调度器入口：接到 vostd 真实的 `processor.rs` 和 `scheduler/mod.rs`

2026-12-28。对象是 vostd `d31b644c7` 的副本，先打上 [`irq.patch`](../irq.patch)，再用 `graft.py` 改；vostd 原来的仓库没有动。
Verus 是 vostd 自带的 `0.2026.12.26.3b87d58`。令牌的约定来自 [`asm-rust/`](../../asm-rust/README.md) 第二部分，那里做的是 RISC-V 和手写的模型，
这里换成 x86 和真实代码。

## 结果

- `processor.rs` 在 vostd 里原来是注释掉的。现在它的 `switch_to_task`、`before_switching_to`、`after_switching_to` 都有规约，函数体得到验证。
- `scheduler/mod.rs` 里原来注释掉或只剩空壳的 `might_preempt`、`park_current`、`run_new_task`、`exit_current`、`yield_now` 和 `reschedule` 也已恢复并验证，
  `reschedule` 调用的就是上面的 `switch_to_task`。
- 整个 `ostd` crate 2,454 项通过，0 个错误（不接这部分时是 2,406 项，只接 `processor.rs` 时是 2,430 项）。输出见
  [`results/asm-vostd-switch-verify.log`](../../../results/asm-vostd-switch-verify.log)。
- 40 个反例都被拒绝，见 [`results/asm-vostd-switch.jsonl`](../../../results/asm-vostd-switch.jsonl)。其中 11 个是在关键位置插入 `assert(false)`，
  它们证不出来，说明走到这些位置时没有发现假设互相矛盾。
  另有 2 个改动（`limit-*`）按预期被接受，它们记录的是已知的局限，见后文。

证明的内容：

| 函数 | 保证 |
| --- | --- |
| `switch_to_task` | 只会返回到可以继续的地方；返回时中断打开，任务拿回自己的上下文和当时所在 CPU 的资源；已退出的任务从这里切走则不返回 |
| `before_switching_to` | 循环结束时独占下一个任务的上下文，其内容正是它的栈所需要的 |
| `after_switching_to` | 前一个任务的上下文放回 `switched_to_cpu` 之后别人才能切换过去；`Arc::from_raw` 恰好一次；清理完才开中断 |
| `Task` 的上下文构造（`build_ctx`） | 新任务满足 `Task` 的不变式，栈顶留出 16 字节 |
| `reschedule` | 只切换到运行队列刚选出、且不是自己的任务；返回时任务拿回自己的一切 |
| `park_current` | `current.unwrap()` 不会 panic；自己又被选中时不切换 |
| `exit_current` | 不返回，末尾的 `unreachable!()` 走不到 |
| `yield_now`、`might_preempt` | 没有别的任务就继续运行；`yield_now` 只在 `update_current` 返回 `true` 之后调用 `pick_next` |

`exit_current` 等函数的保证都以下面的调度器契约为前提。循环是否终止没有证明（`Retry` 本来就可能一直转）。

## 调度器契约

契约写在真实的 `LocalRunQueue` trait 上，用四个抽象量：不变式 `inv`、当前任务 `cur`、`can_pick`（选得出任务）、`queued`（队列里有哪些任务）。

| 方法 | 要求实现者保证 |
| --- | --- |
| `update_current` | 不改当前任务；返回 `true` 时选得出任务 |
| `try_pick_next` | 选得出时一定返回 `Some`；选出的来自队列，成为当前任务，并且不是原来的当前任务；返回 `None` 时当前任务不变 |
| `pick_next` | 同上；调用者要先保证选得出。trait 里默认的实现已验证 |
| `dequeue_current` | 返回当前任务并把它移出；其余任务仍选得出 |

- **契约可以满足。** `fifo_rq.rs` 照 `FifoRunQueue` 的写法实现了这个 trait，并得到证明。内核的四个调度类只是读了代码（`2912c5390`），没有看到与契约冲突的地方，
  没有验证。
- **许可（`Permit`）。** 每个任务有且只有一份线性的许可，创建时产生，谁拿着谁才能让这个任务运行。`switch_to_task` 要求下一个任务的许可。任务退出时，它自己的许可
  随上下文一起封存，所以“选中的不是已退出的自己”可以由“许可只有一份”推出。它代替了原来的谓词 `has_exited`：那个谓词不分时间，任务先运行、后退出，就会自相矛盾。

## 怎样接的

| 文件 | 放到 vostd 的 | 内容 |
| --- | --- | --- |
| `task_switch.rs` | `specs/task/switch.rs` | 谁拥有什么 |
| `sched_fns.rs` | `src/task/scheduler/mod.rs` 的后半 | 验证过的调度器入口；trait 的规约由 `graft.py` 插入 |
| `local_rq.rs` | `src/task/scheduler/` | 带许可的运行队列，以及访问 `SCHEDULER` 的可信包装 |
| `fifo_rq.rs` | 同上 | 满足契约的 FIFO 运行队列 |
| `processor.rs`、`switch_trusted.rs` | `src/task/` | 验证过的代码；它用到的可信包装 |
| `switch.rs` | `specs/arch/x86/asm/` | 机器一层：对着真实的 `TaskContext` 证明 `switch.S` 的效果 |
| `token.rs`、`irq.rs` | 同上 | 改过的令牌，以及开关中断的规约 |
| `gen_machine.py` | 生成同一目录的 `common.rs`、`state.rs`、`machine.rs` | 从 [`asm-verus`](../../asm-verus/) 原样抽取，不手抄 |

- **用的是 vostd 自己的所有权模型。** vostd 已有 `CpuCoreOwner`，约定是“CPU 本地的资源永远归 CPU”，但还没有接到可执行代码上。这里把硬件令牌和
  两个 CPU 本地指针（`CpuLocalPointsTo`）作为它的内容，切换任务时调用它的 `tracked_schedule_out` 和 `tracked_schedule_in`。
- **给 vostd 补了两条后置条件。** `tracked_open` 和 `tracked_restore` 没有说 `current_task()` 不变，在模块之外就无法使用。原来的证明体不用改。
- **恢复了 `cpu_local_cell!`。** 只启用 `cell.rs` 和 `single_instr.rs`，不含需要分配器的部分。为此加回 `num-traits` 0.2.19，锁文件只多这一项。

## 开关中断的规约放宽了

`irq.patch` 说 `cli` 前后只有 IF 会变，等于假定中断打开期间任务一直留在原来的 CPU 上。这里不再依赖这个假定，`asm-rust/switch.rs` 也一样：

- 关中断之前中断若是打开的，只保证 GS 基址仍指向当前 CPU 的本地区域；中断若本来就关着，状态才完全不变。
- 开关中断之后，用公理 `ThisCpu::regroup` 换成当前 CPU 的那一套资源。不用它，证明就过不去（反例 `no-regroup`）。

**更正：** 本文先前说原来的规约“不对”，理由是任务随时可能被抢占并换到另一个 CPU。这个理由没有根据：在 `2912c5390` 里，中断处理程序不切换任务，`might_preempt` 只在进出用户态、
客户机态、空闲和启动新任务时调用。所以原来的规约没有发现错误，现在的只是更弱、更保险。

`irq.patch` 的令牌里还有通用寄存器和内存，Rust 代码会在令牌不知情时改动它们。`token.rs` 去掉了这两项，也去掉了算术标志。

## 与源码的差别

- **闭包换成了结构体。** Verus（`3b87d58`）不支持 `dyn FnMut`，也不支持会改外层变量的闭包。传给 `reschedule` 的四个闭包因此写成四个带状态的结构体，
  函数体照抄；`b.then(|| x)` 写成 `if`。
- FIFO 队列省去了 `cpu()` 的记账，`is_empty()` 写成 `len() != 0`，`replace` 拆成 `take` 和赋值。
- `processor.rs` 中可执行代码的次序和分支与源码相同，但下列操作换成了带幽灵参数的包装，包装的函数体就是原来的代码：读写两个 CPU 本地指针、`Arc::into_raw` 和
  `from_raw`、`&*ptr`、两个切换函数、两个调度回调、`warn!`。
- `drop(irq_guard)` 换成 `irq_guard.release()`，因为 `drop` 不能带幽灵参数。`debug_assert!` 换成证明。
- 原子操作用 vstd 的宏，按顺序一致处理，源码用的是 AcqRel 和 Release。vostd 自己的锁也是这样写的。源码的次序由
  [`asm-litmus`](../../asm-litmus/README.md) 的任务切换一组检查。
- 给别的 CPU 发抢占通知（`set_need_preempt`，要用 IPI）、默认 FIFO 调度器的初始化、`might_sleep`、`finish_grace_period` 和内核栈的 `flush_tlb` 在 vostd 里还没有启用，这里是空桩（`unimplemented!()`）。**所以这份副本只能验证，不能运行。**
- `Task` 只恢复了 `ctx` 和 `switched_to_cpu` 两个字段。`Debug` 改为手写。

## 信任什么

- `switch_trusted.rs` 的 18 个包装，以及 `forget`、`drop`、`SyncUnsafeCell::get` 的规约。
- `local_rq.rs` 的 6 个包装。最要紧的是 `with_local_rq`：它假定 `mut_local_rq_with` 恰好调用一次闭包、给的是本 CPU 的队列、队列的当前任务就是正在运行的任务，
  并且中断状态和抢占计数不变。
- 公理 `chosen`：队列里每个任务的许可都在调度器手里。这要求没有人唤醒已退出的任务，见下一节。它每次选任务只能用一次，用两次就能推出矛盾（`limit-chosen-twice`）；
  目前只有两处使用，靠人工检查。
- 另外四条公理：`regroup`（换 CPU 时所有资源一起换）、`fresh_frames`（从空栈进入 `kernel_task_entry_wrapper` 是安全的）、
  `differ`（两份许可属于不同的任务）和 `same_task`（`Arc::ptr_eq` 与任务的标识一致）。
- 切换函数的包装与机器一层的定理 `return_sound`、`first_sound` 对应，但两者之间的这一步是纸面论证：C 的调用约定、`Frames` 的含义，以及
  “所有 CPU 都遵守同一约定”。`TaskContext` 的字段偏移也是照 `repr(C)` 假定的，Verus 只核对了总大小 64。
- 单元的指针在单元移动之后就失效，规约没有表达这一点。源码里 `Task` 放进 `Arc` 之后不再移动。

## 不能说明什么

- 注入的调度器仍要自己满足契约。整个 `Scheduler`（`enqueue`、跨 CPU 的队列、锁）没有验证。
- **“没有人唤醒已退出的任务”没有证明。** `unpark_target` 对此没有前提。源码靠 `Waiter` 的 `drop` 关掉 `Waker` 来保证，但 safe 代码可以泄漏 `Waiter`
  而绕过它。已在 QEMU 中复现：`exit_current` 走到 `unreachable!()`，内核 panic，见 [`exited-wake/`](../../exited-wake/README.md)。
- 契约不管公平性，也不管任务是否丢失：FIFO 若不把原来的任务放回队列，验证器不会发现（`limit-fifo-loses-task`）。
- 这些入口的调用者（`Task::yield_now`、`Task::start`、`wait.rs`）在 vostd 里还没有启用。`processor.rs` 末尾的 `enter_new_task` 是 `kernel_task_entry` 去掉任务函数的版本，
  示范“进入、退出、不返回”连得上。
- `flush_tlb` 的桩没有规约，删掉这一步验证器不会发现。
- `finish_grace_period` 要求不在 RCU 读临界区内，这里没有证明。
- 只有 x86。没有试 vostd 的弱内存特性 `irc11`。

## 复现

在 vostd `d31b644c7` 的干净副本上，先用 `cargo dv bootstrap` 编译好 Verus，然后（Linux，`neg.py` 要 root）：

```bash
cd /path/to/vostd
git apply /path/to/routes/asm-vostd/irq.patch
python3 /path/to/routes/asm-vostd/switch/graft.py .
cargo dv verify --package ostd                                      # 约 1 分钟
python3 /path/to/routes/asm-vostd/switch/neg.py . /tmp/neg.jsonl    # 约 2 分钟，8 个一起跑
```

`graft.py` 要求每处被改的原文恰好出现一次，否则报错。`neg.py` 核对 Verus 的提交，并要求错误出在指定的函数里；它用 overlay 做临时视图，不写副本本身。
