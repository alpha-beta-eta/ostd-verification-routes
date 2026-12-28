# 汇编规约的三个局部实验：衔接 Rust 状态，任务切换，TLB 与屏障

2026-12-28。对象是 asterinas `2912c5390`，规约取自 [`asm-verus`](../asm-verus/README.md)，那里的文件没有改动。

## 一、把 `run_user` 的规约接到 Rust 的状态上

### 缺口

`asm-verus` 的令牌里有全部通用寄存器和一份单独的内存，而 Verus 对 Rust 代码的推理不会更新它们。
两个例子都被 Verus 接受，说明缺口确实存在：

| 例子 | Verus 接受了什么 | 实际情况 |
| --- | --- | --- |
| `gap-memory` | Rust 经 `PointsTo` 把上下文的 `sstatus` 改成 SPP = 1，然后调用 `run_user` | `sret` 会以内核权限跳到用户给的地址。令牌里的内存还是旧值，所以前提照样成立 |
| `gap-sp` | 函数有 4 KiB 的局部变量，令牌里的 `sp` 和 `t0` 却“没有变” | 编译 `sp.rs`（nightly-2026-11-16，`riscv64imac`）可见，`callee` 把 `sp` 减了 4,128 |

### 改法（`glue.rs`）

- **令牌只留编译器不碰的状态**：CSR、浮点状态、`gp` 和 `Env`。通用寄存器和内存都去掉。
- **上下文就是 Rust 的值**：桩的参数是 `&mut RawUserContext`，与源码的签名相同。原先打算用 `PointsTo`，但源码传的是
  引用，用 `&mut` 更直接。传裸指针的 `context_switch` 用 `PointsTo`，见第二部分。
- **栈和 ABI 单独列成假设**（`call_site`）：`a0` 是上下文的地址，这个地址非零且按 8 字节对齐，内存中的字节就是这个 Rust 值，
  `sp` 按 8 字节对齐，`sp` 下方有 112 字节可用，并且与上下文不重叠。`sp` 取调用那一刻的值。
- **证明衔接**（`run_user_sound`）：设调用处满足 `call_site`，Rust 层的前提成立，用户态的行为满足 `user_ran`。则转写的机器执行
  满足 Rust 层的保证，被调用者保存的寄存器（`tp` 除外）和 `ra` 恢复原值，上下文和栈下方之外的内存不变。

桩仍是 `external_body`，它的保证与定理的结论是同一个 `rust_ens`。

### 结果

`glue.rs` 11 项通过。`RawUserContext::run` 的函数体与源码相同，得到验证。系统调用循环“运行，改 `sepc` 和 `a0`，再运行”
也通过，验证器看得到 Rust 在两次运行之间的改动。

| 应当被拒绝的 | 结果 |
| --- | --- |
| 把 `sstatus` 改成 SPP = 1 之后再运行（与 `gap-memory` 对应） | 拒绝 |
| 打开中断之后再运行 | 拒绝 |
| 以为运行之后 `a0` 不变 | 拒绝 |
| 以为运行之后 `general.zero` 是 0 | 拒绝。`run_user` 把内核的 `sp` 存在这里 |
| 照源码写 `sepc += 4`（`context.rs:214`） | 拒绝：可能溢出 |
| 改坏 `glue.rs` 的 5 处（去掉前提，多写保证，颠倒字段） | `run_user_sound` 都证不出 |

- `sepc += 4` 不是已知的缺陷：`ecall` 的地址应当在用户空间，不会溢出。但规约没有保证这一点，所以示例用的是 `wrapping_add`。
  要照源码验证，得在 `user_ran` 里加上“发生 `ecall` 时 `sepc` 是用户地址”。
- RISC-V 的 `general.zero` 里也有内核 `sp`，与 LoongArch 相同。但 RISC-V 的 `SigContext` 没有这个字段，所以不会经信号上下文泄露。
  其他出口没有查。

## 二、任务切换：令牌归谁（`switch.rs`）

RISC-V 的 `context_switch` 传裸指针，而且在另一个任务的栈上返回，所以必须先定下切换时谁拥有什么。

### 约定

| 状态 | 归谁 | 切换时 |
| --- | --- | --- |
| CSR、`gp`，CPU-local 的 `CURRENT_TASK_PTR` 和 `PREVIOUS_TASK_PTR` | CPU。运行中的任务借用（`Cpu`） | 交给下一个任务。自己回来时，拿到的是当时所在 CPU 的那一份 |
| `TaskContext` 的内存 | 任务，用 `PointsTo<TaskContext>` 表示 | 运行时在 `Running` 里，等待时在 `Suspended` 里，存放在 `switched_to_cpu` 这个原子变量中 |
| 栈上的帧，恢复后做什么 | 任务，用不透明的 `Frames` 表示 | 随 `Suspended` 走。它记着保存时的寄存器值，上下文的内容必须与之相同 |
| 浮点寄存器 | 不归切换管 | 不作保证 |

### 证明了什么

- **机器一层**（`leave_sound`、`first_sound`、`return_sound`）：A 切走之后，只要它的上下文没有变，并且切回它的那个 CPU 也遵守同一约定
  （`handoff`），那么对 A 来说 `context_switch` 就像普通函数一样返回：`ra`、`sp`、`s0` 到 `s11` 不变，`gp` 是新 CPU 的基址。
- **Rust 一层**：按 `processor.rs` 改写的 `before_switching_to`、`switch_to_task`、`after_switching_to`，以及 `kernel_task_entry`、
  `exit_current` 的切换部分和 `TaskOptions::build` 的上下文部分，都通过验证。整个文件 16 项通过。
- **与第一部分接得上**：运行用户程序，切走，回来后再运行，这个例子通过（`sw-user-loop`）。

与旧模型 [`switch-spec/switch.rs`](../switch-spec/switch.rs) 相比，少信任两件事：“正在运行的任务不会同时处于等待状态”原来是公理，现在由两个
`PointsTo` 不重叠推出（`not_self`）；“`PREVIOUS_TASK_PTR` 恰好是前一个任务”原来是可信规约，现在由 CPU 令牌里的内容推出。

### 应当被拒绝的

| 例子 | 结果 |
| --- | --- |
| 切换之后沿用先前的 CPU-local 基址；以为浮点寄存器不变 | 拒绝 |
| 关中断之前中断是打开的，却以为页表寄存器没有变（`sw-stale-csr`）：规约不保证任务这时还在原来的 CPU 上 | 拒绝 |
| 改了被切走任务的上下文再切过去；中断打开时切换；切换到已退出的任务 | 拒绝 |
| 同一个等待的任务恢复两次；切换之后仍用原来的 CPU 令牌 | 借用检查拒绝（E0382） |
| 改坏 `switch.rs` 的 8 处，如不停放前一个任务、不设 `PREVIOUS_TASK_PTR`、不关中断、新任务的 `sp` 不减 16 | 都证不出 |

### 发现：旧模型漏了一种情况

旧模型保证 `context_switch` 返回时总有前一个任务的令牌。这不总是对的：在一个 CPU 上切走的任务，可以由另一个 CPU 的第一次切换
（`first_context_switch`）恢复，这时 `PREVIOUS_TASK_PTR` 为空。源码的 `after_switching_to` 处理了空指针，所以**代码没有问题，是旧规约写强了**。
新规约里这个令牌是可选的，以为它总在的例子会被拒绝（`sw-prev-always`）。

现有的两个调度器都不会触发这种情况：内核的 `ClassScheduler` 总让任务回到上次的 CPU（`sched_class/mod.rs:286`），OSTD 自带的
`FifoScheduler` 只用启动 CPU（`fifo_scheduler.rs:34`）。但调度器可以由外部注入，OSTD 的接口没有排除它。

## 三、TLB 重新填充与屏障（`tlb.rs`）

`asm-verus` 的 `tlb_flush_addr` 只说执行之前缓存的翻译被清除，没有建模硬件随时重新填充 TLB，也没有建模 `dsb` 的排序作用。
这里为一个 CPU、一个虚拟页写了一个小的状态机。除了程序的指令，硬件可以在任何时刻自己走一步：

- 页表项的写入先停在写缓冲里，之后才对页表遍历可见；
- 页表遍历先读页表项，之后才填进 TLB，两步之间可以隔任意久；
- `tlbi` 发出之后，要过一段时间才完成；完成时清除 TLB，并作废已经读了页表项的遍历；
- 已经取指的访问可以提前翻译，`isb` 会丢弃这些翻译。

### 结果

12 项通过。

- **定理 `flush_ok`**：写页表项，再执行 `dsb nshst; tlbi; dsb nsh; isb`，之后的访问只会到新的页；新页表项无效时，访问不会到任何页。
  结论对任意长的执行成立，不限制硬件填充 TLB 的次数。
- **四条指令缺一不可**：每去掉一条，都给出一个用到旧页的具体执行。这与 herd7 对同一段代码的结论一致
  （[`asm-litmus`](../asm-litmus/README.md) 的 `arm-unmap-local-no-*`）。
- **次序不能颠倒**：先刷新、后改页表项，硬件会在中间重新填入旧翻译（`flush_first`）。这条没有对应的 litmus 测试。
- **与逐处规约相连**：`tied` 证明 `tlb_flush_addr` 的规约所保证的四个事件，正是这个模型里的四条指令。

## 不能说明什么

- 前两部分只做了 RISC-V 的 `run_user` 和 `context_switch`。Arm 和 LoongArch 没有试。
  x86 的任务切换已接到 vostd 真实的 `processor.rs` 上，见 [`asm-vostd/switch/`](../asm-vostd/switch/README.md)。
- `call_site`、`switch_site` 和 `user_ran` 是假设，没有证明。
- `Frames` 的含义（从保存的地方继续执行是安全的）是高阶的，这里只当作不透明的令牌。桩的保证与机器一层的定理相对应，
  但“所有 CPU 都遵守同一约定，所以桩成立”这一步是纸面论证，Verus 没有检查。
- `switch.rs` 里的函数是按源码手写的，没有写 `might_sleep`、RCU、内核栈的 TLB 刷新和前后的回调。`Arc::into_raw` 用 `Option<Arc<Task>>` 代替。
- vstd 的原子操作按顺序一致处理，源码用的是 AcqRel 和 Release。这里的次序另由 [`asm-litmus`](../asm-litmus/README.md) 的任务切换一组检查。
- “不会选中已退出的任务”仍是对调度器的要求。中断打开期间处理程序会用 CPU 的状态，也可能切换任务，所以开关中断的
  规约只保证 `kernel_ok` 不变；处理程序本身没有建模。
- 令牌里去掉了缓存和 `dram`，所以不能直接用于与非一致设备共享内存的代码。
- TLB 模型的规则是我按对 Arm 架构的理解写的，没有与官方模型对照。它只有一个 CPU、一个页，不含 ASID、大页和页表的多级结构，
  也没有远程刷新。开始时假定没有未完成的 `tlbi`。
- 模型里写缓冲只能放一个写入，这对只写一次页表项的程序没有影响。

## 运行

```bash
python3 run.py              # 在 WSL 中，约 20 秒；写 results/asm-rust.jsonl
python3 run.py glue switch  # 只跑几项，不写结果
```

用例在 `cases.json` 里。`run.py` 核对 Verus 的提交（`0.2026.12.20.7c69201`），并在结果里记下规约文件的 sha256。预期被拒绝的用例，
还要求错误出在指定的行或指定的函数里；类型错误不算，预期由借用检查拒绝的，则核对错误码。`common.rs`、`riscv.rs`、`arm.rs` 在这里只被引用，不重新验证，它们的
验证见 [`results/asm-verus-verify.log`](../../results/asm-verus-verify.log)。
