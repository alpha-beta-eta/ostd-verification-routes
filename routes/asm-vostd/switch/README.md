# 任务切换：接到 vostd 真实的 `processor.rs`

2026-12-28。对象是 vostd `d31b644c7` 的副本，先打上 [`irq.patch`](../irq.patch)，再用 `graft.py` 改；vostd 原来的仓库没有动。
Verus 是 vostd 自带的 `0.2026.12.26.3b87d58`。令牌的约定来自 [`asm-rust/`](../../asm-rust/README.md) 第二部分，那里做的是 RISC-V 和手写的模型，
这里换成 x86 和真实代码。

## 结果

- `processor.rs` 在 vostd 里原来是注释掉的。现在它的 `switch_to_task`、`before_switching_to`、`after_switching_to` 都有规约，函数体得到验证。
- 整个 `ostd` crate 2,430 项通过，0 个错误（不接这部分时是 2,406 项）。输出见
  [`results/asm-vostd-switch-verify.log`](../../../results/asm-vostd-switch-verify.log)。
- 21 个反例都被拒绝，见 [`results/asm-vostd-switch.jsonl`](../../../results/asm-vostd-switch.jsonl)。其中 4 个是在关键位置插入 `assert(false)`，
  它们证不出来，说明走到这些位置时没有发现假设互相矛盾。

证明的内容：

| 函数 | 保证 |
| --- | --- |
| `switch_to_task` | 只会返回到可以继续的地方；返回时中断打开，任务拿回自己的上下文和当时所在 CPU 的资源；从 `exit_current` 调用则不返回 |
| `before_switching_to` | 循环结束时独占下一个任务的上下文，其内容正是它的栈所需要的 |
| `after_switching_to` | 前一个任务的上下文放回 `switched_to_cpu` 之后别人才能切换过去；`Arc::from_raw` 恰好一次；清理完才开中断 |
| `Task` 的上下文构造（`build_ctx`） | 新任务满足 `Task` 的不变式，栈顶留出 16 字节 |

## 怎样接的

| 文件 | 放到 vostd 的 | 内容 |
| --- | --- | --- |
| `task_switch.rs` | `specs/task/switch.rs` | 谁拥有什么 |
| `processor.rs`、`switch_trusted.rs` | `src/task/` | 验证过的代码；它用到的可信包装 |
| `switch.rs` | `specs/arch/x86/asm/` | 机器一层：对着真实的 `TaskContext` 证明 `switch.S` 的效果 |
| `token.rs`、`irq.rs` | 同上 | 改过的令牌，以及开关中断的规约 |
| `gen_machine.py` | 生成同一目录的 `common.rs`、`state.rs`、`machine.rs` | 从 [`asm-verus`](../../asm-verus/) 原样抽取，不手抄 |

- **用的是 vostd 自己的所有权模型。** vostd 已有 `CpuCoreOwner`，约定是“CPU 本地的资源永远归 CPU”，但还没有接到可执行代码上。这里把硬件令牌和
  两个 CPU 本地指针（`CpuLocalPointsTo`）作为它的内容，切换任务时调用它的 `tracked_schedule_out` 和 `tracked_schedule_in`。
- **给 vostd 补了两条后置条件。** `tracked_open` 和 `tracked_restore` 没有说 `current_task()` 不变，在模块之外就无法使用。原来的证明体不用改。
- **恢复了 `cpu_local_cell!`。** 只启用 `cell.rs` 和 `single_instr.rs`，不含需要分配器的部分。为此加回 `num-traits` 0.2.19，锁文件只多这一项。

## 顺带发现：开关中断的规约写强了

`irq.patch` 说 `cli` 前后只有 IF 会变。这不对：中断打开时任务随时可能被抢占，换到另一个 CPU 上继续，所以 `cli` 执行时的 CR3 和 GS 基址可能已经不是
调用者原先知道的那些。同样的问题也出现在 `asm-rust/switch.rs` 里。两处都已改成：

- 关中断之前中断若是打开的，只保证 GS 基址仍指向当前 CPU 的本地区域；中断若本来就关着，状态才完全不变。
- 开关中断之后，用公理 `ThisCpu::regroup` 换成当前 CPU 的那一套资源。不用它，证明就过不去（反例 `no-regroup`）。

`irq.patch` 的令牌里还有通用寄存器和内存，Rust 代码会在令牌不知情时改动它们。`token.rs` 去掉了这两项，也去掉了算术标志。

## 与源码的差别

- 可执行代码的次序和分支与源码相同，但下列操作换成了带幽灵参数的包装，包装的函数体就是原来的代码：读写两个 CPU 本地指针、`Arc::into_raw` 和
  `from_raw`、`&*ptr`、两个切换函数、两个调度回调、`warn!`。
- `drop(irq_guard)` 换成 `irq_guard.release()`，因为 `drop` 不能带幽灵参数。`debug_assert!` 换成证明。
- 原子操作用 vstd 的宏，按顺序一致处理，源码用的是 AcqRel 和 Release。vostd 自己的锁也是这样写的。源码的次序由
  [`asm-litmus`](../../asm-litmus/README.md) 的任务切换一组检查。
- `might_sleep`、`finish_grace_period` 和内核栈的 `flush_tlb` 在 vostd 里还没有启用，这里是空桩（`unimplemented!()`）。**所以这份副本只能验证，不能运行。**
- `Task` 只恢复了 `ctx` 和 `switched_to_cpu` 两个字段。`Debug` 改为手写。

## 信任什么

- `switch_trusted.rs` 的 18 个包装，以及 `forget`、`drop`、`SyncUnsafeCell::get` 的规约。
- 两条公理：`regroup`（换 CPU 时所有资源一起换）和 `fresh_frames`（从空栈进入 `kernel_task_entry_wrapper` 是安全的）。
- 切换函数的包装与机器一层的定理 `return_sound`、`first_sound` 对应，但两者之间的这一步是纸面论证：C 的调用约定、`Frames` 的含义，以及
  “所有 CPU 都遵守同一约定”。`TaskContext` 的字段偏移也是照 `repr(C)` 假定的，Verus 只核对了总大小 64。
- 单元的指针在单元移动之后就失效，规约没有表达这一点。源码里 `Task` 放进 `Arc` 之后不再移动。

## 不能说明什么

- 没有验证 `scheduler/mod.rs`。“不会选中已退出的任务”仍是对调度器的要求。
- `switch_to_task` 的调用者在 vostd 里都还没有启用。文件末尾的 `exit_to`、`enter_new_task` 和 `yield_twice` 只示范规约怎样使用。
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
python3 /path/to/routes/asm-vostd/switch/neg.py . /tmp/neg.jsonl    # 约 2 分钟，6 个一起跑
```

`graft.py` 要求每处被改的原文恰好出现一次，否则报错。`neg.py` 核对 Verus 的提交，并要求错误出在指定的函数里；它用 overlay 做临时视图，不写副本本身。
