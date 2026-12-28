# 唤醒已退出的任务

2026-12-28。验证 [`asm-vostd/switch`](../asm-vostd/switch/README.md) 时留下一条假设：没有人唤醒已退出的任务。这里用一个只含 safe 代码的客户内核检查它能否被打破。
结论：能，后果是内核 panic 并关机。没有报告上游。

| 场景 | `Waiter` 怎样处理 | `wake_up()` 返回 | 结果（release 和 dev 相同） |
| --- | --- | --- | --- |
| `drop` | 正常丢弃（对照） | `false` | 正常结束 |
| `forget` | `core::mem::forget` | `true` | panic |
| `cycle` | 放进 `Arc` 的循环引用，不调用 `forget` | `true` | panic |

三个场景都是：任务建立一对 `Waiter` 和 `Waker`，把 `Waker` 交给别的任务，然后从任务函数返回，即退出。对方等它离开 CPU 之后调用 `wake_up()`，再让出 CPU。

## 原因

`Waker` 不检查任务是否已退出，只靠 `Waiter` 的 `drop` 把 `has_woken` 置位，使后来的唤醒不起作用（`ostd/src/sync/wait.rs`）。safe Rust 不保证 `drop` 会执行。
`Waiter` 泄漏后，`wake_up()` 把已退出的任务重新放进运行队列；调度器选中它，`switch_to_task` 便回到它退出时的位置，`exit_current` 接着执行末尾的
`unreachable!()`（`ostd/src/task/scheduler/mod.rs:545`；因为有 `#[track_caller]`，panic 信息里的位置是调用处 `task/mod.rs:223`）。

- **没有看到内存错误。** `Waker` 持有任务的 `Arc`，所以恢复执行时内核栈和上下文还在，日志里的引用计数为 1。只跑了这几个场景，不能据此排除其他情况。
- **内核里没有找到触发路径。** 在 `kernel/` 中搜索 `mem::forget`、`ManuallyDrop` 和 `Box::leak`，没有一处用在 `Waiter` 上。没有系统地找循环引用。所以这是 OSTD 的 API
  没有写明、也没有检查的一条要求，不是已知能由用户态触发的缺陷。
- **可能的改法**（没有试）：任务退出时记下标志，`unpark_target` 遇到已退出的任务就不入队；至少应在 `Waiter` 的文档里写明这条要求。标志与唤醒之间的竞争需要另外考虑。

## 版本

| 对象 | 版本 |
| --- | --- |
| asterinas（OSTD 和 OSDK） | `2912c5390`，没有本地改动；调度器是 OSTD 自带的 FIFO |
| cargo-osdk | 0.19.0，以 `OSDK_LOCAL_DEV=1` 从该提交装出 |
| 工具链 | nightly-2026-11-16 |
| QEMU | 10.2.1，KVM，1 个 CPU |
| 内核 ELF 的 sha256 | release `553beba63185e55a48565d8606ab51c66d2e08b613dd4f5e06df12cd47581ef3`<br>dev `f3b2576679fd2ad0217c3db4202583a51d3c068ed1bc086e81b4ea3b291f4448` |

只试了 x86-64。Asterinas 内核自带调度器和 panic 处理函数，没有在它上面试。

## 复现

```bash
bash run.sh /path/to/asterinas /tmp/work /tmp/logs   # 首次约 1 分钟
```

`kernel/` 是客户内核（`#![deny(unsafe_code)]`），`logs/` 是上述运行的完整控制台输出，摘要在 `logs/summary.txt`。脚本核对 asterinas 的提交，并要求没有本地改动。
