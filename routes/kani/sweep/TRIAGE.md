# 内核 Kani 扫描失败项的判断

2026-12-27，asterinas `2912c5390`。内核扫描有 590 个检查因 panic、溢出或内存错误而失败。
这里给每一个定类，结果在 [`results/kani-triage-kernel.jsonl`](../../../results/kani-triage-kernel.jsonl)，
每行含出错位置、类别和理由。

## 结论

**没有发现新的、用户程序能触发的缺陷。** 590 个中 560 个是误报，另外 30 个对应已知缺陷、
内存耗尽或潜在问题。590 个检查只对应 441 个源码位置，因为泛型函数会重复计数。

| 类别 | 数量 | 含义 |
| --- | --- | --- |
| `state` | 264 | 全局 `Once`、当前任务、TSC 频率等没有初始化 |
| `precondition` | 160 | 参数或字段取了调用者给不出的值 |
| `tool` | 136 | `field_ptr!` 的辅助函数 88 个，对原子操作无效的 `Ordering` 42 个，从不调用的类型层函数 6 个 |
| `known` | 10 | 上游已有 issue |
| `oom` | 10 | 分配失败时直接 `unwrap` |
| `latent` | 9 | 现在触发不了，或只有设备异常、磁盘很大时才出错 |
| `defect` | 1 | exFAT 时区符号错误，之前已在 [QEMU](../../exfat-qemu/REPORT.md) 中复现 |

## 真实的问题

**已有 issue 的**

- exFAT 超级块：[#3800](https://github.com/asterinas/asterinas/issues/3800) 的簇数加法，和
  [#3799](https://github.com/asterinas/asterinas/issues/3799) 的 `sector_per_cluster_bits + sector_size_bits`。
  后者是 `u8` 加法，溢出发生在上限检查之前。
- GPT 分区大小：[#4416](https://github.com/asterinas/asterinas/issues/4416)。
- `Coeff` 与 `SafePtr::byte_offset`：[#4533](https://github.com/asterinas/asterinas/issues/4533)、
  [#4534](https://github.com/asterinas/asterinas/issues/4534)、[#4532](https://github.com/asterinas/asterinas/issues/4532)。

**内存耗尽**

创建管道、pty 和 cgroup 时，分配失败会 `unwrap`。管道这一处我们在 QEMU 里复现了：uid 1000 的
进程反复 `fork`，每个子进程打开 509 个管道，2 GB 内存的虚拟机在约 60 个子进程后 panic，位置是
`ring-buffer/src/lib.rs:104`，debug 和 release 相同。它已公开为
[#4527](https://github.com/asterinas/asterinas/issues/4527)，修复
[PR #4528](https://github.com/asterinas/asterinas/pull/4528) 尚未合并。pty 和 cgroup 两处只读了代码，
一般性的问题见 [#3161](https://github.com/asterinas/asterinas/issues/3161)。

**潜在问题**（都只读了代码，没有复现；用关键词没有在上游搜到）

| 位置 | 问题 | 触发条件 |
| --- | --- | --- |
| `virtio/src/device/input/device.rs:288` | 断言设备没有提供任何特性位，而不是忽略不认识的位 | 设备提供 0 到 23 或 50 位以上的特性 |
| `virtio/src/device/entropy/device.rs:228` | 没有检查设备报告的长度是否超过缓冲区，随后 `unwrap` | 设备返回过大的长度 |
| `pci/src/cfg_space.rs:558` | BAR 没有可写的地址位时减法下溢 | 设备异常，只影响 debug 构建 |
| `mlsdisk/.../crypto_log.rs:1008` | 打开的日志超过 102³ 个数据块（约 4 GiB）时减法下溢 | 目前内核没有真正使用 mlsdisk |
| `aster-util/src/fixed_str.rs` | `FixedCStr` 是 `Pod`，可以从用户内存直接读入，但它的方法假定一定有 NUL（5 个检查） | 将来有代码对用户传入的值调用这些方法 |

## 判断的方法和可信程度

- 标准库内部报错的 323 个检查，逐个列出了函数体里可能失败的表达式来核对。
- 其余的读了出错位置的源码。参数可能来自用户、磁盘或设备的，追到了调用者，例如 `connect`
  的地址族、控制消息长度、ext4 extent、控制台字体和 `flock`，它们都先做了检查。
- 只在内核内部使用的函数，多数根据类型不变量和函数注释判断，没有逐个追调用者。
- **这是人工阅读，不是证明。** `precondition` 和 `state` 表示“没有发现能触发的路径”。写出这些
  前提并让 Verus 检查，才能把它们变成结论。
- 失败的检查会挡住后面的代码，所以这些函数里还可能有没暴露的问题。另有 554 个检查因不支持、
  超时或展开不足而没有结论，不在这次判断范围内。

## 复现

```bash
# 需要扫描时留下的原始 json，每个部分一个文件
python3 routes/kani/sweep/verdict.py results/kani-sweep-kernel.jsonl <原始 json 目录> results/kani-triage-kernel.jsonl
```

类别由 `verdict.py` 里的规则给出，规则记录的是阅读结论，内核更新后要重新核对。`triage.py` 原先读错了
位置字段，已改正；`results/kani-sweep-*.jsonl` 是用旧脚本生成的，其中的 `loc` 仍为空。
管道的复现程序是 [`pipe-oom.c`](pipe-oom.c)，静态编译后作为 `init` 启动。
