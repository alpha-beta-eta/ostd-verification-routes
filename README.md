# Anneal 能否用来验证 OSTD：实测调研

问题：Anneal 在 MIR 层做验证，它有没有难以处理的局限？目标是验证 OSTD，
进而验证整个星绽（Asterinas）内核。

## 结论

1. **目前不能直接用 Anneal 验证 OSTD。** `ostd` crate 原样无法捕获：它启用了
   `core_intrinsics`，这个 feature 始终被拒绝；它面向 `x86_64-unknown-none`，
   而 Anneal 只支持 `x86_64-unknown-linux-gnu`；它还有十几个必需的外部依赖。
2. **有些局限出自 MIR 这一层，扩充 Anneal 也消除不了。** 页表切换后地址如何
   翻译、中断何时到来、上下文切换后栈如何变化、设备如何读写内存，这些都不在
   Rust 抽象机里。内联汇编和 `.S` 文件的效果只能作为公理假设，或者交给机器层
   的模型证明。
3. **另一些局限是 Anneal 尚未覆盖。** 例如 `ilog2`、`read_volatile`、
   `Atomic::from_ptr`、含裸指针字段的结构体的 `&mut`。这些原则上可以补，但每补
   一项都要扩充可信语义。
4. **对 OSTD 影响最大的是组合问题。** 页表代码同时需要整数转指针、指针运算和
   原子操作。Anneal 的并发模式禁止前两项，顺序模式不支持第三项，所以
   `write_pte` 的原貌在两种模式下都无法捕获。
5. **纯计算的叶子函数可以验证。** `paddr_to_vaddr` 去掉 `debug_assert!` 后，
   已端到端证明。

建议：OSTD 的主体验证不要押在 Anneal 上。可以用它验证地址换算、位图、索引计算
这类叶子函数，前提是把它们抽成没有外部依赖的小 crate。

## 版本

| 对象 | 版本 |
| --- | --- |
| Anneal | google/anneal `67c96c46a` |
| Rust | nightly-2026-05-31（Anneal 固定） |
| Lean | 4.35.0（Anneal 固定） |
| Asterinas | `12374d133` |

Asterinas 自己用的是 nightly-2026-11-16，比 Anneal 固定的版本新。探针都是用
Anneal 的版本编译的。

## 局限分类

| 类别 | 内容 | 能否靠扩充 Anneal 解决 |
| --- | --- | --- |
| A. 硬件语义 | 页表与 TLB、中断、上下文切换、DMA、MMIO、内联汇编 | 不能，MIR 里没有这些信息 |
| B. 编译 | MIR 到机器码之间的编译器和链接器 | 不能，只能信任或另行验证 |
| C. 内存与并发 | 整数转指针、弱内存、别名模型三者的组合 | 难，属于语义设计问题 |
| D. 覆盖面 | 未建模的 core 函数、类型、trait 对象、外部依赖、目标平台 | 能，工作量问题 |
| E. 证明成本 | 语义很细，大数值常量会让内核检查超出内存 | 能缓解 |

A 类的规模：`ostd/src` 有 49,543 行 Rust 和 3,156 行 `.S`，约 109 处 `asm!`；
含 `unsafe` 的行有 1,405 行，其中 695 行在 `arch`，402 行在 `mm`。

C 类有两点要区分：

- `docs/trust-model.md` 说 Anneal 的语义只有单线程，但代码里已有实验性的
  `--concurrent`，它采用 ORC11 弱内存模型。文档落后于代码。
- `--concurrent` 与 `--experimental-tree-borrows` 不能同时使用，因此目前无法在
  同一个证明里既考虑弱内存，又检查 Tree Borrows 别名规则。

## 捕获实验

共 45 个探针，结果都与 `probes/cases.json` 中记录的预期一致。这些预期是根据先前
的运行写下的，因此“一致”只说明结果可以复现。完整结果见
[`results/probes.json`](results/probes.json)。

**“能捕获”只表示 Anneal 接受了这段代码，不表示任何性质得到了证明。**

代码的改动程度分四级：`verbatim` 是函数体照抄，`adapted` 是少量改写并补上
替身类型，`simplified` 是只保留关键操作，`feature` 是只测试某个 feature 能否
启用。

| 模块 | 原貌或接近原貌 | 简化后 |
| --- | --- | --- |
| 页大小计算 | `nr_subpage_per_huge` 能；`page_size` 不能（`ilog2`） | 能，`ilog2` 换成常量 |
| `paddr_to_vaddr` | Linux 目标能；裸机目标不能 | 能，且已证明 |
| `VmReader::read` | 不能：`core_intrinsics`；换成 `ptr::copy` 后，`&mut` 指向含裸指针的结构体也不支持 | 能，字段拆成参数 |
| 帧引用计数 | 不能：`dyn AnyFrameMeta` 的父 trait `Sync` | 能，去掉虚表，用并发模式 |
| 自旋锁 | `acquire_lock`、`try_acquire_lock` 能；`try_lock` 不能（返回 `Option<SpinLockGuard>`） | 能 |
| `write_pte` | 不能：并发模式禁止整数转指针，顺序模式不支持 `atomic::Ordering` | 改成非原子写或引用形式后能 |
| ID 分配 | 未测试，原版依赖外部 crate `bitvec` | 结构体形式不能，拆成参数后能 |
| 上下文切换 | 不能，没有 MIR 函数体 | 用 `--assume-stub` 能，但切换的效果是假设 |
| `mov cr3` | 不能，内联汇编 | 无 |

## 证明实验：`paddr_to_vaddr`

目录：[`proofs/paddr_to_vaddr`](proofs/paddr_to_vaddr)。规约是：对所有小于 2^46
的物理地址 `pa`，函数一定终止，并且恰好返回 `pa + 0xffff_8000_0000_0000`，不发生
回绕。此外还证明了，对任意合法参数，函数都满足 Anneal 的安全性要求。

结果是 `selected_unit_verified`，`taint_reasons` 为空，总耗时约 79 秒（当时另有
三个验证在同时运行）。

与原函数的差别：去掉了 `debug_assert!`。Anneal 捕获时关闭调试断言，但留下的
panic 死分支会使函数归入实验性的 Profile v2。原断言的上界改写成了规约的前提。

对照实验（`tools/controls.sh`）中，三个变体都被拒绝：

| 变体 | 失败处 | 说明 |
| --- | --- | --- |
| 上界放宽到 2^48 | `decide` 判定所需的不等式为假 | 直接对应会回绕的情形 |
| 规约基址加 1 | 算术引理无法通过类型检查 | 只说明这份证明不适用 |
| 代码里的移位量减 1 | 执行步骤的引理达到递归深度上限 | 只说明这份证明不适用 |

证明中的经验：起初内核检查超出内存，原因是它在比较含有大常量的项时不断展开。把
执行步骤的引理改成对任意程序和状态成立，再代入具体值，整个证明文件的检查时间就
降到约 0.3 秒。内核代码里到处是这种高位地址，这一点对后续工作有参考价值。

## 与 Verus（vostd）的关系

vostd 用 Verus 直接在源码层验证 OSTD，覆盖面远大于这里的实验。Anneal 的优势在于
检查的是 rustc 实际产生的 MIR，证明由 Lean 内核检查，不必信任 SMT 求解器。两者
都没有解决 A 类问题，仍需要硬件模型或公理。

## 没有验证的内容

- 除 `paddr_to_vaddr` 外，没有证明任何探针的性质，包括自旋锁的互斥性。
- 没有尝试捕获整个 `ostd` crate；上面的判断来自对各项障碍的单独测试，以及
  Anneal 文档对外部依赖的限制。
- `btree_cursors` 的探针因编写错误无法编译，已删去，对它没有结论。
- 探针用了替身，例如把 `abort` 写成死循环，把锁的 guard 写成空操作。
- 其他 `feature` 探针只含一个简单函数，不能说明该 feature 的实际用法受支持。
- 只测了 x86-64。

## 复现

需要 Linux 或 WSL、`rustup`、`bwrap`，以及由 `elan` 安装的 Lean 4.35.0。工具默认放在
`$HOME/anneal-eval`，可用 `ANNEAL_EVAL` 修改。

```bash
tools/setup.sh /path/to/anneal
python3 tools/run_probes.py
tools/verify.sh proofs/paddr_to_vaddr
tools/controls.sh
```

`controls.sh` 会同时启动四个验证，在 32 线程、23 GB 内存的环境中约需 80 秒。

## 许可证

`probes/` 和 `proofs/` 中的 Rust 代码摘自或改写自
[Asterinas](https://github.com/asterinas/asterinas)，按 MPL-2.0 授权，全文见
[`LICENSE-MPL`](LICENSE-MPL)。
