# OSTD 验证路线的对比实验

2026-12-24 的会议定了两条方针：选一条**对 agent 的 token 消耗友好**的技术路线；
选一个**见效快**的验证目标，先拿出一个大成果。最小要宣称的性质是 No-UB 和
panic-free。会上列出的路线有 Anneal、Verus（vostd）、unsafe-Verus、verusLens、
MachCSL、Aeneas 和 Rattle。本文对这些路线做了实测，并补了会上没有列出的 Kani。
Anneal 的详细结果见[Anneal 报告](anneal.md)，本文只引用其中的数字。

## 结论

1. **按证明量算，Verus 比 Anneal 省一到两个数量级。** 同样五个 OSTD 小函数，
   Verus 每个只要 3 到 10 行规约和证明，Anneal 要 206 到 986 行。Verus 每个文件
   检查约 2 秒。代价是 Verus 不接受原样的裸指针解引用和整数转指针，代码要改写成
   带权限（`PointsTo`）的形式。
2. **Kani 是最快拿到“有界的 No-UB 与 panic-free”的办法。** 打两处依赖补丁后，
   整个 `ostd` crate 能在 Kani 下编译，可以直接对原样的 OSTD 函数写 harness。
   `page_size` 和 `VmReader::read` 都是 Anneal 捕获不了的函数，用 Kani 各写十几行
   harness，几秒钟验证完。但结论只在给定的界内成立，Kani 也不检查别名规则；遇到
   `bitvec` 这类复杂的库，几分钟也得不出确定的结论。
3. **MachCSL 走机器码路线，成本按指令数增长，对 OSTD 不划算。** 只调用一次
   `println!` 的最小 OSTD 内核，RV64 release 构建就有 67,918 条指令，是 xv6 整个
   内核（8,725 条）的 7.8 倍。按 xv6 的比例线性外推，仅这个空内核就要约 560 万行
   证明、约 37 亿输出 token。机器码证明也给不出 Rust 意义上的 No-UB。它适合用来
   证明汇编、页表切换和陷入这些 Rust 工具看不到的部分。
4. **Aeneas 不适合 OSTD。** Charon 能把整个 `ostd` 抽取出来（102 MB，只有 2 个
   非致命错误），但 Aeneas 翻译时崩溃。五个小函数里，裸指针的函数体被换成
   `sorry`，原子加的效果在翻译中丢失。这个判断只针对 OSTD；它在内核安全代码上的
   表现见 [OSTD 与内核的可行性](feasibility.md)。
5. **vostd 已覆盖 37.7%，最近两个月每月新增约 2,400 行已验证的可执行代码。** 这两个
   月统计口径也变了，增量里可能有一部分来自口径。按这个速度，剩下的 12,065 行未验证
   代码线性外推约需 5 个月，但剩下的多半是 `arch`、汇编和并发，会更慢。

**建议**：

- **主线用 Verus（vostd），由 agent 推进。** 它在 token 上最省，已有 OSTD 的规约
  骨架，KVerus 的 agent 证明也已被上游接受。
- **快速成果用 Kani 做有界扫描。** 对 OSTD 的公开 unsafe API 和带 `# Panics`
  文档的函数逐个写 harness，产出一份“在给定界内没有越界、溢出、空指针和意外
  panic”的报告。对外必须写明是有界的，并且不含别名检查。
- **MachCSL 只用在边界上。** 汇编和硬件原语用 MachCSL 证明，在 ABI 处与 Verus 的
  规约对接。这一点与 [MachCSL 调研](machcsl.md#5-应用-spec-驱动能否与源码层工具verusanneal结合)的建议一致。
- **借用 MachCSL 自顶向下的结构，不借用它的层次。** 用一个最小客户内核写闭合的
  顶层定理，缺什么 OSTD 规约就补什么。附录 B 的
  [主定理](verus-ostd.md#主定理的形式化陈述)可以作为起点。

还没有回答的：verusLens 没有公开资料，本文没有评估。unsafe-Verus 的盘点见
[单独的文档](unsafe-verus.md)。能否为全部汇编写出规约、是否需要 Iris，见
[汇编的规约](asm-spec.md)。

## 公共基准：五个函数

五个函数取自[Anneal 报告](anneal.md#证明成本五个例子)，都是从 OSTD 摘出或简化的小函数。
每个工具都尽量照原样处理，必须改写时说明改了什么。

| 函数 | Anneal（规约 + 证明） | Verus（规约 + 证明） | Aeneas | Kani |
| --- | --- | --- | --- | --- |
| `paddr_to_vaddr` | 19 + 206 | 4 | 能翻译 | 未测 |
| `next_free`（循环） | 31 + 395 | 10 | 能翻译 | 未测 |
| `write_pte_ptr`（裸指针写） | 35 + 266 | 3，签名加一个 `Tracked<&mut PointsTo>` 参数 | 函数体变成 `sorry` | 未测 |
| `inc_count`（原子加） | 17 + 986 | 0，靠可信规约 | 翻译后丢失效果 | 未测 |
| `cpu_id`（类型不变量） | 40 + 531，安全函数要改标 `unsafe` | 4，保持安全函数 | 能翻译 | 未测 |

Kani 一列没有测，因为 Kani 可以直接处理原样的 OSTD 函数，见[下文](#kani)。

### Verus

文件在 [`routes/verus-bench`](../routes/verus-bench)。四个能验证的例子都通过，
另外让两个 agent 从零证明同一个内核函数 `FileRange::merge`：Anneal 用了 27.4 万 token、
13.9 分钟，Verus 用了 4.7 万 token、34 秒，见
[Anneal 报告](anneal.md#内核函数和-agent-的成本)。

每个检查约 2 秒。规约与 Anneal 版大致相同：`paddr_to_vaddr` 要求
`pa < 2^46` 并给出精确结果；`next_free` 返回第一个空闲位置；`write_pte_ptr` 写入
指定值。

- **原样不能验证的两处。** `write_pte_ptr_verbatim.rs` 直接解引用裸指针，Verus 报
  “only supports raw pointers through the permissioned `raw_ptr` interface”。
  `write_pte_orig.rs` 是 `write_pte` 的原貌，先把整数转成
  `*mut AtomicUsize` 再原子写，Verus 报“does not currently support this cast”。
  所以 OSTD 中这类代码要改写成 `PointsTo` 加 `expose_provenance` 的形式，vostd
  正是这样做的。
- **类型不变量是 Verus 的明显优势。** `#[verifier::type_invariant]` 让
  `storage_of` 保持安全函数，构造函数是否保持不变量由 Verus 自动检查。Anneal 做
  不到这一点，见[Anneal 报告](anneal.md#cpu_id类型不变量)。
- **原子操作直接信任。** `inc_count` 原样通过，因为 vstd 对
  `AtomicU64::fetch_add` 只有一条 `assume_specification`，规定它不会展开
  （`vstd/std_specs/atomic.rs:89`），没有并发语义。要证明计数正确，得改用
  `atomic_with_ghost!`。
- **对照。** 改坏四处，全部被拒绝：`from_raw` 的 `<` 改成 `<=`（“constructed value
  may fail to meet its declared type invariant”）；上界放宽到 2^48（溢出）；循环
  条件改成 `<=`（下标越界）；去掉权限前提（前提不满足）。
- **Verus 的 No-UB 有缺口。** Verus 的裸指针模型不检查 Stacked/Tree Borrows 别名
  规则，原子操作按 SC 建模。Anneal 有实验性的 Tree Borrows，Miri 检查得最全，
  但都不是 Verus 能给的。

### Aeneas

输入在 [`routes/aeneas/bench.rs`](../routes/aeneas/bench.rs)，输出在
[`Bench.lean`](../routes/aeneas/Bench.lean)。没有写 Lean 证明。

- 三个安全函数翻译正常。
- `write_pte_ptr` 报“Aeneas does not yet support dereferencing raw pointers”，函数体
  只剩 `sorry`。
- `inc_count` 的参数 `&AtomicU64` 被翻译成按值传入的 `Atomic U64`，`fetch_add`
  成了一条公理，返回 `Unit`。翻译后的函数不修改任何状态，在它上面证明的结论
  与原函数无关。

## Verus（vostd）

vostd 在 gh-pages 分支的 `stats/history.json` 记录了每次提交的覆盖率。最新一点
（`d31b644c7`，2026-12-25）：

| 项目 | 行数 |
| --- | --- |
| 可执行代码总量（按 mainline 归一） | 25,294 |
| 已验证 | 9,545（37.7%） |
| 可信边界 | 724 |
| 未验证 | 12,065 |
| 不在计划内（`boot`、`iommu`、`tdx_guest` 等） | 2,960 |
| 规约 + 证明 | 42,367 |
| 已验证的 API | 504，其中 mainline 中存在的 454 |

逐月的已验证行数：2025-08 为 355，2026-05 为 3,413，2026-10 为 4,791，2026-11 为
7,175，2026-12 为 9,545。最近两个月每月增加约 2,400 行。总量在 2026-11 从 15,836
跳到 20,256，12 月又到 25,294，是统计口径变化，不是代码变多，所以覆盖率的百分比
前后不能直接比。

规约加证明与已验证代码之比从 2026-07 的约 10.7 降到 2026-12 的 4.4，
Atmosphere 报告的是 3.32（见[文献调研](literature.md#11-verusvostd-现行路线)）。

附录 B 盘点的 224 条未证明假设（`bc8c9561f`）仍然适用。其中“Verus 自身限制”只有
9 条，大头是指针与内存布局（57）和硬件行为（40）。

## Kani

Kani 0.69.0（CBMC 6.11.0）。文件在 [`routes/kani`](../routes/kani)。

### 整个 `ostd` 能编译

| 尝试 | 结果 |
| --- | --- |
| 原样 `cargo kani --only-codegen` | 122 个错误，全是找不到 `x86_64`、`acpi`、`tdx_guest` 等依赖：它们只对 `x86_64-unknown-none` 启用，Kani 只能用主机目标 |
| 依赖改为对 `x86_64-unknown-linux-gnu` 启用 | 4 个错误：`x86_64` 0.15.5 缺两个 `Step` 方法（Kani 自带的 Rust 比 Asterinas 的新）；`unwinding` 的 `eh_personality` 与 Kani 链接的 `std` 重复 |
| 补上 `Step` 方法，去掉 `personality` feature | 1 个错误：`tdx-guest` 含 `global_asm!` |
| 加 `-Z unstable-options --ignore-global-asm` | 编译通过 |

补丁见 [`host-target.patch`](../routes/kani/ostd/host-target.patch) 和
[`x86_64-step.patch`](../routes/kani/ostd/x86_64-step.patch)。`core_intrinsics` 等
nightly feature 都没有问题，而 Anneal 一直拒绝 `core_intrinsics`。

### 原样的 OSTD 函数

harness 在 [`kani_proofs.rs`](../routes/kani/ostd/kani_proofs.rs)，以
`#[cfg(kani)] mod kani_proofs;` 加进 `ostd/src/lib.rs`，被测代码不改。

| harness | 内容 | 结果 | 耗时 |
| --- | --- | --- | --- |
| `page_size_all_levels` | 对 1 到 4 级，`page_size` 不 panic，并等于 `4096 << 9(level-1)` | 通过 | 3 秒 |
| `page_size_level_zero_panics` | 0 级时减法溢出 | 按预期 panic | 2 秒 |
| `vm_reader_read_copies` | 源 4 字节、目标 6 字节、起点任意时，`VmReader::read` 拷贝 `min(remain, avail)` 字节，内容一致，不越界 | 通过（关闭调试断言） | 6 秒 |

- **调试断言要关掉。** `VmReader::from_kernel_space` 用 `debug_assert!` 检查地址
  在内核空间。Kani 给的栈地址不在那里，所以必然失败。关闭调试断言，等于假设
  缓冲区确实在内核空间。
- **对照。** 把 `read` 改成只看读端剩余（`self.remain()`），Kani 在真实的
  `memcpy`（`ostd/src/mm/io/copy.rs:165`）报出“memmove destination region
  writeable”失败。
- **只是有界的。** 结论只覆盖 4 字节和 6 字节以内的缓冲区。

### 外部库会拖垮 CBMC

`IdAlloc`（`ostd/libs/id-alloc`）建立在 `bitvec` 上，代码本身没有 `unsafe`，但
`bitvec` 内部大量使用裸指针。harness 见
[`id-alloc/proofs.rs`](../routes/kani/id-alloc/proofs.rs)。

| harness | 结果 |
| --- | --- |
| 容量固定为 2，连续三次 `alloc` | 25 秒通过 |
| 容量取 0 到 2 的任意值，一次 `alloc` | 1341 项检查无一失败，但 `bitvec` 迭代器的展开界不够，结论不确定 |
| 任选操作序列并检查不变量，容量 ≤ 1、1 步 | 14 GB 内存上限内耗尽内存；符号执行展开约 88 万步 |
| 同上，容量 ≤ 2、1 步；≤ 2、2 步；≤ 3、2 步 | 分别 74、291、417 秒跑完；1701 项检查无一失败，但 `bitvec` 内部循环的展开界不够，结论不确定 |

容量 ≤ 1 那一档耗尽内存、更大的几档反而跑完，原因没有查明。

结论：Kani 对 OSTD 自己的叶子代码很顺手。对 `bitvec` 这类泛型重、循环多的库，
要么调高展开界并承受更长的时间，要么写桩函数（stub）或改用简单的位图模型。

## Aeneas 与 Charon

Charon `bea3fcc27`（Aeneas `b8ec57b5` 的 `charon-pin` 指定的版本），在主机目标上
运行，依赖补丁与 Kani 相同的第一步。

| 对象 | Charon | Aeneas |
| --- | --- | --- |
| `id-alloc` | 通过，2.5 MB | 在 `bitvec` 的 `BitStore` trait 上内部错误，退出 |
| 整个 `ostd` | 通过，102 MB，2 个非致命错误（trait 实现缺 `clone`） | 翻译 `core::Iterator` 的方法签名时崩溃。崩溃前已有 6,193 条内部错误、76 处内联汇编、28 处 trait 对象、19 处函数指针类型 |

用 Aeneas 只能先用 Charon 的 `--start-from` 选出一小块安全代码，并把依赖设成
不透明。这与官方的定位一致：它面向安全的 Rust，SymCrypt 是成功案例（见
[文献调研](literature.md#13-aeneascharon-加纯函数式翻译到-lean)）。

## MachCSL

### 仓库

`asterinas/vostd-machcsl` 更新到 `65abf94`（2026-12-24，加入 Sv48/Sv57），比之前用的
`42da305` 新两个提交。Lean 4.37.1 下：

- `lake build` 通过，2,475 个任务，32 线程约 5.5 分钟；`lake test` 通过，约 33 秒。
- `MachCSL/` 共约 72,000 行 Lean，没有 `sorry`。
- 还没有 ELF 加载，也没有任何 OSTD 的证明。路线图的下一步 M0 是证明 `_start` 的
  第一条指令。

后来 `ai-playground` 分支在约 50 小时内把 M0 从复位证到了帧元数据初始化中的
`core::fmt::write`，覆盖 4,391 个 PC，平均每 PC 约 15 行 Lean。这只是一条执行
路径，与下面按 xv6 的外推不可直接比较，见 [vostd-machcsl 的进展](vostd-machcsl.md)。

### 最小 OSTD 内核有多大

按路线图 M0 的做法，用 OSDK 0.19.0 生成默认内核（只调用一次 `println!`），
依赖 crates.io 上的 `ostd` 0.19.0，与 `2912c5390` 的 `VERSION` 相同。按
`ostd` 的固定提交构建时，OSDK 生成的 base crate 又从 crates.io 引入了一份 `ostd`，
两份冲突，所以没有用固定提交。

| 目标 | profile | 指令数 | 其中 `ostd` |
| --- | --- | --- | --- |
| RV64 | release | 67,918 | 25,130 |
| RV64 | dev | 273,612 | |
| x86-64 | release | 106,484 | 32,393 |
| x86-64 | dev | 498,875 | |

RV64 release 中其余主要是 `osdk_heap_allocator`（10,450）、`core`（7,027）、
`alloc`（4,763）、展开用的 `gimli`（4,444）和设备树解析 `fdt`（3,196）。计数用
[`insn_by_crate.py`](../routes/machcsl/insn_by_crate.py)，按反汇编中所在的符号
归属 crate，内联进别处的代码算在调用者名下。

### 成本外推

xv6 的数字取自 MachCSL 论文 v4（见 [MachCSL 调研](machcsl.md)）：内核专属证明
724,667 行，约 83 行每条指令；agent 活跃 2,170 小时，输出 4.70 亿 token。

按指令数线性外推，仅上面的空内核（7.8 倍）就需要约 560 万行证明、约 1.7 万
agent 小时、约 37 亿输出 token。这只是粗估，而且偏低：

- 空内核只走到启动路径，真正使用 OSTD 的内核更大。
- 论文说抽象设计和并发不变式要人来做，工作量随规模超线性增长。
- 证明针对一个具体的二进制。`rustc` 升级会大面积改变代码生成；对任意 safe 内核
  成立的结论，还要另外建立 Rust 层的论证。

所以 MachCSL 在 OSTD 上最合适的位置是边界：约 3,000 行 `.S` 和 85 处 `asm!`、
页表切换、陷入入口。这些恰好是 Verus 和 Anneal 都看不到的地方。

## 其他路线

- **Anneal**：见[Anneal 报告](anneal.md)。会上问的“unsafe-Anneal”，即自底向上地用
  Anneal 证 unsafe 代码，卡在三处：整数转指针、原子操作和别名模型不能同时使用；
  没有类型不变量；证明量比 Verus 大一到两个数量级。
- **unsafe-Verus**：见[单独的文档](unsafe-verus.md)。它是昱玮写的一个 Codex 技能，
  从 unsafe 操作沿调用链回溯，借助 KVerus 写规约、用 Verus 检查；照它自己的漏检
  分析，与 Google 的 unsafe-rust 审查技能相比漏了 45 项，主要是没把关键性质列为
  验证目标。OSTD 的 1,265 处 unsafe 中，
  Verus 原样能接受的占 44%，9% 完全不支持；vostd 含 unsafe 的 500 个函数只验证了
  113 个，`arch` 一侧几乎没有。我们在 `mm/heap` 上盲测了这个技能：它独立找到了
  一个已知的契约违例，但因为抽取模型时改写了 `meta_mut()`，漏掉了已知的
  use-after-free（asterinas#4252）。
- **verusLens**：没有找到公开资料，没有评估。
- **Rattle**：会上已基本放弃，没有评估。

## 版本

| 对象 | 版本 |
| --- | --- |
| Asterinas | `2912c5390`（2026-12-25），工具链 nightly-2026-11-16 |
| vostd | `d31b644c7`（2026-12-25） |
| Verus | asterinas/verus fork `68d80057`，报告版本 0.2026.11.08，Rust 1.99.1 |
| Kani | 0.69.0，CBMC 6.11.0，自带工具链 beta-2026-12-22 |
| Charon | `bea3fcc27`（0.1.343） |
| Aeneas | `b8ec57b5`（2026-12-25） |
| vostd-machcsl | `65abf94`（2026-12-24），Lean 4.37.1 |
| OSDK、最小内核 | cargo-osdk 0.19.0，crates.io `ostd` 0.19.0 |

各项结果的原始记录在 [`results/routes.jsonl`](../results/routes.jsonl)。

## 复现

都在 Linux 或 WSL 中运行。WSL 只有 23 GB 内存时，CBMC、Charon 和 Aeneas 一次只能
跑一个，否则 WSL 会崩溃。

```bash
# Verus：用 vostd 构建好的 Verus
export VERUS_Z3_PATH=/path/to/vostd/tools/verus/source/z3
for f in routes/verus-bench/*.rs; do /path/to/vostd/tools/verus/source/target-verus/release/verus $f; done

# Kani：在 asterinas 2912c5390 的副本中
git apply routes/kani/ostd/host-target.patch   # 再按补丁中的路径放好打过补丁的 x86_64 0.15.5
cp routes/kani/ostd/kani_proofs.rs ostd/src/ && echo -e '#[cfg(kani)]\nmod kani_proofs;' >> ostd/src/lib.rs
cd ostd && cargo kani -Z unstable-options --ignore-global-asm --harness kani_proofs::page_size_all_levels
RUSTFLAGS="-C debug-assertions=off" cargo kani -Z unstable-options --ignore-global-asm --harness kani_proofs::vm_reader_read_copies

# Charon 与 Aeneas
charon cargo --preset=aeneas --dest-file ostd.llbc
aeneas -backend lean -dest out -split-files ostd.llbc
```

## 资料

- [文献调研](literature.md)：各工具的能力、OS 验证案例和 agent 驱动验证的成本。
- [MachCSL 调研](machcsl.md)：论文的方法、成本，以及对 OSTD 的适用性。
- [vostd-machcsl 的进展](vostd-machcsl.md)：M0 证到哪里、我们的复现。
