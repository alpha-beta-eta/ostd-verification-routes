# 用 Verus 验证 OSTD 的 unsafe 代码

会议纪要里的“unsafe-Verus”是昱玮的
[unsafe-verus](https://github.com/Marsman1996/unsafe-verus/tree/f398ff6) 技能。
它不是 Verus 的扩展，而是一份给 Codex 的工作规范：从每个 unsafe 操作出发，沿调用链
回溯安全条件，借助 [KVerus](https://github.com/asterinas/KVerus) 写规约，再用 Verus
逐个函数检查。

本文回答四个问题：unsafe-verus 技能怎么做、在 OSTD 上漏掉了什么；OSTD 的 unsafe
代码用了哪些构造；Verus 对每种构造支持到什么程度；vostd 现在实际验证了多少 unsafe
代码。第一个问题根据该技能仓库中的材料，后三个是我们独立做的盘点，说明 Verus 本身
能接受 OSTD 的哪些 unsafe 代码，也就决定了这个技能能走多远。

## 结论

1. **unsafe-verus 的首要瓶颈是漏列验证目标，而不是证不出来。** 照它自己的
   漏检分析，对照 Google 的 unsafe-rust 审查技能在 OSTD 中报告的问题，它漏了
   45 项：34 项关键性质根本没有列为验证目标，11 项局部模型验证通过，但缺固件、
   设备、汇编与跨核同步、链接器或全局生命周期的证据。分析引用的报告没有提交进
   仓库，这两个数我们无法核对。我们自己在 `mm/heap` 上
   [盲测](#试用在-mmheap-上盲测)了一次：它独立发现了一个已知的契约违例，
   却把另一个已知的 use-after-free（asterinas#4252）所破坏的不变量标成了已验证，
   因为抽取模型时把出问题的 API 改写掉了。
2. **Verus 按设计不验证 unsafe Rust。** 它的项目目标写着不打算“verify unsafe Rust
   code (instead, verification will rely on Rust's type safety)”
   （`source/docs/project-goals.md:13`）。unsafe 操作要改写成 vstd 里带 ghost 权限的
   接口，这些接口本身是可信的。
3. **按构造算，OSTD 的 1,265 处 unsafe 中，Verus 原样能接受的占 44%。** 另有 11%
   改写成权限接口即可，24% 要新写可信规约，9% 完全不支持（汇编和 `static mut`），
   13% 无法归类。
4. **vostd 只验证了约五分之一的 unsafe 代码。** vostd 中含 unsafe 的 500 个可执行
   函数，113 个（23%）在 `verus!` 里得到验证，371 个（74%）在 `verus!` 之外，
   根本没有验证，16 个是 `external_body`。按 unsafe 块算是 525 块中的 111 块。
   `arch` 模块 253 个函数只验证了 1 个。
5. **已验证的部分也依赖偏弱的可信规约。** vostd 给 `slice::from_raw_parts` 写的
   规约没有前提，只保证长度，所以调用它的已验证代码不检查指针有效、对齐和越界。
6. **No-UB 有三处结构性缺口。** Verus 不建模别名规则（Stacked/Tree Borrows），
   原子操作按 SC 实现、没有弱内存模型，`global_asm!` 被静默跳过。这些不是补规约
   能解决的。

对路线选择的含义：

- 自底向上用 Verus 推进 unsafe 代码，`mm` 这类以指针运算和元数据为主的模块可行，
  vostd 已经证了其中 85 / 144 个函数。
- `arch` 一侧的瓶颈是汇编、MMIO 和 `static mut`，Verus 只能当作可信边界。这正是
  MachCSL 或其他机器码层工具要补的部分。
- 宣称 No-UB 时要写明：没有别名检查，原子操作按 SC，可信规约要单独审查。
- 用 unsafe-verus 时，要拿独立的审查结果检查规约是否漏列了性质，例如
  [asterinas#3920](https://github.com/asterinas/asterinas/issues/3920) 列出的问题。
  它常在抽出的副本或局部模型上验证，对外要分开写模型证明了什么、原程序成立什么。

## unsafe-verus 技能

前两节根据该仓库 `f398ff6`（2026-12-25）中的材料，第三节是我们的试用。

### 做法

技能的规范在
[`skills/unsafe-verus/SKILL.md`](https://github.com/Marsman1996/unsafe-verus/blob/f398ff6/skills/unsafe-verus/SKILL.md)，
要点如下。

- **从操作往上回溯。** 先对照
  [Rust UB 核对表](https://github.com/Marsman1996/unsafe-verus/blob/f398ff6/skills/unsafe-verus/references/rust-ub.md)
  （按 Rust Reference 1.100.1 的规则编号整理）列出每个 unsafe 操作处必须成立的
  条件，再沿调用链逐个调用点向上追，直到每条路径都找到建立该条件的地方。条件
  涉及共享状态时，还要追到建立它的生产者，以及义务有效期内能改变它的写入和析构。
- **每条 Safety 注释都写成规约。** `# Safety`、`// SAFETY:` 和 `unsafe trait` 的
  每个实现都要登记。调用者的义务写成 `requires`，实现者的承诺写成 `ensures` 或
  不变量。无法写成规约的条款也要列出，并写明缺什么。
- **禁止消掉义务。** 不得用 `assume`、`admit`、无依据的外部规约或跳过函数体来
  通过验证。在抽出的副本里加的 `requires` 必须能追溯到原程序的证据或明示契约。
- **结果分四档：** Verus 已验证、仅核查源码、依赖受信契约、尚未验证。

它用的是 Verus 主线 `0.2026.12.20.966418d` 和 KVerus `6f3257f`，与本文探针用的
asterinas/verus fork 不是同一个版本，下文的支持情况可能有出入。

### 漏检分析

[`database/asterinas/doc/examples/`](https://github.com/Marsman1996/unsafe-verus/tree/f398ff6/database/asterinas/doc/examples)
把 unsafe-verus 的结果与 Google 的
[unsafe-rust 审查技能](https://github.com/google/rust-skills/tree/4b4f8b25d19c5ad3ad78b23c4c55ac35adad75a3/unsafe_rust_review_experimental)
对比。后者不做形式化验证，只让 Codex 审查代码，在 OSTD 中报告的问题汇总在
[asterinas#3920](https://github.com/asterinas/asterinas/issues/3920)，其中能从
OSTD 外部触发的 30 个另立了 issue。unsafe-verus 漏掉的 45 项分为两种。

关键性质没有列为验证目标的 34 项，按源码注释提供了多少信息再分：

| 注释提供的信息 | 项数 | 例子 |
| --- | ---: | --- |
| 普通注释已写明完整要求 | 6 | Slab 空闲链上的槽须属于当前 Slab（[asterinas#4252](https://github.com/asterinas/asterinas/issues/4252)）；漏掉的是元数据变化后这条规则仍须成立 |
| 注释只给出部分条件 | 17 | 注释要求映射 RMRR 保留区，没写出 VT-d 规范要求的恒等映射 |
| 注释中没有关键条件 | 11 | VT-d 故障状态寄存器的 PFO 位要写 1 才能清除 |

局部模型验证通过、但证据不足的 11 项：

| 缺少的模型 | 项数 | 例子 |
| --- | ---: | --- |
| 固件、引导加载器和平台配置 | 4 | x86 多核启动时，每个收到广播的处理器是否都有启动记录 |
| 设备行为和硬件状态 | 2 | CPU 访问 MMIO 没有越界，但设备发起 DMA 能访问哪些内存（[asterinas#3905](https://github.com/asterinas/asterinas/issues/3905)） |
| 汇编、中断和跨处理器同步 | 2 | RISC-V 启动核写入的两项数据，另一个核首次读取时能否看到 |
| 编译器后端和链接器语义 | 2 | 两个链接符号之间的异常表条目是否属于同一次分配 |
| 跨任务的全局生命周期 | 1 | 任务切换后，借用的任务引用是否早于最后一个所有者释放（[asterinas#3897](https://github.com/asterinas/asterinas/issues/3897)） |

案例页引用的 `comment-sources-40.md`、`unsafe-verus-vs-unsafe-rust-report.md`、
`caller-recheck.md` 和 `ostd/` 下的验证文件都没有提交进仓库，所以上面的项数、
对比的分母以及每项的验证结果都无法核对。

### 试用：在 `mm/heap` 上盲测

上面两节只读了材料。为了看这个技能实际产出什么，我们让一个 Claude agent 严格按
`SKILL.md` 对 OSTD 的 `ostd/src/mm/heap`（`2912c5390`，四个文件共 532 行）跑了
一遍。技能是为 Codex 写的，换成 Claude 执行，结果只能说明这套工作规范能引出什么，
不代表 Codex 上的表现。试用前不让 agent 看 Asterinas 的 issue 和任何审查报告，
事后再拿已知问题对照。产物在
[`routes/unsafe-verus/trial`](../routes/unsafe-verus/trial)，报告是其中的
[`REPORT.md`](../routes/unsafe-verus/trial/REPORT.md)。

先在 Verus 0.2026.12.20.7c69201 上复现了技能自带的
[`examples/lookup.rs`](https://github.com/Marsman1996/unsafe-verus/blob/f398ff6/examples/lookup.rs)，
结果与 README 一致（2 verified）。技能调试用的 `966418d` 没有发布二进制，它是
这个发布版加上一个未合并分支的 3 个提交；试用中没有遇到能归因于这个差别的问题。

**过程。** 约 30 分钟，70 次工具调用，24 万 token，26 次 Verus 运行。
agent 没能让 Verus 直接检查 OSTD crate：堆代码依赖帧分配器、帧元数据和宏，
整体构建又超出了机器限制。所以它把四个文件转写成一个 1,238 行的抽取模型，其中约
600 行是规约、证明和 7 条标明的可信契约，每处改写都按 KVerus 的规则保留了原文。
最终一次全文件运行是 45 个验证通过、1 个失败，另用 5 个变异体确认检查不是空的。

**登记的条款。** 29 条：17 条在模型上由 Verus 验证（多数还依赖可信契约），9 条
只核查了源码或只能依赖可信契约（`Send`/`Sync`、外部符号、宏生成的代码等），
2 条尚未验证，1 条是 `HeapSlot::new` 的 Safety 条款本身，agent 把它精确化成了
规约。

**结果与已知问题对照：**

| 结果 | 对照 |
| --- | --- |
| F1：`AllocDispatch::alloc` 只比较 slot 的大小，不比较 `SlotInfo` 的种类，`dealloc` 却按 slot map 给出的种类重建 `HeapSlot`。遵守文档的 safe 分配器可以让 slab 中的 slot 以 `LargeSlot` 的身份回来，再经 `dealloc_large` 走到 `Segment::from_raw`，违反后者的 Safety 条款。Verus 在 `mod.rs:139` 处证不出前提，agent 写了见证引理并验证了修复 | 已知：[asterinas#3920](https://github.com/asterinas/asterinas/issues/3920) 的评论里有同一根因（方向相反的触发路径），判为 `CONTRACT-BROKEN`。我们核对了源码，结论成立 |
| F2：用户分配器可能从 `GlobalAlloc` 中展开 | 已知：源码自带待办注释，另有 [asterinas#3910](https://github.com/asterinas/asterinas/issues/3910) |
| B4：“空闲链只含本 Slab 的槽”标为已验证 | **漏检**：[asterinas#4252](https://github.com/asterinas/asterinas/issues/4252) 正是这条性质被 safe 代码破坏：通过公开的 `UniqueFrame::meta_mut()` 拿到两个 `&mut SlabMeta`，`mem::swap` 后其中一个 Slab 的页被释放，另一个的空闲链仍指向它 |

漏检 #4252 的原因很具体：模型把 `slab.meta_mut()` 改写成直接访问字段
（`REPORT.md` 第 8 节），并把 Slab 的基址放进了 `SlabMeta` 的不变量。原程序里
`SlabMeta` 并不知道自己属于哪一页，也没有阻止它被换走，这正是缺陷所在。也就是说，
抽取模型这一步把缺陷“建模”掉了，之后的验证都是在一个更安全的程序上做的。
这与漏检分析里“普通注释已写明完整要求，漏掉的是状态变化后仍须成立”那 6 项是
同一类：技能第 4 步要求追到“能改变条件的写入、移交和析构路径”，但没有要求检查
**模型是否保留了这些路径**。

**agent 指出的技能本身的问题：**

- 技能要求补齐依赖、不得退到局部模型，但没有说明内核 crate 无法整体构建时怎么办。
  agent 只好偏离，并在报告中写明。
- KVerus 要求不新增 `panic!`，而 vstd 的 `panic!` 带 `requires false`，两条一起
  执行，每个 panic 分支都成了证明义务，超出了 No-UB 的范围。agent 加了一个可信的
  `diverge()`。
- Safety 条款写得不全时（`HeapSlot::new` 没提 slot 的种类），技能没有说该按原文
  还是按下游的依赖来写。agent 按依赖收紧了条款，F1 正是由此发现的。
- 禁止 `assume` 和 `external_body` 与“目标之外的 OSTD 内部要建模”冲突，agent 把它们
  写成标明来源的可信契约。

**遇到的 Verus 限制**（都在这个版本上复现过）：`<*mut T>::is_null` 没有规约，
自己写 `assume_specification` 时还要加 `#![feature(sized_hierarchy)]` 和
`T: PointeeSized`；`assert_by_compute` 对 8..=4096 的线性递归超出递归深度，
改成二分递归才行；`SlabMeta::alloc` 等三个函数超出 rlimit，要把链表的 `wf` 设为
opaque；`const { assert! }`、`RangeInclusive::step_by`、`Range::contains`、
`is_multiple_of`、`.cast().write()` 都要改写；`Send`/`Sync` 和展开都无法表达。

**结论：** 这个技能能把 Safety 条款逐条落到规约上，也确实能从规约写不出来的地方
发现真问题（F1）。但在 OSTD 上它的验证几乎都落在抽取模型上，而模型是 agent 自己
写的，最危险的漏洞恰好可能藏在“怎么抽取”这一步。用它时至少要：把模型对原程序的
每处改写当作待审查的假设单列；对每条字段不变量检查公开 API 能否拿到 `&mut` 并整体
替换；拿独立审查的结果（如 #3920）对照。

### 与本文其余部分的关系

- 第二张表的后三行与[汇编的规约](asm-spec.md)的分析吻合：跨核可见性、链接器
  给出的内存区间、任务切换后的生命周期，都要先规定汇编和链接脚本在 Rust 里相当于
  什么，Verus 层面只能作为假设。
- 第一张表说明，覆盖率不能只看证明了多少函数。下文按构造统计的“原样能接受”，
  也只说明能写出规约，不说明规约写全了。

## OSTD 用了哪些 unsafe 构造

工具 [`unsafe-inv`](../routes/unsafe-verus/unsafe-inv) 用 `syn` 解析
`ostd/src`（asterinas `2912c5390`）的每个文件，四个架构都算在内，记录每个 unsafe
上下文里出现的构造。结果在
[`results/unsafe-inv-ostd.jsonl`](../results/unsafe-inv-ostd.jsonl)，每行一个
JSON 对象。

| 种类 | 个数 |
| --- | --- |
| unsafe 块 | 844 |
| unsafe 函数体 | 308 |
| `unsafe impl`（多为 `Send`、`Sync`） | 79 |
| `global_asm!` | 34 |
| 合计 | 1,265 |

含 unsafe 的函数有 717 个，其中 `arch` 347 个，`mm` 216 个。

在 1,152 个 unsafe 块和函数体中，各构造出现的次数（一处可含多种）：

| 构造 | 处数 |
| --- | --- |
| 调用树内的其他 unsafe 函数 | 766 |
| 指针方法（`get`、`cast`、`write`、`add`、`read`、`as_ptr` 等） | 307 |
| 没有识别出的构造 | 180 |
| 指针相关函数（`from_raw_parts`、`transmute`、`write_bytes`、volatile 等） | 101 |
| 一元解引用 `*e` | 92 |
| 转成裸指针的 `as` | 88 |
| 内联汇编 | 74 |
| `static mut` | 9 |

**局限：** 这是语法层面的近似，没有类型信息。`*e` 也可能是解引用普通引用；
`get` 可能是 `UnsafeCell::get`，也可能是别的方法；转成裸指针的 `as` 分不出源是整数
还是指针。“调用 unsafe 函数”按函数名匹配，只认得树内声明的函数，调用外部 crate 的
unsafe 函数会落进“没有识别出”。嵌套的 unsafe 上下文会同时计入外层。

## Verus 对每种构造的支持

40 个探针在 [`routes/unsafe-verus/probes`](../routes/unsafe-verus/probes)，每个只含
一种构造，尽量照 OSTD 的写法。Verus 是 vostd 使用的 asterinas/verus fork
`68d80057`。原始结果在同目录的 `results.jsonl`。

| 构造 | 原样 | 说明 |
| --- | --- | --- |
| unsafe 函数的前提，调用时满足 | 能 | `requires` 写在 unsafe 函数上即可 |
| `get_unchecked`、`unreachable_unchecked` | 能 | vstd 的规约要求下标合法、分支不可达 |
| `MaybeUninit::assume_init` | 能 | |
| `dyn Trait`（单个 trait） | 能 | |
| unsafe trait 及其实现 | 能 | |
| 指针转整数（`as usize`、`addr()`） | 能 | |
| 指针之间的 `as` 转换 | 能 | |
| 原子 CAS（`compare_exchange`） | 能 | 只是可信规约，没有并发语义 |
| union 字段 | 能，要证明当前变体 | 探针没写变体前提，验证失败 |
| `#[repr(C)]` 的 `size_of` | 要声明 | 加 `global layout H is size == 16, align == 8` 后才能证明大小，声明只在编译时检查 |
| `*p`、`&*p`、`p.read()`、`p.write()` | 要改写 | 改用 `ptr_ref`、`ptr_mut_read`、`ptr_mut_write`，带 `PointsTo` 权限 |
| 整数转指针（`a as *mut T`） | 要改写 | 改用 `expose_provenance` 和 `with_exposed_provenance`，带 `IsExposed` 权限 |
| `p.add()`、`p.wrapping_add()`、`p.cast()` | 没有规约 | 报“is not supported”；`wrapping_add` 的规约在 verus-lang/verus#3062，仍未合并 |
| `slice::as_ptr` | 没有规约 | |
| `ptr::copy_nonoverlapping`、`write_bytes`、`drop_in_place` | 没有规约 | |
| `read_volatile`、`write_volatile` | 没有规约 | MMIO 只能信任 |
| `slice::from_raw_parts` | 没有规约 | vostd 自己补了一条，见下文 |
| `mem::transmute` | 没有规约 | |
| `Box::from_raw`、`Box::into_raw` | 没有规约 | |
| `AtomicU64::from_ptr` | 没有规约 | |
| `UnsafeCell` | 不支持该类型 | 改用 vstd 的 `PCell` |
| `unsafe impl Send/Sync` | 不允许 | 报“unsafe impl for `Sync` is not allowed”，只能写在 `verus!` 外面 |
| 函数指针类型 | 不支持 | |
| `extern "C"` 函数 | 不能检查 | |
| `static mut` | 不支持 | |
| `asm!` | 不支持 | |

“没有规约”的构造可以自己写 `assume_specification` 或包一层 `external_body`，但
那就成了可信代码。另外，`global_asm!` 不会报错，而是被直接跳过
（`rust_verify/src/rust_to_vir.rs:370`，旁边的注释是待办）。

## 把 OSTD 的每处 unsafe 归类

[`classify.py`](../routes/unsafe-verus/unsafe-inv/classify.py) 按上表给每种构造定
一个级别，每处 unsafe 取其中最难的一个：

| 级别 | 含义 | 处数 | 占比 |
| --- | --- | --- | --- |
| 原样 | Verus 原样接受，前提是被调函数有规约 | 552 | 44% |
| 改写 | 改写成 vstd 的权限接口即可 | 133 | 11% |
| 可信 | 要新写可信规约或 `external_body` | 299 | 24% |
| 不支持 | 汇编、`static mut` | 117 | 9% |
| 未知 | 没有识别出的构造 | 164 | 13% |

最常见的阻碍：汇编 108 处，`unsafe impl` 80 处，`get` 49 处，`cast` 43 处，
`add` 37 处，`as_ptr` 33 处，`from_raw_parts` 15 处，`transmute` 12 处。

按模块看：

| 模块 | 原样 | 改写 | 可信 | 不支持 | 未知 |
| --- | --- | --- | --- | --- | --- |
| `arch` | 233 | 51 | 91 | 114 | 126 |
| `mm` | 193 | 52 | 117 | 0 | 18 |
| `sync` | 26 | 4 | 48 | 0 | 3 |
| `cpu` | 28 | 16 | 18 | 3 | 3 |
| `io` | 33 | 6 | 11 | 0 | 4 |
| 其余 | 39 | 4 | 14 | 0 | 10 |

`mm` 没有汇编，阻碍主要是指针运算和类型转换，补上规约就能推进。`arch` 有
114 处根本不支持，126 处是调用外部 crate（`x86_64`、`riscv` 等）的 unsafe 函数。

“原样”一级的大多数只是调用了别的 unsafe 函数。它们能否验证，取决于被调函数是否
有规约并得到验证，所以这一级不等于“容易”。

## vostd 实际验证了多少

工具 [`vostd-inv`](../routes/unsafe-verus/vostd-inv) 用 Verus 自带的 `verus_syn`
解析 vostd（`d31b644c7`）的 `ostd/src`，包括 `verus!` 宏的内容，记录每个函数是否在
`verus!` 里、有没有 `external_body`、含几个 unsafe 块。结果在
[`results/vostd-inv.jsonl`](../results/vostd-inv.jsonl)。

| | 全部可执行函数 | 含 unsafe 的 | 其中的 unsafe 块 |
| --- | --- | --- | --- |
| 在 `verus!` 里验证 | 554 | 113 | 111 |
| `external_body` | 66 | 16 | 16 |
| 在 `verus!` 之外 | 1,292 | 371 | 398 |
| 合计 | 1,912 | 500 | 525 |

| 模块 | 验证 | `external_body` | 在 `verus!` 之外 |
| --- | --- | --- | --- |
| `arch` | 1 | 3 | 249 |
| `mm` | 85 | 13 | 46 |
| `sync` | 21 | 0 | 4 |
| `cpu` | 1 | 0 | 37 |
| `io` | 2 | 0 | 20 |

- 主线 OSTD 含 unsafe 的函数是 717 个，vostd 已验证的 113 个约占 16%。两棵树的
  代码不完全相同，这个比例只是量级。
- “在 `verus!` 里验证”只看了函数自身的属性。写在 `impl` 块或模块上的
  `external_body`、`external` 没有统计，所以这一行可能偏多。
- 这与 vostd 自己按行统计的 37.7% 覆盖率不矛盾：已验证的大多是不含 unsafe 的
  函数。

### 可信规约偏弱的例子

vostd 在 `verified_libs/vstd_extra/src/external/slice.rs:41` 给
`core::slice::from_raw_parts` 写的规约是：

```rust
pub assume_specification<'a, T>[ core::slice::from_raw_parts::<'a, T> ](
    data: *const T,
    len: usize,
) -> (ret: &'a [T])
    ensures
        ret.len() == len,
    no_unwind
;
```

它没有前提。标准库要求 `data` 对 `len` 个元素有效、对齐、总大小不超过
`isize::MAX`，违反就是 UB，这里一条都没有检查。已验证的
`VmIo::read_slice`（`ostd/src/mm/io.rs:1352`）就调用了 `from_raw_parts_mut`。这处
调用的指针来自一个切片，实际是安全的，但 Verus 并没有证明这一点。同一文件第 51 行
的 `from_raw_parts_mut` 也一样。

## Verus 的模型不检查什么

- **别名规则。** vstd 的 `raw_ptr.rs` 第 45 行说完整的 provenance 模型要用 Stacked
  Borrows 或 Tree Borrows，而这些模型都没有定稿，所以 vstd 只把 provenance 当作一个
  抽象类型。违反别名规则的 unsafe 代码可以通过验证。
- **弱内存。** vstd 的原子类型在实现里一律用 `Ordering::SeqCst`
  （`vstd/atomic.rs:176` 等）。OSTD 用到的 `Acquire`、`Release`、`Relaxed` 只能放进
  可信代码，或者按 SC 理解。
- **未初始化内存。** 权限只按整个值区分已初始化和未初始化，不跟踪字节级的初始化
  状态。
- **汇编和硬件。** `asm!` 被拒绝，`global_asm!` 被跳过，MMIO 只能信任。

## 文献

以下出自对 Verus 源码和公开资料的调研，引用都已核对：

- Verus 的项目目标明确不验证 unsafe Rust（`source/docs/project-goals.md:13`）。
- 指针的 `wrapping_add` 和 `wrapping_sub` 的规约在
  [verus-lang/verus#3062](https://github.com/verus-lang/verus/pull/3062)，
  2026-10-04 提交，至今未合并。
- Atmosphere 的做法是全部改用 `PPtr` 加线性 `PointsTo`，在 Verus 内重写内存管理，
  而不是验证原样的 unsafe 代码
  （[Atmosphere, SOSP 2025](https://mars-research.github.io/doc/2025-sosp-atmo.pdf)）。

## 版本

| 对象 | 版本 |
| --- | --- |
| Asterinas（盘点对象） | `2912c5390` |
| vostd（对照对象） | `d31b644c7` |
| Verus（探针）、`verus_syn` | asterinas/verus fork `68d80057`（0.2026.11.08） |
| `syn`（`unsafe-inv`） | 2.0.111 |
| unsafe-verus 技能 | Marsman1996/unsafe-verus `f398ff6`，KVerus `6f3257f` |
| Verus（试用） | 0.2026.12.20.7c69201 发布版，Rust 1.100.1 |

## 复现

```bash
cd routes/unsafe-verus/unsafe-inv && cargo build --release
./target/release/unsafe-inv /path/to/asterinas/ostd/src > unsafe-inv.jsonl
python3 summary.py unsafe-inv.jsonl && python3 classify.py unsafe-inv.jsonl

cd ../vostd-inv   # 先把 Cargo.toml 中 verus_syn 的路径指向 vostd 的 Verus 源码
cargo build --release && ./target/release/vostd-inv /path/to/vostd/ostd/src > vostd-inv.jsonl
python3 summary.py vostd-inv.jsonl

cd ../probes && for f in *.rs; do verus --crate-type=lib $f; done
```

试用的模型和变异体（Verus 0.2026.12.20.7c69201）：

```bash
cd routes/unsafe-verus/trial
verus heap_model.rs --crate-type lib --triggers-mode silent   # 45 verified, 1 error（F1）
for f in mutants/*.rs; do verus $f --crate-type lib --triggers-mode silent; done
```

试用的原始记录在 [`results/unsafe-verus-trial.jsonl`](../results/unsafe-verus-trial.jsonl)。
