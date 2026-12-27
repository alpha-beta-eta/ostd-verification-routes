# 能否为 OSTD 的全部汇编写出规约

本文原先只统计了 108 处，漏掉了 `macro_rules!` 宏体里的 15 处；2026-12-27 补齐后按 123 处重算。

问题：OSTD 的每一段汇编，能不能原则上都写出规约？如果要证明这些规约，是否需要
Iris？本文盘点 Asterinas `2912c5390` 中 OSTD 的全部汇编，按“规约要用到什么
概念”分类，再对照 Rust 参考手册和已有文献作答。[附录 A](inline-asm.md) 是此前
对旧提交 `2a18de486` 的逐处审查，本文沿用其中的结论。

## 结论

1. **可以，但前提是先回答三个问题。** 一段汇编的规约分三层：Rust 一侧它“相当于
   什么”，编译器要求它遵守的接口约定，以及机器码确实做到了这两点。其中第二层
   有成文规则，第三层有现成的机器模型和逻辑；缺的是第一层。约七成指令所在的
   汇编（启动、任务切换、进出用户态、页表切换等）改变了 Rust 抽象机默认不变的
   前提，Rust 官方语义目前没有给出它们的含义，只能由我们自己规定，并列为假设。
2. **Iris 需要用在机器码一侧，而且团队已经在用。** 这些汇编的机器码规约必须谈论
   代码指针（返回地址、陷入向量、保存的上下文）和不受信任的代码（用户程序、
   虚拟机），这正是 Iris 这类高阶并发分离逻辑擅长的。MachCSL 就建立在 iris-lean
   上，已经在 xv6 上处理过陷入、中断、任务切换、用户态和页表。Rust 一侧的规约
   多数只需一阶的 ghost 资源，Verus 或 Anneal 就能表达；目前只有任务切换一例
   用 Verus 检查过，见[任务切换的规约](switch-spec.md)。逐处写下全部 123 处的
   规约后，机器码一侧真正需要高阶逻辑的只有 15 处，见
   [OSTD 全部汇编的规约](asm-spec-catalog.md)。
3. **真正没有先例的是两层之间的连接。** 把 Rust 层的证明和机器码层的证明合成一个
   定理，需要一个同时容纳两者的语义框架。DimSum 和 Hotpot 在 Iris 中做了这件事，
   但对象是玩具语言，不是 Rust 和真实指令集。
4. **能做到哪一步，取决于架构。** RISC-V 和 Arm 有完整的 Sail 模型；x86 的
   sail-x86 是 2026 年 11 月的新工作，自称覆盖分页和 VMX，但没有并发模型；没有
   找到 LoongArch 的形式化模型。TDX 调用、设备和固件的行为只能写成假设。
5. **写规约本身就能发现问题。** 以 RISC-V 的 `atomic_cmpxchg_fallible` 为例
   （第 4 节），只要写出机器码一侧“返回值等于零扩展后的旧值”这一条，就会发现
   附录 A 报告的符号扩展错误；这个错误在 `2912c5390` 中仍然存在。

建议：Rust 一侧继续用 Verus 或 Anneal，把汇编的“相当于什么”写成一阶规约；
机器码一侧在 RISC-V 上用 MachCSL（iris-lean）证明最难的几类；两层的连接先作为
明确列出的假设，再作为研究问题单独推进。第 7 节给出可以马上开始的实验。

## 1. 一段汇编的规约由什么组成

Rust 参考手册对 `asm!` 的规则（以下引自
[Inline assembly](https://doc.rust-lang.org/reference/inline-assembly.html)，
页面未标版本，测试链接指向 Rust 1.101.0）给了第二层，也给了第一层的起点：

- `asm.rules.mem-same-as-ffi`：“The set of memory locations that assembly code
  is allowed to read and write are the same as those allowed for an FFI
  function.” 也就是说，汇编块在抽象机里相当于一次 FFI 调用。
- `asm.rules.black-box`：“The compiler cannot assume that the instructions in
  the assembly code are the ones that will actually end up executed.” 编译器
  只看接口声明。
- 寄存器、栈指针、标志位、`noreturn`、不得展开等规则
  （`asm.rules.reg-not-output`、`asm.rules.stack-below-sp`、
  `asm.rules.unwind`、`asm.rules.noreturn` 等）规定了退出时必须恢复什么。

据此，一段汇编的规约分三层：

| 层 | 内容 | 现状 |
| --- | --- | --- |
| A. Rust 一侧的含义 | 这段汇编相当于哪段 Rust 代码或哪个 FFI 函数：读写哪些内存，对哪些 ghost 状态有什么影响 | “相当于 FFI 调用”只覆盖普通函数。换地址空间、换栈、进入用户态等，FFI 本身也没有定义。Ralf Jung 的 story 提案（见附录 A）是最接近的方案，不是官方规则 |
| B. 编译器接口约定 | 操作数和选项声明属实：未声明的寄存器、栈指针、标志位按规则恢复，`nomem` 等选项属实 | 规则成文。Anneal 的 `theory/Anneal/AsmBridge/` 已经把寄存器、标志位、栈和内存窗口的约定形式化（`abf023462` 起），但 `trusted/rustc-capture` 目前不捕获 `InlineAsm`，这套理论还没有接到捕获流程上 |
| C. 机器码正确 | 实际指令在机器模型下实现了 A 和 B | 需要指令集模型和一个程序逻辑；见第 3、5 节 |

此外还要一条连接定理：Rust 层用 A 作为假设证出的性质，加上机器码层对 C 的证明，
合起来对编译后的内核成立。这要求编译器尊重 B，并且需要一个能同时谈论两层的
语义框架。

## 2. OSTD 汇编的分类

### 方法

[`routes/asm-spec/asm-inv`](../routes/asm-spec/asm-inv) 用 syn 解析 `ostd/`
下的全部 Rust 文件，记录每个 `asm!`、`global_asm!`（展开 `include_str!` 读入
`.S` 文件）的指令、操作数和选项，以及对外部汇编封装的引用（`x86_64`、`x86`、
`riscv`、`loongArch64`、`tdx_guest`、`core::arch`）。
[`classify.py`](../routes/asm-spec/classify.py) 按一张规则表给每处归类，
没有匹配规则的会报错退出。asm-inv 不看 `macro_rules!` 的宏体，那里的 15 处取自
[`results/asm-sites.jsonl`](../results/asm-sites.jsonl)。结果在
[`results/asm-inv-ostd.jsonl`](../results/asm-inv-ostd.jsonl)、
[`results/asm-classes.jsonl`](../results/asm-classes.jsonl) 和
[`results/asm-spec-summary.jsonl`](../results/asm-spec-summary.jsonl)（`kind` 为 `concept`
的行）；[`results/asm-summary.jsonl`](../results/asm-summary.jsonl) 是最初 108 处的统计。

OSTD 自己有 123 处汇编：85 个 `asm!`、38 个 `global_asm!`，合计约 1,870 条
指令（按模板行粗算，汇编宏只算一次）。附录 A 在 `2a18de486` 上也数到 85 个
`asm!`；两次计数的提交不同，这里没有逐处对账。

### 五类

分类的依据是规约必须谈论什么，而不是指令本身：

| 类 | 规约要谈论的 | 处数 | 指令数 | 例子 |
| --- | --- | ---: | ---: | --- |
| 数据 | 不是代码，只需符合启动协议的格式 | 5 | 51 | bzImage 头、multiboot 头、PVH note、内嵌的内核镜像 |
| 值 | 返回一个值，不留下影响 | 10 | 10 | 读计数器、读 `mpidr_el1`、读陷入原因、`hlt` |
| 设备 | Rust 内存以外的一阶状态：系统寄存器、设备、MMIO、VMCS、FPU、固件 | 39 | 485 | FPU 保存与恢复、GIC、计时器、`read_once`/`write_once`、VMX 指令、H 扩展 CSR、PSCI 调用 |
| 内存模型 | TLB、数据缓存、屏障 | 13 | 23 | `tlbi`、`invtlb`、`dc ivac`、`cbo.clean` |
| 高阶 | 改变抽象机默认不变的前提：地址空间、执行流、当前 CPU、外来代码 | 56 | 1,299 | 见下表 |

高阶一类再细分：

| 概念 | 处数 | 指令数 | 为什么规约必须谈论代码或别处的资源 |
| --- | ---: | ---: | --- |
| 启动 | 10 | 566 | 从固件交接的状态出发，建立页表、栈和 Rust 运行所需的一切；之前没有 Rust |
| 进出用户态和虚拟机 | 7 | 525 | 中间运行任意的非 Rust 代码；保证依赖页表或 VMCS 的配置 |
| 可失败的用户内存访问 | 12 | 87 | 与用户线程并发访问；缺页时经异常表跳到恢复代码 |
| 任务切换 | 4 | 95 | 保存的上下文里有返回地址，恢复时跳到另一个任务的代码 |
| CPU 本地变量及其基址 | 14 | 14 | 结果取决于当前 CPU；任务迁移后失效 |
| 开关中断 | 5 | 6 | 打开后，中断处理程序可以在任意位置插入 |
| 设置陷入向量 | 3 | 3 | 写入的是一个代码地址，那里的代码必须满足陷入处理的规约 |
| 页表切换 | 1 | 3 | 改变所有虚拟地址的含义 |

外部库的封装按不同的操作计（不是调用次数，导入的类型和常量不算）：值 34 种、
设备 16 种、内存模型 4 种、高阶 38 种。高阶的 38 种是写 `satp`/`CR3`/
`pgdl`（页表切换）、开关中断、`lidt`/`lgdt`/`LSTAR`/`eentry`（陷入向量）、
`wrgsbase`/`swapgs`（CPU 本地）和 `tdx_guest` 的 TDX 调用。

按指令数算，约 70% 在高阶一类；按处数算是 46%。

## 3. 每一类需要什么样的逻辑

| 类 | Rust 一侧（层 A） | 机器码一侧（层 C） | 已有先例 |
| --- | --- | --- | --- |
| 数据 | 不需要 | 格式检查 | — |
| 值 | 返回任意值，或某个 ghost 状态的函数；Verus 的 `external_body`、Anneal 的假设都能写 | 一阶 | — |
| 设备 | 用 ghost 令牌代表设备状态，类似 vstd 的 `PointsTo`；一阶，Verus 能表达 | 需要设备模型 | MachCSL 自建了 UART、PLIC、virtio 模型 |
| 内存模型 | 用 ghost 状态代表 TLB 内容，刷新使它与页表一致；多核刷新要弱内存模型 | 需要带 TLB 和缓存的机器模型 | Sail RISC-V 含 TLB；MachCSL 在 TSO 下处理了 TLB 和 DMA |
| 高阶 | 多数可以写成一阶的“相当于”：任务切换相当于让出 CPU 的函数调用，进入用户态相当于调用一个只能碰用户内存的未知函数，开关中断类比信号处理函数 | 规约要谈论代码指针和未知代码，需要高阶并发分离逻辑 | 见下文 |

Rust 一侧之所以多数是一阶的，是因为“相当于”故意隐去了机器细节：任务切换在
Rust 看来只是一次返回较晚的函数调用，调用者手里的资源由框架规则保持不变。这个
保持是否真的成立，是机器码层要证的。这个判断是分析得出的，没有在 Verus 里写
原型验证。Verus 没有 Iris 的阶梯索引；如果调度器的协议需要在不变量里存放谈论
其他不变量的谓词，Verus 能否表达还要实验确认。

机器码一侧必须是高阶的。几个代表：

- **任务切换。** 被保存的上下文包含返回地址 `ra`，规约要说“跳到 `ra` 时，那里的
  代码满足该任务挂起时的后条件”。这是关于代码指针的断言，Iris 用最弱前条件和
  保存的谓词（saved proposition）表达，并用阶梯索引（later 模态）解决循环引用。
- **进出用户态和虚拟机。** 用户程序是未知代码，要证的是“不论它执行什么指令，
  都碰不到内核内存”。Cerise 和 VMSL 在 Iris 中用逻辑关系证明这种鲁棒安全性。
- **页表切换。** 同一个断言在不同地址空间下真假不同。Kuru 和 Gordon 在 Iris 中
  加了一个以页表根为参数的模态，并处理了切换地址空间的指令序列。

相关工作：

| 工作 | 逻辑 | 对象 | 与 OSTD 汇编的关系 |
| --- | --- | --- | --- |
| MachCSL（arXiv 2609.04043） | iris-lean，Sail RISC-V | xv6 全内核，含陷入、中断、`swtch`、用户态、页表、TLB、DMA | RISC-V 上高阶一类的直接先例；`asterinas/vostd-machcsl` 已移植，尚无 OSTD 证明（见 [MachCSL 笔记](machcsl.md)） |
| Islaris（PLDI'22） | Rocq Iris，Isla + Sail | Armv8-A 与 RISC-V 机器码；案例含 pKVM 中安装和调用异常向量的代码 | Arm 一侧的先例 |
| Kuru、Gordon（OOPSLA'25） | Rocq Iris | x86-64 监管态的一个片段，虚拟内存管理代码 | 页表切换的规约写法 |
| Cerise（JACM 2023） | Rocq Iris | 能力机器上已知代码与未知代码共存 | 进出用户态的鲁棒安全性 |
| VMSL（PLDI'23） | Rocq Iris | Hafnium 上通过 FF-A 通信的虚拟机 | 虚拟机入口的鲁棒安全性 |
| DimSum（POPL'23）、Hotpot（arXiv 2609.32877） | Rocq Iris | 类 C 语言 Rec 与汇编 Asm 的多语言链接，含验证过的编译器 | 两层连接的框架，但不是 Rust |
| RefinedRust（PLDI'24） | Rocq Iris | safe 与 unsafe Rust | Rust 一侧的 Iris 方案（见[文献调研](literature.md)） |

## 4. 例子：RISC-V 的 `atomic_cmpxchg_fallible`

位置：`ostd/src/arch/riscv/mm/atomic_cmpxchg_fallible.S`，Rust 声明在同目录
`util.rs:28`：

```rust
pub(crate) fn __atomic_cmpxchg_fallible(ptr: *mut u32, old_val: u32, new_val: u32) -> u64;
```

汇编的核心是：

```asm
cmpxchg_load:
    lr.w t0, (a0)
    bne t0, a1, cmpxchg_done
cmpxchg_store:
    sc.w t1, a2, (a0)
    bnez t1, cmpxchg_load
cmpxchg_done:
    mv a0, t0
```

`lr.w` 读入 32 位并做符号扩展，`mv a0, t0` 原样返回。

三层规约（用自然语言写，没有机器检查）：

- **A（Rust 一侧）。** 相当于对用户地址 `ptr` 做一次允许与用户线程竞争的原子
  比较交换。成功时返回旧值零扩展到 64 位；缺页时返回 `!0`，且内存不变。因为与
  用户线程竞争，它不能写成普通的 `AtomicU32::compare_exchange`：后者要求 `ptr`
  指向 Rust 管理的有效内存。这里必须新规定一个“对外部内存的原子操作”，这正是
  第 1 节说的 Rust 官方语义缺口。
- **B（编译器约定）。** 它是 `extern "C"` 函数，不是 `asm!`；约定就是调用约定：
  只改调用者保存的寄存器，栈指针不变，`sstatus.SUM` 退出时复原。
- **C（机器码）。** 在 Sail RISC-V 下，从入口执行到 `ret`，或者 `a0 = zext(旧值)`
  且内存按比较交换更新，或者经 `.ex_table` 到达 `cmpxchg_fault`、`a0 = !0` 且
  内存不变。

内存当前值是 `0xffffffff` 时，`lr.w` 给出 `0xffff_ffff_ffff_ffff`，恰好等于
`!0`。比较成功时内存已经被改写，函数却报告缺页；比较失败时内存没有改，同样报告
缺页。C 的第一个分支不成立，证明无法完成。这正是附录 A 在模拟器
中复现的错误，它在 `2912c5390` 中仍未修复。这个错误只在 32 位与 64 位的区别上
出现，Rust 层和 MIR 层都看不到。

## 5. 原则上的障碍

“为全部汇编写出规约”在下面几处要打折扣：

1. **Rust 一侧的含义没有官方答案。** “相当于 FFI 调用”不覆盖换栈、换地址空间、
   与外部代码竞争、CPU 迁移。这些只能由我们自己规定，并作为假设写进最终定理。
   附录 A 还指出，同一物理页映射到多个虚拟地址与 LLVM 的假设冲突，需要专门论证。
2. **编译器不在证明之内。** 没有经过验证的 Rust 编译器；B 层是否被 LLVM 尊重是
   假设。de Vilhena 等人（OOPSLA 2024）对 C++ 内存模型加 x86 内联汇编证明了一批
   优化的正确性，但没有覆盖 Rust 和 LLVM 的全部优化。
3. **指令集模型因架构而异。**
   - RISC-V：Sail 模型是 RISC-V International 采用的规范，含特权级；MachCSL
     已在用。
   - Arm：Sail 模型由 Arm 内部模型自动导出（Islaris 论文）。
   - x86-64：sail-x86（arXiv 2611.40606）自称覆盖 SDM 中 96% 的指令以及分页、
     异常、SMM、VMX，但只描述单个处理器，内存顺序留给尚未编写的并发模型。
     这些覆盖率是论文自己的表格，没有独立核实。
   - LoongArch：没有找到形式化模型。
4. **固件、TDX 模块和设备只能写成假设。** `tdx_guest` 的 TDX 调用进入的是 TDX
   模块，规约来自 Intel 的接口文档；GIC、APIC、virtio 等需要自建设备模型；启动
   时固件交接的状态要单独列出。
5. **已知有错的汇编要先修。** 附录 A 在旧提交上发现 8 处有问题（4 个 `asm!`、
   4 个 `global_asm!`）。正确的规约对它们不成立，只能修代码，或者给出更弱、
   如实的规约。

## 6. 要不要用 Iris

**需要，用在机器码一侧的高阶一类。** 第 3 节的三类规约（代码指针、未知代码、
随地址空间变化的断言）在 Iris 之外没有成熟的机械化方案。Verus 和 Anneal 只能把
它们写成可信假设。

有两种用法：

| | iris-lean（MachCSL） | Rocq Iris 生态 |
| --- | --- | --- |
| 已有基础 | 团队已在用；Sail RISC-V 的 Lean 模型；xv6 的完整证明 | Islaris（Arm、RISC-V）、RefinedRust、DimSum/Hotpot、Cerise、VMSL、Kuru–Gordon |
| 架构 | 只有 RISC-V | Arm 与 RISC-V；x86 只有片段 |
| 与 Rust 一侧的连接 | Anneal 也在 Lean 里，两层可以在同一个证明助手中对接，但连接定理要自己建 | RefinedRust 与 DimSum 都在 Rocq 里，连接框架更现成，但与 Verus、Anneal 不在同一个工具里 |
| 成本参考 | xv6：每条指令约 83 行证明，4.7 亿输出 token（见 [MachCSL 笔记](machcsl.md)） | 文献未给出 agent 成本 |

按源码指令数，高阶一类约 1,300 条（四个架构合计），其中 RISC-V 325 条。最小内核
的 RV64 release 版有 67,918 条指令（见[路线对比](routes.md)），相差约两个数量级。
只在这部分用 Iris，工作量会远小于全内核的机器码证明。但这只是按指令数的粗估：
这部分恰好最难，单位成本更高；而且证明它们要用到周围 Rust 代码建立的不变量，
这些不变量也要在机器码层表述出来。

## 7. 可以马上开始的实验

1. **写出全部高阶汇编的层 A 规约。** 56 处，按概念归成约 8 种“相当于”，在
   Verus 中写成一阶的可信规约，并让 vostd 已有的调用者通过验证。这能检验第 3 节
   “Rust 一侧多数是一阶”的判断，成本低，由 agent 完成。
2. **在 MachCSL 中证明一个高阶汇编。** 选 RISC-V 的 `switch.S`（31 条指令）或
   可失败的用户内存访问（每个约 10 条）。xv6 的 `swtch` 已有证明，可以直接对照，
   测量每条指令的证明量和 token。修复上面的符号扩展错误后，
   `atomic_cmpxchg_fallible` 是很好的第一个目标。
3. **把 AsmBridge 接到 Anneal 的捕获流程。** 让 Anneal 对每个 `asm!` 自动检查层
   B 的约定，覆盖值、设备和内存模型三类的 62 处。这项在 Anneal 仓库里做。
4. **核实 sail-x86 的可用性。** 看它能否接到 iris-lean，以及 VMX、分页的建模
   程度；这决定 x86 能否走同一条路线。

## 局限

- 分类是按规则表做的语法归类，例如任何 `fpu.S` 都归为“设备”；同一概念内的
  难度差别没有区分。
- 指令数按模板行粗算：汇编宏只算一次，`.rept` 不展开，`/* */` 注释内的行可能
  被计入。
- 外部封装按导入路径识别，没有名字解析；数的是不同的操作，不是调用次数。
- 第 3 节对 Rust 一侧“多数是一阶”的判断只有[任务切换](switch-spec.md)一例
  支持，第 6 节的成本估计没有实验支持。
- Hotpot、sail-x86 只读了摘要和检索摘录。

## 版本与复现

| 对象 | 版本 |
| --- | --- |
| Asterinas（盘点对象） | `2912c5390` |
| vostd-machcsl | `65abf94`；iris-lean `2875e0df`，lean-sail `e4745c82` |
| Anneal（AsmBridge） | `67c96c46a` |
| syn | 2.0.111 |

```sh
cd routes/asm-spec/asm-inv && cargo build --release
./target/release/asm-inv <asterinas>/ostd > results/asm-inv-ostd.jsonl
python routes/asm-spec/classify.py results/asm-inv-ostd.jsonl results/asm-sites.jsonl > results/asm-classes.jsonl
python routes/asm-spec/summary.py results/asm-inv-ostd.jsonl results/asm-classes.jsonl results/asm-sites.jsonl
```

## 参考

- Rust Reference, [Inline assembly](https://doc.rust-lang.org/reference/inline-assembly.html)
- Sammler 等，[Islaris](https://pub.ista.ac.at/~msammler/paper/islaris.pdf)，PLDI 2022
- Sammler 等，[DimSum](https://plv.mpi-sws.org/dimsum/)，POPL 2023
- [Multi-language Program Logics（Hotpot）](https://arxiv.org/abs/2609.32877)，arXiv 2609.32877
- Liu 等，[VMSL](https://cs.au.dk/~timany/publications/pub_pages/2023-pldi-hypervisor-vmsl/)，PLDI 2023
- Georges 等，[Cerise](https://cs.au.dk/~timany/publications/pub_pages/2023-cerise-jacm)，JACM 2023
- Kuru、Gordon，[Modal Abstractions for Virtualizing Memory Addresses](https://arxiv.org/abs/2307.14471)，OOPSLA 2025
- [sail-x86](https://arxiv.org/abs/2611.40606)，arXiv 2611.40606
- [MachCSL](https://arxiv.org/abs/2609.04043)，arXiv 2609.04043
