# OSTD 形式化验证路线文献调研（2026-12-26）

背景：OSTD 是星绽（Asterinas）内核的 unsafe-Rust 核心库（约 50k 行 Rust，约
1.4k 行 unsafe，另有汇编）。已有路线为 vostd（Verus，源码层）。两条方针：
(1) 对 LLM agent 的 token 消耗友好，即证明可由 agent 廉价产出、由机器自动检查；
(2) 尽快拿出可见的"大成果"。最小目标性质：No-UB 与 panic-free。

约定：每条论断都附 URL。来源没有给出的数字，标为"来源未给出"。"待核实"表示
我没有在一手资料中确认。

## 1. 各工具概况

### 1.1 Verus（vostd 现行路线）
- 层次：Rust 源码层，ghost 代码由过程宏擦除，用 SMT（Z3）自动化；TCB 包括
  Verus 前端、Z3、rustc、core 库及其规约、Verus 缺失的公理
  （Atmosphere 第 5 节，https://mars-research.github.io/doc/2025-sosp-atmo.pdf ）。
- 能证明的性质：功能正确性（refinement），Atmosphere 和 VeriSMo 都以此为目标
  （同上；https://www.usenix.org/conference/osdi24/presentation/zhou ）。
  算术溢出和越界检查是 Verus 的证明义务。vostd 文档称验证过程发现了 OSTD 中的
  UB、死锁、算术溢出和可达 panic
  （https://github.com/asterinas/vostd ）。
- unsafe 支持：
  - 裸指针：vstd::raw_ptr 把指针建模为地址、provenance、metadata 三元组，
    用 tracked 的 `PointsTo` 作为访问许可
    （https://verus-lang.github.io/verus/verusdoc/vstd/raw_ptr/index.html ）。
  - int-to-ptr：有 `expose_provenance` / `with_exposed_provenance` 和 `IsExposed`
    ghost 对象（同上；
    https://docs.rs/crate/vstd/latest/source/simple_pptr.rs ）。
  - 原子操作：`atomic_with_ghost!` 支持各宽度整数原子、AtomicBool，
    模块列表里也有 AtomicPtr，语义为 SC
    （https://verus-lang.github.io/verus/verusdoc/vstd/atomic_ghost/index.html ）。
  - inline asm：我没有找到一手资料说明 Verus 如何处理 `asm!`（待核实，
    通常需要用 `external_body` 之类做信任假设）。
- 案例：
  - Verus SOSP'24：案例共 6.1K 行实现、31K 行证明，覆盖页表、NUMA 复制库、
    存储系统、分配器；论文称比此前最好的工作快 3-61 倍
    （https://www.andrew.cmu.edu/user/chanheec/verus-sys.pdf ；
    https://www.microsoft.com/en-us/research/publication/verus-a-practical-foundation-for-systems-verification/ ）。
  - Atmosphere SOSP'25：微内核，6K 行可执行代码，证明/代码比 3.32:1，笔记本上
    不到 20 秒完成验证，总投入少于 2.5 人年，其中验证约 1.5 人年。它刻意用
    `PPtr` 加线性 `PointsTo`，以"像 unsafe C 一样"的方式使用裸指针，并手动管理
    内存（https://mars-research.github.io/doc/2025-sosp-atmo.pdf ）。
  - VeriSMo OSDI'24（最佳论文）：AMD SEV-SNP 安全模块，证明功能正确性和
    信息流安全（https://www.usenix.org/conference/osdi24/presentation/zhou ）。
    源码行数来源未给出，仓库 README 只给出 `"verified": 2138`
    （https://github.com/microsoft/verismo ）。
  - NrOS 页表（verified-nrkernel）：单线程页表管理，README 给出 288 verified
    （https://github.com/Chris-Hawblitzel/verified-nrkernel ）。
  - vostd / Asterinas（2025-02 博客）：页管理子系统共 14 个目标，已完成 11 个；
    约 2K 行可执行代码配约 6K 行规约、2K 行证明；发现了一个会过早释放页表节点
    的竞态
    （https://asterinas.github.io/2025/02/13/towards-practical-formal-verification-for-a-general-purpose-os-in-rust.html ）。
- 成熟度：系统验证领域最成熟的 Rust 工具，有多篇顶会系统论文。

### 1.2 Anneal（google/anneal）
> 原子操作和整数转指针在实验性的 `--concurrent` 模式中有支持，但两者不能同时
> 使用，实测见[Anneal 报告](anneal.md#anneal-目前不支持的捕获实验)。

- 层次：rustc 的 MIR（捕获 rustc 的 MIR 并降为 Lean 数据），MIR 语义在 Lean 4
  中机械化，证明由 Lean 内核检查；proof search 和 tactic 都不可信
  （https://raw.githubusercontent.com/google/anneal/main/README.md ）。
- 能证明的性质：README 的说法是"verified code is UB-free and obeys its stated
  specifications"（同上）。panic-free 不是默认结论：在 `--panic abort` 下需要
  显式写 `EffectMaskV2.noAbort` 合约（本地仓库 `docs/alpha.md` 约第 567 行、
  `docs/trust-model.md` 约第 670-705 行）。
- unsafe 支持：裸指针只在实验性 Profile v2 中出现，没有别名模型，也还没有与
  lean-miri 参考语义完成全称桥接；inline asm 和 FFI 必须公理化
  （README 同上）。原子操作和 int-to-ptr，README 未提及。
- 成熟度：README 自称 alpha，是"useful oracle for program bugginess"，
  但还不是"trustworthy oracle for program correctness"（同上）。第三方报道称
  2026 年 11 月下旬以 stage-0 alpha 公开
  （https://computingforgeeks.com/google-anneal-rust-formal-verification/ ）。
  公开的 OS 案例：未找到。
- 对方针 (1) 的意义：Lean 内核是唯一检查者，agent 产出的证明可以放心接受。
  但规约写在独立的 Lean 模块里，对 MIR 的推理粒度很细，证明体量会很大
  （待实验确认）。

### 1.3 Aeneas（Charon 加纯函数式翻译到 Lean）
- 层次：Charon 把 MIR 转成 LLBC，Aeneas 再翻译成纯函数式 Lean/F*/Coq/HOL4
  （https://github.com/AeneasVerif/aeneas ）。
- unsafe：官方声明"We target safe Rust ... no support for unsafe Rust"（同上）。
- 案例：SymCrypt 的 Rust 部分（SHA-3、ML-KEM 等），对 16.7 KLOC Rust 证明了
  安全性、panic-freedom 和功能正确性，Lean 代码共 237 KLOC；工具链专为 AI agent
  设计，agent 可以自主写证明，但形式化标准"仍需专家设计和审查"
  （https://arxiv.org/abs/2609.15648 ）。人力和成本来源未给出。
- zkEVM 经验报告：Charon/Aeneas 或 hax 产出 Lean，AI prover（Aristotle、Aleph）
  补全证明；报告里提到 Lean 工具链漂移和抽取限制带来的摩擦
  （https://arxiv.org/abs/2605.30106 ）。

### 1.4 MachCSL（xv6iris，MIT，Kaashoek & Zeldovich）
> 本节的数字多出自论文 v1。v4（2026-12-16）的数字见 [MachCSL 调研](machcsl.md)，
> 例如 102 天、1,597,440 行 Rocq、输出 4.70 亿 token、订阅费不到 3,000 美元。

- 层次：RISC-V 机器码层，基于 Sail RISC-V 模型和 Iris 风格的并发分离逻辑，
  覆盖地址翻译、中断、DMA；TSO 内存模型；编译器、汇编器、链接器都不在 TCB
  （https://arxiv.org/abs/2609.04043 ；https://arxiv.org/html/2609.04043v1 ）。
- 性质：在任意 HART、设备、中断、掉电交错下，内核不变式成立；推论包括内核完整性、
  进程隔离、崩溃安全；另有控制台级定理："echo hello world"只能输出 hello world。
  不覆盖活性和非干扰（同上）。
- 规模：xv6 内核 6,593 行 C 加汇编（v4 摘要写 6,657 行），编译为 8,607 条指令；
  Rocq 共 1,325,913 行，其中手写或 agent 写的证明（Proof*/Wp*）527,438 行，
  规约 62,590 行，逻辑与定义 405,450 行（v1 图 15）。
- 投入：v1 写 77 天，v4 摘要写 102 天（均包含框架开发）。发现的 xv6 bug 从 v1 的
  9 个增加到 v4 的 11 个，另有 1 个 Sail bug（v4 还报告 1 个 Sail Lean 抽取 bug）
  （https://arxiv.org/abs/2609.04043 ）。
- AI 用量（v1 第 10.1 节）：407 个会话，派生 2,254 个子 agent，最多 8 个并发；
  人类提示 5,178 条（中位数 13 词）；输出 1.905 亿 token，输入 1331 亿 token
  （其中 1313 亿命中 prompt cache）；Claude 费用约 1,600 美元（多个 Max 20x 订阅），
  另有云 VM 费用；约 11% 的会话缺失转录（https://arxiv.org/html/2609.04043v1 ）。
- 分工：人定规约和不变式，agent 在规约清晰后写证明；xv6 源码改动后，agent
  "within several hours"修好全部证明；也出现过数天不收敛、被人叫停的情况（同上）。

### 1.5 RefinedRust、Gillian-Rust、VeriFast、Creusot、Prusti、Thrust、hax
- RefinedRust（PLDI'24）：基于 Iris/Coq 的细化类型系统，支持 safe 和 unsafe Rust
  的半自动功能正确性证明，证明是 foundational 的，案例是 Vec 的变体
  （https://plv.mpi-sws.org/refinedrust ；
  https://iris-project.org/pdfs/2024-pldi-refinedrust.pdf ）。
- Gillian-Rust：自动化分离逻辑（嵌入 RustBelt 的 lifetime logic），与 Creusot
  混合使用，Creusot 负责 safe 部分（https://arxiv.org/abs/2403.15122 ）。
- VeriFast for Rust：分离逻辑符号执行，已用于标准库的 LinkedList（直接验证
  19 个函数）和 RawVec（部分验证）；尚不检查 Tree Borrows 对可变引用的别名规则
  （https://arxiv.org/pdf/2606.17374 ；https://rustfoundation.org/?p=120341 ）。
  2026 年的工作能把结果导出成 Rocq 证明脚本
  （https://arxiv.org/abs/2601.13727 ）。
- Creusot：翻译到 Why3；有二手资料称 unsafe "by design" 不在其范围内
  （https://tamnd.github.io/brain/research/memory-management/verification/03_creusot/ ，
  二手来源）。
- Prusti：本次没有检索到它 unsafe 支持现状的一手资料（来源未给出）。
- Thrust（PLDI'25）：基于预言（prophecy）的细化类型，用 CHC 求解器自动推断，
  面向 safe Rust（https://www.riec.tohoku.ac.jp/~unno/papers/pldi2025.pdf ）。
- hax：把 safe Rust 子集翻译到 F*/Lean/Rocq；libcrux ML-KEM/ML-DSA 用 hax 加 F*
  做了部分验证（https://github.com/cryspen/hax ；
  https://cryspen.com/post/ml-kem-verification/ ）。

### 1.6 Kani 与 Miri（有界或动态方法）
- Kani：基于 CBMC 的有界模型检查，支持 unsafe；不支持 inline asm，
  `global_asm!` 会带警告忽略；循环按界展开，只有所有 unwinding assertion 都通过
  时结果才可靠；不跟踪生命周期，不检查 Stacked/Tree Borrows
  （https://model-checking.github.io/kani/soundness.html ；
  https://arxiv.org/abs/2607.01504 ）。
- Miri：解释执行 MIR，检测 provenance、类型不变式、数据竞争、弱内存等 UB；
  对确定性程序可找出"所有 de-facto UB"，但只覆盖实际执行到的路径，不是证明
  （https://research.ralfj.de/papers/2026-popl-miri.pdf ）。

### 1.7 Flux
- Flux：给安全 Rust 加细化类型，用 SMT 自动推断循环不变量，适合查下标和溢出。
  TickTock（SOSP 2025）用它验证了 Tock 的进程隔离
  （https://css.csail.mit.edu/6.858/2026/readings/ticktock.pdf ）。我们的实测见
  [Flux 实测](../routes/flux/REPORT.md)。

### 1.8 已经用在星绽上的其他工作
- Converos（USENIX ATC 2025）：用 PlusCal 和 TLC 检查 12 个并发模块，找到 20 个
  缺陷，约 4 人月
  （https://www.usenix.org/conference/atc25/presentation/tang ）。
- KernMiri：给 Miri 加上物理内存和页表的模拟，在 OSTD 的 `mm` 上跑测试并找到
  UB（https://arxiv.org/html/2506.03876v1 ）。
- CortenMM（SOSP 2025）：用 Verus 证明页表锁协议和页表操作，约 8 人月，证明与
  代码之比为 5.2
  （https://zhou-diyu.github.io/files/cortenmm-sosp25.pdf ）。

## 2. 对照系：经典 OS 验证
- seL4：约 8,700 行 C 加 600 行汇编，Isabelle 证明约 20 万行；总计约 25 人年，
  其中内核验证本身约 12 人年；作者估计如果重做可降到 8-10 人年
  （https://www.read.seas.harvard.edu/~kohler/class/cs260r-s17/klein10sel4.pdf ）。
  后续论文给出的数字是 8,500 行 C 的功能正确性约 11 人年
  （https://www.trustworthy.systems/publications/papers/Heiser_26.pdf ）。
- CertiKOS（mC2）：6,500 行 C 加 x86 汇编，并发部分的证明少于 2 人年；
  Coq 证明行数来源未给出（https://flint.cs.yale.edu/flint/publications/cacm19.pdf ）。
- Hyperkernel（SOSP'17）：push-button 验证，在 LLVM IR 层做 SMT，需要把接口设计成
  有限的（https://par.nsf.gov/servlets/purl/10049039 ）；幻灯片给出验证器约
  2,878 行、实现约 10,025 行
  （https://syslab.cs.washington.edu/papers/hyperkernel-sosp-slides.pdf ）。
  人力来源未给出。
- Serval（SOSP'19）：把解释器"提升"为符号求值验证器，应用于 Keystone 和 BPF JIT，
  发现 18 个新 bug（https://www.cs.columbia.edu/~rgu/publications/sosp19-nelson.pdf ）；
  框架加 RISC-V、x86-32、LLVM、BPF 子集约 4,400 行
  （https://unsat.cs.washington.edu/papers/nelson-serval-slides.pdf ）。

## 3. AI/LLM 驱动验证：证据与成本

| 工作 | 语言/目标 | 结果 | 成本 |
|---|---|---|---|
| AutoVerus | Verus / Verus-Bench 150 题 | 137/150（91.3%） | 平均每题 8.8 次调用，全套约 37 美元（GPT-4o）[1] |
| AutoVerus 在系统代码上 | VeruSAGE-Bench | 约 20% [2] | 来源未给出 |
| VeruSAGE-Bench | 8 个 Verus 系统，849 个任务 | 最难项目的无引理变体最好只有 41% | 平均每任务 13.65 美元、15.3 分钟；最难的无引理变体每任务约 96 美元 [3] |
| VeruSyn | 合成训练集 | Sonnet 4.5 在 VeruSAGE 上 54%，微调 32B 模型 49% | 微调模型成本是 o4-mini 的 4% [2] |
| KVerus（ASE'26） | Verus 仓库级任务 | 单文件 80.2%（AutoVerus 56.9%）；仓库级 51.0%；在 Asterinas 内存管理模块中证明了 23 个此前未验证的函数，已被上游接受 | 来源未给出 [4] |
| VeriStruct | Verus 数据结构模块 | 11 个模块中完成 10 个，函数 128/129 | 来源未给出 [5] |
| RagVerus | Verus 仓库级任务 | 受限预算下通过率约提高到 3 倍；RVBench 上相对提升 27% | 来源未给出 [2] |
| Vericoding benchmark | Dafny / Verus / Lean，共 12,504 条规约 | 82% / 44% / 27% | 来源未给出 [6] |
| RAIN | Rocq（CoqStoq 子集） | 超过 90% | 摘要只说"成本显著更低" [7] |
| MachCSL | Rocq，xv6 机器码 | 完整内核加控制台定理 | 约 1,600 美元订阅费；1331 亿输入 token（v1） [8] |
| Anthropic（2026-10） | Rocq，RISC-V 二进制 | 123 个库、239 个 fuzz 入口不崩溃（输入不超过 64MB），约 1.8 亿行 Rocq | "数亿 token"，美元金额来源未给出 [9] |
| Rust 标准库挑战 | Kani/VeriFast 等 | 手写 725 个 Kani harness 加 50 多个 VeriFast 证明；Autoharness 生成 16,748 个，覆盖 4,645 个 unsafe 函数；989 个函数满足完整合约 | 是否使用 LLM，来源未提及 [10] |

[1] https://arxiv.org/abs/2409.13082
[2] https://arxiv.org/pdf/2602.04910
[3] https://arxiv.org/abs/2512.18436
[4] https://arxiv.org/abs/2605.03822
[5] https://www.microsoft.com/en-us/research/publication/veristruct/
[6] https://arxiv.org/abs/2509.22908
[7] https://arxiv.org/abs/2610.30759
[8] https://arxiv.org/html/2609.04043v1
[9] https://www.anthropic.com/research/formal-verification
[10] https://rustfoundation.org/?p=120341

AlphaVerus 和 SAFE 本质上是训练数据生成器：SAFE 对约 2.1 万个 CodeNet 小程序
自演化生成证明，其中约 1 万个通过验证（[2] 的转述）。

观察：
- 小题上的成功率（AutoVerus 91%）无法外推到系统代码（约 20%）。VeruSAGE 的
  任务平均文件长度是算法题的 30 倍（947 行对 32 行），每个任务要几十美元
  （[3]；https://arxiv.org/pdf/2512.18436 ）。
- 规模最大、成本已公开的两个案例（MachCSL、Anthropic）都走机器码加 Rocq
  路线：证明极长、高度重复，但完全由内核检查，人只审规约。Anthropic 自己指出
  AI 写出的证明冗长重复，而且有通过改代码来"刷"定理的 reward hacking 风险，
  需要审计补丁（[9]）。
- 在 Asterinas 自身上，KVerus 已经有被上游接受的 agent 证明（[4]），是 Verus
  路线可以由 agent 推进的直接证据，但规模是 23 个函数。

## 4. 适合快速拿到 No-UB 与 panic-free 结果的 push-button 或有界方法
- Kani 加合约（std 挑战模式）：每个 unsafe 函数一个 harness，自动给出 UB 检查
  （越界、悬垂、未对齐、算术溢出、panic）。缺点：结果是有界的；不支持 inline asm；
  不检查 aliasing；无前置条件的"通过"只能当分诊信号
  （https://model-checking.github.io/kani/soundness.html ；
  https://rustfoundation.org/?p=120341 ）。agent 写 harness 的成本很低，Autoharness
  甚至能自动生成。
- Hyperkernel/Serval 式 push-button：要求接口有限、循环有界，通常要按验证需要
  改写系统；对已有的通用 OS 代码（OSTD）不能直接套用（上文 2 节的来源）。
- Miri：可在 OSTD 的 ktest 或单元测试上跑，快速发现 UB，但只覆盖执行到的路径；
  内核依赖的 inline asm 和硬件访问需要打桩（https://research.ralfj.de/papers/2026-popl-miri.pdf ）。
- Anthropic 式"二进制级不崩溃"定理：可靠性强（无界、全输入），但 token 消耗是
  数亿量级，而且目前只支持单线程、静态链接的用户态 RISC-V 二进制（[9]）；
  对多核内核，MachCSL 是唯一的先例。

## 5. 对比表

| 路线 | 层次 | No-UB | panic-free | unsafe 裸指针 | 原子 | inline asm | 自动化与 agent 友好度 | 可靠性 | 成熟度与 OS 先例 |
|---|---|---|---|---|---|---|---|---|---|
| Verus（vostd） | 源码 + SMT | 需在 PPtr/raw_ptr 模型内证明 | 溢出和越界是证明义务 | 有（PPtr、raw_ptr、expose） | 有（SC 加 ghost 不变式） | 需信任假设（待核实） | 高；有多个 agent 工作，含 Asterinas 上的 KVerus | 无界；TCB 含 Z3 和 rustc | 高：Atmosphere、VeriSMo、NrOS、vostd |
| Anneal | MIR + Lean | 是（核心卖点） | 需显式 noAbort 合约 | 仅实验性 Profile v2，无别名模型 | 未提及 | 必须公理化 | Lean 内核把关，适合 agent；证明体量未知 | 无界；alpha | 低：无 OS 先例 |
| Aeneas | 纯函数式 Lean | safe 部分 | 是（SymCrypt 已做到） | 不支持 | 不支持 | 不支持 | 高（为 agent 设计） | 无界 | 中：密码学 |
| MachCSL 式 | 机器码 + Rocq | 隐含于不变式 | 隐含 | 天然支持（机器码） | 天然（TSO） | 天然 | 极度依赖 agent；xv6 约 1,600 美元订阅费 | 无界；编译器不在 TCB | 一个先例（xv6，C） |
| RefinedRust/VeriFast/Gillian | 分离逻辑 | 是 | 是 | 强 | 有限（来源未给出） | 否 | 半自动，agent 数据少 | 无界 | 研究原型 |
| Kani | MIR → CBMC | 有界 | 有界 | 是（无 aliasing） | 部分 | 不支持 | 最高，可自动生成 harness | 有界 | 高：std 挑战 |
| Miri | 动态 | 只覆盖执行路径 | 只覆盖执行路径 | 最完整的 UB 检测 | 是 | 不支持 | 无需证明 | 非证明 | 高 |

## 6. 判断
1. "尽快拿出大成果"：最短路径是在 Verus（vostd）上扩大覆盖，用 KVerus 一类的
   agent 管线补证明。理由：已有 OSTD 规约骨架；Asterinas 上已有 agent 证明被上游
   接受（https://arxiv.org/abs/2605.03822 ）；Atmosphere 证明了 PPtr 风格的裸指针
   kernel 可以做（https://mars-research.github.io/doc/2025-sosp-atmo.pdf ）。
   风险：系统级 Verus 任务的 agent 成功率只有约 50%，每个任务十几美元
   （https://arxiv.org/abs/2512.18436 ）；inline asm、MMIO、int-to-ptr 只能当信任
   边界处理。
2. "token 友好"：机器码加 Rocq（MachCSL）和 Anthropic 的 OSS-Fuzz 工作说明，
   只要规约清晰，agent 可以在几周到 3 个月内产出百万行级的证明，可靠性最强、
   TCB 最小（https://arxiv.org/html/2609.04043v1 ；
   https://www.anthropic.com/research/formal-verification ）。但 OSTD 是
   x86-64/RISC-V 上的 Rust 多核代码，二进制级需要 x86 语义（目前没有公开的 OS
   级先例）或改用 RISC-V 构建，前期框架成本高，不符合"快"。
3. Anneal：对 No-UB 的表述最贴合目标，Lean 内核可信度高。但裸指针没有别名模型，
   原子和 asm 也不支持，当前只适合作为 OSTD 中纯计算或 safe 子模块的试点
   （https://raw.githubusercontent.com/google/anneal/main/README.md ）。
   Aeneas 不支持 unsafe，只能覆盖 OSTD 中的 safe 纯函数部分。
4. 建议的组合：先用 Kani 加 Miri 在 1.4k 行 unsafe 上快速做出"有界的 No-UB 与
   panic-free"报告（低成本、可见，但必须明确标注为有界），同时继续推进 Verus 的
   无界证明，把汇编和 MMIO 列为显式的信任假设。如果预算允许，再挑一个小而关键的
   模块（如 boot 或 trap 汇编）做 MachCSL 式的机器码试点。
