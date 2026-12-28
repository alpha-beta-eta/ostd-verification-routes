# OSTD 验证路线评估

目标是形式化验证星绽（Asterinas）的 OSTD，进而验证整个星绽内核。这里对几条候选
路线做实测，比较它们能证明什么、卡在哪里、要花多少证明和 token。最小要宣称的性质
是 No-UB 和 panic-free。

2026-12-24 的会议定了两条方针：选一条对 agent 的 token 消耗友好的路线；选一个
见效快的验证目标，先拿出一个大成果。

## 文档

| 文档 | 内容 |
| --- | --- |
| [OSTD 与内核的可行性](docs/feasibility.md) | 各路线分别对 OSTD 和星绽内核是否可行：内核盘点、缺陷分类、三个内核样本的证明、应用层定理、vostd 内外对照、调度器的拆分、Kani 全内核扫描、建议的分工和步骤 |
| [说法的定义](docs/claims.md) | No-UB、panic-free、应用层性质等各指什么，依赖哪些假设，对外怎样表述 |
| [路线对比](docs/routes.md) | Verus、Kani、Aeneas、MachCSL 的实测，五个函数的公共基准，结论与建议 |
| [unsafe-Verus](docs/unsafe-verus.md) | 昱玮的 unsafe-verus 技能及其漏检分析、在 `mm/heap` 上的盲测、OSTD 的 unsafe 构造盘点、Verus 对每种构造的支持、vostd 实际验证了多少 unsafe 代码 |
| [Anneal 报告](docs/anneal.md) | 在 MIR 层用 Anneal 验证 OSTD 的困难：51 个捕获探针、五个 OSTD 函数、三个内核函数和一个自旋锁的证明、与 Verus 的成本对比 |
| [汇编的规约](docs/asm-spec.md) | 能否为 OSTD 的全部汇编写出规约：按规约所需概念分类，哪些需要 Iris，有哪些原则上的障碍 |
| [任务切换的规约](docs/switch-spec.md) | RISC-V `context_switch` 的三层规约，Rust 一侧用 Verus 检查；调度器能否单独验证 |
| [每处汇编的规约：Verus 与中文](docs/asm-verus.md) | OSTD 全部 123 处汇编，每处一份中文规约和一份经 Verus 检查的规约，并证明转写的指令满足规约；对验证 OSTD 的用处和限制 |
| [汇编的三层规约](docs/asm-spec-catalog.md) | OSTD 123 处汇编逐处的三层规约、48 条全局不变量、写规约时发现并经复核的 19 个缺陷 |
| [Rust Reference 对汇编的要求](docs/asm-reference.md) | Reference 对汇编和 extern 接口规定了什么、没规定什么；用可检查的规则查 OSTD，含链接器 section 的 UB |
| [附录 A：内联汇编](docs/inline-asm.md) | OSTD 全部 `asm!` 和 `global_asm!` 的审查 |
| [附录 B：Verus 与 vostd](docs/verus-ostd.md) | vostd 的 224 条未证明假设、顶层定理“用户程序破坏不了内核”、`page_keeper` 补证明 |
| [MachCSL 调研](docs/machcsl.md) | MachCSL 论文的方法、成本，以及对 OSTD 的适用性 |
| [vostd-machcsl 的进展](docs/vostd-machcsl.md) | `ai-playground` 分支的 M0：从复位证到 `core::fmt::write`，我们的构建与产物复现 |
| [文献调研](docs/literature.md) | 各工具的能力、OS 验证案例、agent 驱动验证的成本 |

## 结论

内核与 OSTD 应当分开处理：内核没有 `unsafe`，要证的主要是 panic-free 和功能正确，
顺序代码用 Verus 已经能完整证明。理由和数据见
[OSTD 与内核的可行性](docs/feasibility.md)。下表主要针对 OSTD。

| 路线 | 实测结果 | 定位 |
| --- | --- | --- |
| Verus（vostd） | 五个函数每个只要 3 到 10 行规约和证明，约 2 秒检查完；原样的裸指针解引用和整数转指针不接受，要改写成权限形式。vostd 已覆盖 37.7%。堆的 slab 分配器（381 行）由 agent 在 vostd 之内 32 分钟、34.2 万 token 证完，之外 16 分钟、20.0 万 token；因 [#4252](https://github.com/asterinas/asterinas/issues/4252) 不能说它已证明 No-UB | 主线，由 agent 推进 |
| unsafe-Verus | OSTD 的 1,265 处 unsafe 中，Verus 原样能接受 44%，改写后能用 11%，要新写可信规约 24%，完全不支持 9%；vostd 含 unsafe 的 500 个函数只验证了 113 个；该技能自报与 Google 的 unsafe-rust 审查技能相比漏了 45 项。在 `mm/heap` 上盲测约 30 分钟：在抽取模型上验证 17 条条款，独立找到一个已知的契约违例（#3920），漏了已知的 use-after-free（#4252），因为抽取模型时改写掉了出问题的 API | `mm` 可推进，`arch` 要靠机器码层；规约和抽取模型都要拿独立审查结果查漏 |
| Kani | 打两处依赖补丁后整个 `ostd` 能编译；原样的 `page_size` 和 `VmReader::read` 几秒验证完；结论有界，不查别名 | 快速拿出有界的 No-UB 与 panic-free 报告 |
| Anneal | 五个函数每个要 206 到 986 行证明；两个内核函数上，agent 用的 token 是 Verus 的 2 到 6 倍；“验证通过”不说明不会 panic；没有类型不变量；整数转指针、原子操作和别名模型不能同时使用 | 只适合抽出来的叶子函数；内核样本的 15 个函数原样能捕获 9 个，改写三类标准库调用后 13 个 |
| MachCSL | `ai-playground` 分支约 50 小时把 M0 从复位证到帧元数据初始化中的 `core::fmt::write`，覆盖 4,391 个 PC，约占 71,800 条指令的 6%，每 PC 约 15 行，但只是一条执行路径；证明绑定在作者机器上那份逐字节相同的 ELF，我们重新构建后检查失败 | 只用于汇编、启动、页表切换和陷入 |
| Aeneas | Charon 能抽取整个 `ostd`，Aeneas 翻译时崩溃；裸指针和原子操作无法处理 | 不适合 OSTD；抽成独立 crate 的内核安全算法可行，范围锁已完整证明 |
| Flux | 在范围锁上证明了不越界、不溢出和部分不变量，约 4 秒检查完；写不出相邻元素的关系，默认设置会漏报 `panic!` | 只用来查内核的下标和算术 |

verusLens 没有公开资料，没有评估。

另有三项实验不属于某一条路线，细节见[可行性](docs/feasibility.md)：

- **应用层性质可以证。** 对修复后的 exFAT 读写代码，证明了“写进去的能原样读出来，别的
  文件不变”，普通读写和 `O_DIRECT` 混用也成立。对象是抽取出的单线程代码，不含目录操作和断电。
- **Verus 支持 `dyn Trait` 的常见用法**，不支持 `dyn Fn`、`dyn FnMut`、`dyn Any` 和 `asm!`。
- **只验证 OSTD，能得到调度器的安全性，得不到活性。** 在简化模型上，任意调度器都不会让
  一个任务同时在两个 CPU 上运行；“任务最终会运行”要给调度器写约定，再由内核一侧证明。

## 目录

| 目录 | 内容 |
| --- | --- |
| `routes/` | Verus、Kani、Aeneas、MachCSL、Flux、unsafe-Verus、汇编盘点和任务切换模型的实验文件；内核的盘点（`kernel-inv/`）、issue 分类（`issues.py`）、Kani 扫描（`kani/sweep/`）、三个样本（`range-lock/`、`exfat-bitmap/`、`exfat-fat/`）、exFAT 缺陷在 QEMU 中的复现（`exfat-qemu/`）、唤醒已退出任务的复现（`exited-wake/`）、应用层定理（`exfat-app/`，带缓存的读写在其中的 `buffered/`）、vostd 内外对照（`heap-slab/`）、Verus 的特性支持（`verus-features/`）、调度器的拆分（`sched-split/`）、逐处汇编的 Verus 规约（`asm-verus/`）、规约与 Rust 状态的衔接、任务切换的令牌和 TLB 小模型（`asm-rust/`）、Anneal 捕获探测（`anneal-kernel/`）和改写、溢出检查与 panic 的实验（`anneal-refactor/`） |
| `probes/`、`proofs/` | Anneal 的捕获探针和九个证明 |
| `asm/` | 内联汇编实验 |
| `theorem/`、`patches/`、`vostd/` | 附录 B 的顶层定理、vostd 补丁和假设盘点 |
| `results/` | 各项实验的原始记录 |
| `tools/` | 运行和检查脚本 |

各实验的版本和复现方法写在对应文档的末尾。

实验用到五个不同的 Verus 构建，比较不同实验的时间和项数时要注意：

| Verus | 用在哪里 |
| --- | --- |
| `0.2026.12.20.7c69201`（发布版） | 绝大多数实验：内核样本、exFAT、slab 分配器（之外）、Verus 特性、逐处汇编规约、unsafe-Verus 试用 |
| `0.2026.12.26.3b87d58`（vostd 自带） | 汇编规约接进 vostd（[`asm-vostd/`](routes/asm-vostd/README.md)），任务切换接到真实的 `processor.rs` 和 `scheduler/mod.rs`（[`asm-vostd/switch/`](routes/asm-vostd/switch/README.md)） |
| `7398a6c`（vostd 的 fork，主线日期 12.24） | Anneal 报告中的补证明、任务切换的规约 |
| 未记录 | slab 分配器在 vostd 之内的证明（基线 vostd `d31b644c7`，报告没有写 Verus 版本），所以“之内 32 分钟、之外 16 分钟”可能不是在同一个验证器上比的 |
| `0.2026.12.20.966418d` 和 KVerus `6f3257f` | 只是 unsafe-Verus 技能调试时用的版本，我们没有用它们跑实验 |

逐处汇编规约和 vostd 试接的验证输出见 [`results/asm-verus-verify.log`](results/asm-verus-verify.log) 和
[`results/asm-vostd-verify.log`](results/asm-vostd-verify.log)，任务切换的见
[`results/asm-vostd-switch-verify.log`](results/asm-vostd-switch-verify.log)。

## 许可证

`asm/` 中的代码主要是为本调研编写的，其中 `shared_ref.rs` 改编自附录 A 中 Jung 的文章。
`probes/`、`proofs/` 和 `routes/` 中的 Rust 代码摘自或改写自
[Asterinas](https://github.com/asterinas/asterinas)，`asm/` 中的部分汇编也摘自
Asterinas，`vostd/assumptions.json` 摘录了 vostd 的代码，
`patches/` 是对 vostd 的修改。这些内容按 MPL-2.0 授权，全文见
[`LICENSE-MPL`](LICENSE-MPL)。`routes/kani/ostd/x86_64-step.patch` 修改的是 crate
`x86_64` 0.15.5，沿用该 crate 的 MIT 或 Apache-2.0 许可证。
