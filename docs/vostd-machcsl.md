# vostd-machcsl 的实际进展

[MachCSL 调研](machcsl.md)写的是论文，[路线对比](routes.md#machcsl)用的是
`main` 分支的 `65abf94`，那时还没有任何 OSTD 证明。本文看
[asterinas/vostd-machcsl](https://github.com/asterinas/vostd-machcsl) 的
`ai-playground` 分支，它在 `65abf94` 之后新增了 16 个提交，开始证明 M0。下文
固定在 `a84e6e7`（2026-12-26）。

## 结论

1. **M0 已经从复位证到 OSTD 早期初始化的中途。** 证明跟随启动核，从复位开始，
   经过 Sv48 建表、清 BSS、解析设备树、早期分配器、CPU-local 存储，一直到帧元数据
   初始化中对 `core::fmt::write` 的调用，单核配置共覆盖 4,391 个不同的内核 PC。
   最小内核本身约有 71,800 条指令，覆盖率约 6%。`kernel_main`（M1）还没到。
2. **速度比按 xv6 外推的快得多，但两者证明的东西不一样。** M0 在约 50 小时的日历
   时间里新增了约 70,000 行 Lean，平均每个 PC 约 15 行；按 xv6 算是每条指令 83 行。
   差距主要因为 M0 证的是**一条具体的执行路径**：给定 ELF 和一类设备树，单核，
   延续（continuation）开放，只有部分正确性。xv6 的每个函数都有通用规约和全局
   不变量，并且要在任意交错下成立。所以 15 行每 PC 不能直接拿来替换路线对比里的
   外推。
3. **证明绑定在一份逐字节相同的二进制上，我们没能复现。** 用同一 Asterinas 提交、
   同一工具链重新构建，得到的 ELF 比文档记录的小 1,344 字节，哈希不同，
   `verify_m0.lean` 报 53 个错误。原因是 panic 位置字符串里嵌着源码的绝对路径，
   路径长度一变，只读数据和代码地址就跟着变。仓库给了重新生成快照的流程，但每次
   换机器、换路径或升级 `rustc` 都要重新走一遍。
4. **库本身是健全的。** `lake build`（3,924 个任务）和 `lake test` 都通过，树中
   没有 `sorry`。顶层的 `riscvPowerAdequacy` 依赖 Sail 生成代码中 67 个浮点外部
   声明；MachCSL 有 172 处 `bv_decide`，因此要信任 Lean 编译器。可选的多配置检查
   另用了 10 处 `decide +native`。
5. **它证的仍然不是 Rust 意义上的 No-UB。** 证明的是机器码沿这条路径执行时内存访问
   安全、寄存器和内存满足给定的后置条件。别名规则、引用有效性这些 Rust 层的概念在
   这里不出现。

对路线选择的含义：MachCSL 把 OSTD 的启动路径证到了源码层工具看不到的地方，
包括汇编入口、页表切换、SBI 交接和设备树字节，这一点已经有实物。但它能扩展到
多大范围，要看 M1 以后能否从“一条路径”过渡到“一个函数一份规约”，以及能否摆脱
对单份二进制的依赖。现阶段把它定位在边界（汇编、启动、页表、陷入）上，结论不变。

## 做了什么

### 对象

客户内核是 [`kernels/m0`](https://github.com/asterinas/vostd-machcsl/blob/a84e6e7/kernels/m0/src/lib.rs)：
`#[ostd::main]` 里只有一个死循环。即便如此，OSTD 的 `start_kernel` 在进入它之前
要做完整的初始化，所以启动路径本身就是一段不小的 OSTD 代码。构建用 Asterinas
`2a18de486`、OSDK 0.19.0、`nightly-2026-11-16`，目标 `riscv64imac-unknown-none-elf`，
release。

### 证明的结构

- **从 ELF 到指令。** Lean 在细化时读入 ELF 文件，逐字节比对后按程序头装入物理
  内存映像。每条用到的指令记录一个四字节取指窗口，用 Sail 解码器在 Lean 内核里
  求值（`decide +kernel`），压缩指令还要检查展开结果。
- **从指令到 Iris 证明。** 每条指令用 MachCSL 的取指、执行、退休规则组合成
  weakest precondition。分支方向必须与符号寄存器值一致。
- **长路径用证书。** 前 478 个 PC 是逐段手写的证明。之后从 `find_node` 开始，
  用一个在 Lean 中执行的检查器按块推进：`program.run` 在每一块检查 PC 和内存，
  并证明了这个检查器的结果能转换成 WP。块的边界和调度由 Python 脚本从
  `llvm-objdump` 的输出提出候选，脚本不在信任基内，候选不对只会让检查失败。
- **可复用的函数规约很少。** [`docs/binary.md`](https://github.com/asterinas/vostd-machcsl/blob/a84e6e7/docs/binary.md#layout-and-relocation)
  列了七个能在不同布局下实例化的定理，例如 `memcpy`（只覆盖 8 字节对齐、长度是
  8 的倍数且至少 16 的情形）、函数序言、`AUIPC/JALR` 调用对。其余大部分是这条
  路径专用的：寄存器分配、栈槽、函数内偏移和数据样本都按这次构建写死。

### 最近三天的推广

`ai-playground` 最后十几个提交（“generalize …”）把证明从一组固定输入推广开：

- **板卡。** 硬件参数（hart 数、一个页对齐的 RAM bank）成为 `Board` 类型类，机器
  状态、调度、Iris 资源和 adequacy 共用。复位证明对任意 hart 数成立。
- **设备树。** 证书只依赖 ELF、DTB 和启用的 hart 数，DTB 的物理地址、固件保留区和
  启动 hart 编号都被量化掉。稀疏的 hart ID、跨 4 GiB 的 RAM、DTB 放在 4 GiB 以上
  都有测试。
- **多核的一部分。** 2、4、8 核配置覆盖到 4,557 个 PC，包括为从核分配和拷贝
  CPU-local 存储。但从核本身不执行，其他 hart 和设备不干预。

| 启用的 hart | RAM | 总块数 | 不同的内核 PC |
| ---: | ---: | ---: | ---: |
| 1 | 128 MiB | 64,415 | 4,391 |
| 2 | 64 MiB | 80,239 | 4,557 |
| 3（合成） | 96 MiB | 104,260 | 4,562 |
| 4 | 128 MiB | 110,793 | 4,557 |

表中数字取自该分支的 [`docs/m0.md`](https://github.com/asterinas/vostd-machcsl/blob/a84e6e7/docs/m0.md#multi-hart-and-ram-checks)，
我们没有独立复现（原因见下一节）。

### 规模与速度

| 量 | 数值 |
| --- | ---: |
| M0 证明的日历时间 | 约 50 小时（`48706e1` 2026-12-24 21:49 到 `a84e6e7` 2026-12-26 23:49） |
| 新增 `M0/` | 678 个文件，69,581 行，其中快照数据约 3,000 行 |
| `M0/` 中的定理 | 2,948 个 |
| MachCSL 库的改动 | 新增 7,347 行，删除 546 行（超页、Sv48/Sv57、板卡参数化等） |
| 工具和测试 | 新增 3,716 行和 2,091 行 |
| 提交者 | 22 个提交来自 rikosellic，1 个来自 Xinyi Wan |

仓库没有记录用了多少 agent 时间和 token，提交信息也不写证明了什么（多是
“progress”“generalize”）。上表只能说明产出速度，不能换算成成本。

## 我们的复现

在 WSL 中用 Lean 4.37.1 和 12 个线程：

- `lake build` 通过，3,924 个任务，约 15 分钟，峰值内存 9.3 GB；`lake test` 通过，
  约 52 秒。
- `#print axioms` 的结果与 README 一致：复位、解码、LR/SC 等定理只依赖三个标准
  公理；`riscvPowerAdequacy` 和 `wp_read_ram` 另外依赖 67 个 Sail 浮点外部声明。
- 用 `tools/build_m0.py --verify` 在 Asterinas `2a18de486` 上重新构建并检查 ELF：
  构建成功，ELF 为 1,035,512 字节，SHA-256 `bf97d9cd…`；文档记录的是 1,036,856
  字节、`fd80a3f3…`。`verify_m0.lean` 在比对指令字节时报 53 个错误，
  `M0.Artifact.request_code` 因此依赖 `sorryAx`，检查失败。
- ELF 里有 94 个字符串含 `/root/` 开头的绝对路径，例如
  `/root/routes/asterinas-m0/ostd/src/smp.rs` 和 cargo registry 里 `fdt` 的源码
  路径。它们来自 panic 位置信息。作者的路径长度不同，只读数据段的大小就不同，后面
  的地址整体平移。
- 没有装 QEMU，所以没有生成 DTB，设备树相关的检查本来就会停在早期启动信息
  构建处。即使 ELF 一致，我们这次也只能复现到那里。

这个结果不说明证明有错，只说明证明的对象是作者机器上的那一份二进制。要在别处
复现，要么用 `--remap-path-prefix` 之类的办法让构建可复现，要么按
[`docs/binary.md`](https://github.com/asterinas/vostd-machcsl/blob/a84e6e7/docs/binary.md#after-relinking)
重新生成快照和调度，再重建证明。后者对地址平移大多只改常数，但寄存器分配或
指令序列一变，就要新的证书或证明。

## 与前面估计的对照

[路线对比](routes.md#成本外推)按 xv6 的 83 行每指令外推，空内核要约 560 万行。
M0 的实测是约 15 行每 PC，若照此外推，71,800 条指令约 110 万行。两个数都不该
直接用：

- 15 行每 PC 来自启动路径。这段代码大多是顺序执行的初始化，循环按一次计，没有
  并发，也没有要在任意调用者下成立的规约。
- 覆盖“不同的 PC”不等于证明了这些函数：只证明了这条路径实际走到的分支，
  别的分支、别的调用者都没有覆盖。
- xv6 的数字含全局不变量、并发和崩溃安全，这些在 M0 都还没有开始。

更有用的观察是**进度**：三天内从“第一条指令”推进到四千多个 PC，并且已经从单一
输入推广到一族板卡和设备树。M1 要求在 `kernel_main` 处建立栈、帧元数据、分配器
和内核映射的所有权，那时才会遇到不变量设计，这是论文说 agent 最不擅长的部分。
建议到 M1 时再测一次证明行数每 PC。

## 版本

| 对象 | 版本 |
| --- | --- |
| vostd-machcsl | `ai-playground` 分支 `a84e6e7`（2026-12-26），基于 `main` 的 `65abf94` |
| Lean、iris-lean | 4.37.1，iris-lean v4.37.1 |
| Asterinas（M0 客户内核） | `2a18de486`（2026-12-07） |
| Rust、OSDK | `nightly-2026-11-16`（rustc 1.102.0-nightly `5f4effd57`），cargo-osdk 0.19.0 |

原始记录在 [`results/machcsl-m0.jsonl`](../results/machcsl-m0.jsonl)。

## 复现

```bash
git clone https://github.com/asterinas/vostd-machcsl && cd vostd-machcsl
git checkout a84e6e7
LEAN_NUM_THREADS=12 lake +leanprover/lean4:v4.37.1 build
lake +leanprover/lean4:v4.37.1 test

# 另备一份 Asterinas 2a18de486，装好 nightly-2026-11-16 和 riscv64imac 目标
python3 tools/build_m0.py --asterinas /path/to/asterinas --verify
```
