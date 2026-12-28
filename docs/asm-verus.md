# OSTD 每处汇编的规约：Verus 与中文

asterinas `2912c5390` 的 OSTD 一共有 123 处 `asm!` 和 `global_asm!`。本文给每一处都写了
中文规约和 Verus 规约，并证明按指令转写的模型满足规约。

| 架构 | 处数 | 逐处规约 | 源码 |
| --- | ---: | --- | --- |
| x86-64 | 54 | [x86.md](asm-specs/x86.md) | `x86.rs`、`x86_sys.rs` |
| AArch64 | 40 | [arm.md](asm-specs/arm.md) | `arm.rs`、`arm_sys.rs` |
| RISC-V | 19 | [riscv.md](asm-specs/riscv.md) | `riscv.rs` |
| LoongArch | 10 | [loongarch.md](asm-specs/loongarch.md) | `loongarch.rs` |

源码在 [`routes/asm-verus/`](../routes/asm-verus/)，格式和运行方法见其中的
[README](../routes/asm-verus/README.md)。

## 每处写了什么

- **中文**：作用、前提、保证、注意四项。没有形式化的前提、隐含的假设和代码的缺陷写在注意里。
- **`_asm`**：把指令逐条转写成机器状态之间的关系。
- **`_req` 和 `_ens`**：前提和保证，不提具体指令。
- **`_ok`**：证明前提加上转写能推出保证，并且只改动了声明过的寄存器。Verus 检查的只是“转写推出保证”这一步，
  转写本身是否忠实于指令，Verus 不检查，要靠下面第 4 条的语义对照。不少转写已经写成接近保证的样子，例如 Arm 读
  ESR 的转写直接写“IRQ 已屏蔽时读到 ESR_EL1”，于是 `_ok` 不需要任何证明步骤：320 个 `_ok` 中有 84 个证明体为空。
  对这些位置，“证明了转写满足规约”几乎没有增加信息，可信度来自转写和语义对照。
- **`_sat`**：给出满足前提的状态，说明前提不自相矛盾。
- **可执行的桩**：Rust 代码调用它，由 Verus 检查前提，得到保证。启动入口、任务切换这类不能当普通函数
  调用的汇编没有桩，数据头（如 Multiboot 头）只证明字段的取值。

## 怎样防止规约写错

1. **Verus**：整个 crate（123 处逐处规约加外部封装）1,452 项通过，0 个错误，输出见
   [`results/asm-verus-verify.log`](../results/asm-verus-verify.log)。没有 `assume` 和
   `admit`。信任的公理（`external_body` 的 `proof fn`）有八条：`axiom_max_user`（用户地址在低半部分）、
   `axiom_fpsys`（Arm 浮点控制寄存器写入后能读回）、`axiom_vectors_addr`（陷入向量的地址来自 `trap.S`），
   以及 Arm 幽灵软件状态的五个操作（开关中断、借还设备内存、改动已登记的软件状态）。后五条不是事实断言，
   而是对幽灵状态的可信操作，表达“这些状态只能这样变”；它们的代价是：没有登记的守卫或设备写入仍然看不到。
2. **变异测试**：改动转写或规约中的一处，验证应当失败。各文件都跑过，没有被拒绝的变异逐个看过，
   属于临时寄存器、等价改动，或者只缩小了转写允许的行为。
3. **两轮复核**：每个文件先由没有参与编写的子代理对照源码和手册复核，再由第三个子代理复核前一轮的改动。
   两轮都没有发现指令抄错，但两轮都查出了前提或保证的问题，一共约二十处，例如缺页会改动异常寄存器、处理程序
   可能睡眠、进入用户态前分页必须打开、任务切换后原任务要能切回、启动序列前后接不上。都已改正。**每一轮复核
   都还能查出前一轮的问题，所以这些规约的可信度主要靠人工复核，不是靠证明。**
4. **语义对照**：把手写的指令语义抽成可执行的求值器，在真实 CPU（x86 经 KVM）和 QEMU（RISC-V、AArch64、
   LoongArch）上与单条指令和整段 `.S` 函数对照，没有无法解释的差别。对照查出过一处规约错误：RISC-V 的
   `csrw sstatus` 原先写成整个寄存器等于写入值，实际只写可写位，2026-12-27 已改正（`sstatus_wr`）；RISC-V 的 CSR 写入还与官方 Sail 模型
   逐条对照。123 处中有 38 处没有机器测试（启动、虚拟化、TLB、缓存等）。QEMU 不是官方模型。详见
   [`conform/`](../routes/asm-verus/conform/README.md)。

## 对验证 OSTD 有什么用

**能用的地方。** vostd 验证的是 Rust 代码，汇编处只能信任一条手写的假设。这里的 `_req` 和 `_ens`
就是这样的假设，而且多了一层证据：它们从转写的指令证明得到，不是只凭阅读写下的。`usage.rs` 给出八个调用
示例，证明契约接得起来：初始化陷入入口、读熵源、内核内复制、“运行用户程序、保存浮点、恢复浮点、再运行”、
缺页后读 CPU-local 基址、来回切换任务、LoongArch 的用户态浮点异常。前后两步的次序写反时，Verus 会拒绝。

**主要的收获是前提。** 很多前提在源码里没有写成 Safety 注释，写规约时才暴露出来。例如 RISC-V 的
`run_user` 要求用户上下文的 SPP 和 SIE 都是 0，否则会以内核权限跳到用户给的地址。

**外部 crate 的汇编也写了。** OSTD 还调用 `x86_64`、`riscv`、`loongArch64`、`tdx_guest` 等 crate 里封装的
汇编（开关中断、写 CR3、刷新 TLB、读写 MSR 等）。这些共 121 处操作各写了一份规约，97 处有转写证明，见
[`ext_x86.rs`、`ext_riscv.rs`、`ext_loongarch.rs`](../routes/asm-verus/) 和清单
[`results/asm-ext.jsonl`](../results/asm-ext.jsonl)。

**在 vostd 里试接了一小类。** 用 vostd 自己的 Verus（`0.2026.12.26.3b87d58`）验证提交 `d930561` 里的这份规约
（当时 982 项，未含后来补的外部封装），一处不改地通过。又把 x86 开关中断接到 vostd 的关中断守卫上：原来整个 `external_body` 的 `DisabledLocalIrqGuard::new`
现在证出了函数体，整个 `ostd` crate 2,406 项通过。详见 [`asm-vostd/`](../routes/asm-vostd/README.md)。

**还不能直接用的地方。**

- 只接了 x86 的开关中断和任务切换。`drop` 不能带幽灵参数，所以守卫离开作用域的效果验证器仍看不到。
- vostd 的多数组件基于 v0.16.0，本文对应 `2912c5390`。两者的 x86 `syscall.S`、`trap.S` 和
  RISC-V 启动文件不同，要先对照再搬。
- 机器状态在这份规约里还没有主人。一种约定已经用 RISC-V 的任务切换试过：硬件状态归 CPU，运行中的任务借用，上下文内存归任务，
  见 [`asm-rust/`](../routes/asm-rust/README.md)。x86 的任务切换已按这个约定接到 vostd 真实的
  `processor.rs` 和 `scheduler/mod.rs` 上，见 [`asm-vostd/switch/`](../routes/asm-vostd/switch/README.md)。这份规约本身还没有改用它。
- 令牌里有通用寄存器和单独的一份内存，Rust 代码改动它们时令牌不会更新，Verus 因此会接受错误的调用。对 RISC-V 的
  `run_user` 试过一种改法，令牌只留 CSR 等状态，上下文用 `&mut` 传，见 [`asm-rust/`](../routes/asm-rust/README.md)。其余各处没有改。
- x86 的三种令牌（`Cpu`、`Mach`、`Vmx`）之间没有转换，不能在同一个函数里混用。

## 信任什么

- 指令语义是手写的。已和真实 CPU、QEMU 对照（见上文语义对照），RISC-V 的 CSR 部分还和官方 Sail 对照，
  但 QEMU 不是官方模型，38 处没有机器测试。
- 转写是否忠于原文：119 处中 90 处由脚本逐条核对指令名，其余 29 处和启动、浮点的汇总靠人工比对。
- 用户态代码不能改内核内存（`user_ran`）是引理的假设，依赖页表正确，没有证明。
- 只有一个 CPU，顺序一致。内存序、其他 CPU 和设备的并发访问写在注意里，大多没有建模。对其中起作用的几处，
  另用 herd7 单独做了 litmus 测试，见 [`asm-litmus/`](../routes/asm-litmus/README.md)：现有写法大多正确，但替用户
  释放锁的比较交换在 Arm、RISC-V 上不保证次序（Arm 目前只有单核，不触发）。Arm 按地址刷新 TLB 一处另有一个 Verus 小模型，包含 TLB 重新填充和
  屏障的作用，见 [`asm-rust/`](../routes/asm-rust/README.md)。

要去掉前两条，需要在机器码层证明，见 [MachCSL 调研](machcsl.md)。

## 写规约时发现的问题

大多是读代码或用模型得出的，没有对外报告。其中七个这次在没有改动的发布版内核上真实复现了（x86 两个、其他架构五个，见最后一张表）。

### 旧报告没有的

| 位置 | 问题 | 依据 |
| --- | --- | --- |
| Arm `mm/mod.rs:180` | 用户和内核共用一张根页表，两半地址都是 48 位。用户页还能从 `0xffff_0000_0000_0000 + va` 访问，而按地址刷新 TLB 不覆盖这个别名。解除映射后，用户程序可能还能访问已释放的页 | 主会话核对过源码；模型引理 `user_alias` |
| x86 `irq/ops.rs:36` | 在 TDX 虚拟机里，`hlt` 触发 #VE 时中断已经打开，处理程序先处理中断再停机，可能错过唤醒 | 作者和复核者都核对过源码；Linux 修过同样的问题；另建了小模型 [`asm-tdx-halt/`](../routes/asm-tdx-halt/README.md) 确认这个交错存在，但后果有界：下一个定时器滴答（约 1 ms）会再次唤醒，不会永久卡死 |
| LoongArch `trap.S`、`bsp_boot.S` | SAVE7 没有初始化，陷入入口却依赖它为 0；DMW3 没有清零，若固件打开了用户窗口，用户程序可以绕过页表 | 对照了手册；是否出错取决于固件 |

### 旧报告已有，这次补了证据的

| 位置 | 新证据 |
| --- | --- |
| x86 `read_once`、`write_once` 的大小检查（[asterinas#3894](https://github.com/asterinas/asterinas/issues/3894)） | 独立小程序复制了两个函数体，读 3 字节和写 16 字节都出错；调试版中止，发布版返回错误的结果 |
| LoongArch 泄露内核 sp | 查完了从 `run_user` 到用户栈的整条路径；泄露的值是 `sp - 104` |
| LoongArch CRMD 的 DATF、DATM 为 0 | 手册 7.4.1 明确要求软件重填 TLB 时设为 1 |
| RISC-V `atomic_cmpxchg_fallible` | 引理 `cmpxchg_ambiguous`：交换成功时返回值可以等于表示缺页的全 1 |
| Arm 的 SPAN | 引理 `pan_breaks_user_access`：支持 PAN 时，从用户态返回后读用户内存一个字节也复制不了 |

### 这次在真实内核上复现的

都在没有改动的发布版内核（asterinas `2912c5390`）上触发。测试程序、启动脚本和原始输出见
[`asm-crash/`](../routes/asm-crash/README.md)（x86）和 [`asm-crash/xarch/`](../routes/asm-crash/xarch/README.md)（其他架构）。

x86 上是用户态能从外面打进来的崩溃，不是规约里才有的：

| 触发方式 | 现象 |
| --- | --- |
| `clone` 带非法 TLS 基址（`clone.rs:709`） | 写 `FS.base` 的汇编收到不规范地址，#GP，内核 panic |
| `rt_sigreturn` 带坏掉的浮点状态（`rt_sigreturn.rs:49`） | `xrstor` 恢复用户给的 FXSAVE 区，格式非法时 #GP，内核 panic |

RISC-V、Arm、LoongArch 上又复现了五个。其中三个无特权用户就能触发，另两个要特定硬件才出现：

| 架构 / 场景 | 现象 | 前提 |
| --- | --- | --- |
| riscv64，`FUTEX_WAKE_OP OR 0` 作用于值为 `0xffffffff` 的字 | `atomic_cmpxchg_fallible` 返回符号扩展的全 1，与缺页哨兵混淆，内核无限重试挂死 | 无特权用户 |
| aarch64，经高半区别名访问 `munmap` 后的页 | `munmap` 后别名仍读出旧数据（释放后使用） | 无特权用户 |
| loongarch64，读信号上下文的零寄存器槽 | 槽内含内核栈指针（信息泄露） | 无特权用户 |
| riscv64，只支持 Sv39 的 CPU 上启动 | 早期读设备树缺页而 `stvec` 未设，启动即挂死 | Sv39-only 硬件 |
| aarch64，支持 PAN 的 CPU 上启动 | 内核无法访问用户内存，到不了用户态 | 支持 PAN 的硬件 |

其余旧缺陷见[三层规约](asm-spec-catalog.md)，各处的注意里也写了。
