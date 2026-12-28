# OSTD 汇编的三层规约

本文原先只统计了 108 处，漏掉了 `macro_rules!` 宏体里的 15 处；2026-12-27 补齐后按 123 处重算。

[汇编的规约](asm-spec.md)从原则上讨论了能否给 OSTD 的汇编写出规约，
[任务切换的规约](switch-spec.md)实际写了一处。本文把 asterinas `2912c5390` 中
OSTD 自己的 123 处汇编写了一遍：每处给出 Rust 一侧、编译器约定、机器码一侧
三层规约，列出依赖的全局不变量和环境模型，并记下写规约时发现的问题。

规约本身在 [`routes/asm-spec/specs/`](../routes/asm-spec/specs/)，每处一条 JSON
记录，格式见 [`spec-lang.md`](../routes/asm-spec/specs/spec-lang.md)。本文是它们
的汇总。

## 结论

1. **123 处都写出了三层规约，没有一处写不出来。** 122 处标为“读完了汇编和直接
   调用者”，1 处（x86 VMX 的 `context_switch.S`）没有读完 EPT 的构造，标为部分
   完成。这些规约都是文字和记号，除 RISC-V 任务切换的 Rust 一侧外都没有机器检查。
2. **机器码一层真正需要高阶逻辑的只有 15 处。** 它们是进出用户态和虚拟机 7 处、
   任务切换 4 处、陷入向量 2 处、页表根切换 1 处、启动 1 处。asm-spec 把 56 处都
   归为高阶一类；逐处写下来，其余 41 处用一阶逻辑或分离逻辑就够了。但其中 12 处
   可能失败的用户内存访问之所以只需分离逻辑，是因为把陷入处理程序的规约当作了
   一条“缺页规则”公理，那条公理本身是高阶的。
3. **规约离不开全局不变量，一共用到 48 条。** 最常用的是“活动页表以相同方式映射
   内核”（50 处）、“`IrqOff` 令牌与硬件中断使能位一致”（44 处）、“CPU-local 基址
   寄存器指向本 CPU”（36 处）、“陷入入口寄存器指向 OSTD 的入口”（23 处）。
   这些不变量没有一条在 OSTD 源码中写成可检查的形式。
4. **写规约时发现了 19 个缺陷和 3 处 `asm!` 声明与实际不符。** 其中 11 个缺陷是
   附录 A 没有的新发现（1 个上游已有 issue），11 个都对照源码核对过代码。复核时
   撤回了初稿的一个缺陷，新发现一个，并把一条假设改判为缺陷，见[复核](#复核)。
   能从 safe 代码触发 UB 的只有一个，即 x86 MMIO 在类型大小不受支持时执行
   `unreachable_unchecked`（[asterinas#3894](https://github.com/asterinas/asterinas/issues/3894)，
   未修）。
5. **还有 148 条“依赖源码没有写出的假设”和 21 条“缺少规范或模型，写不出”。**
   前者多是对固件、引导程序、硬件特性的假设；后者集中在 LoongArch（没有形式化
   模型，手册不全）和 Arm 的屏障语义。

## 做法

- **格式。** 每处一条记录，字段包括 Rust 一侧的签名、消耗和产生的 ghost 资源、
  前置和后置条件、副作用；逐项核对的编译器约定；机器码一层的规约；全局不变量；
  环境模型；机器码一层最少需要的逻辑；发现的问题和完成程度。全局不变量单独成表，
  每条写明陈述、由谁保持、谁依赖它。
- **分工。** 最初的 108 处中，RISC-V 任务切换由我们按 switch-spec 填写，作为示范。其余 107 处按
  类分成五组，交给五个子代理并行写：简单类和 FPU（30 处）、MMIO/VMX/TLB/DMA
  （31 处）、启动（10 处）、进出用户态和虚拟机（7 处）、其余高阶类（29 处）。
  每个子代理读完自己负责的汇编和直接调用者，复核附录 A 的旧结论。
  宏体里的 15 处是后来由另一个子代理补写的，没有经过交叉审阅。
- **校验。** [`check_specs.py`](../routes/asm-spec/check_specs.py) 检查每条记录的
  字段和取值、每个不变量名都有定义、123 处恰好各出现一次，结果为 0 个问题。
  [`summarize_specs.py`](../routes/asm-spec/summarize_specs.py) 生成
  [`results/asm-spec-summary.jsonl`](../results/asm-spec-summary.jsonl)。
- **复核。** 写完后做了一轮机械检查和一轮交叉审阅，见[复核](#复核)。

## 每类需要什么逻辑

| 类 | 处数 | 无 | 一阶 | 分离逻辑 | 高阶 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 数据 | 5 | 5 | | | |
| 值 | 10 | | 10 | | |
| 设备 | 39 | | 30 | 9 | |
| 内存模型 | 13 | | | 13 | |
| 高阶 | 56 | | 19 | 22 | 15 |
| 合计 | 123 | 5 | 59 | 44 | 15 |

高阶一类内部：

| 子类 | 处数 | 机器码一层的逻辑 |
| --- | ---: | --- |
| 进出用户态和虚拟机 | 7 | 全部高阶：要对任意用户或客户机代码成立（鲁棒安全性） |
| 任务切换 | 4 | 全部高阶：保存的上下文是代码指针加栈 |
| 陷入向量 | 3 | 2 处高阶（写入的地址必须满足陷入入口的规约），1 处一阶（清 `sscratch`） |
| 页表根切换 | 1 | 高阶：换页表后断言的含义随地址空间改变 |
| 启动 | 10 | 7 处分离逻辑，2 处一阶，1 处高阶（LoongArch 启动文件里含 TLB 重填处理程序） |
| 可能失败的用户内存访问 | 12 | 分离逻辑，前提是把陷入处理程序的缺页行为当作公理 |
| CPU-local | 14 | 一阶 |
| 开关中断 | 5 | 2 处一阶，3 处分离逻辑 |

进出用户态的规约统一用了一条用户代码公理 `RobustU`：不论用户代码执行什么，
离开用户态的唯一途径是陷入到陷入入口，期间只能改变用户寄存器和用户内存。这对应
Cerise 的基本定理和 VMSL 对未知虚拟机的鲁棒安全性。在指令集模型里证明这条公理，
是进出用户态这一类的前提。

## 全局不变量

48 条，12 条共用、36 条由各组新增。共用的 12 条在
[`invariants.jsonl`](../routes/asm-spec/specs/invariants.jsonl)，按用到的处数：

| 不变量 | 内容 | 处数 |
| --- | --- | ---: |
| `INV-KERNEL-MAP` | 任何活动页表都以相同方式映射内核代码、数据、内核栈和 CPU-local 区域 | 50 |
| `INV-IRQ-TOKEN` | `IrqOff` 令牌存在当且仅当硬件中断使能位为关 | 44 |
| `INV-CPU-LOCAL-BASE` | 执行内核 Rust 代码时，CPU-local 基址寄存器指向本 CPU 的区域 | 36 |
| `INV-TRAP-VECTOR` | 陷入入口寄存器指向 OSTD 的陷入入口 | 23 |
| `INV-FPU-OWNER` | 浮点寄存器状态属于当前任务，内核其他代码不用浮点 | 16 |
| `INV-EXCEPTION-TABLE` | 每条可能缺页的访问指令都有异常表项，陷入处理程序会查表 | 16 |

新增的不变量里，有几条源码目前并不满足：

- `INV-PODONCE-SIZE`：`PodOnce` 类型的大小属于 {1, 2, 4, 8}。
- `INV-RISCV-PAGING-MODE`：启动时选定的分页模式与 Rust 一侧的页表层数一致。
- `INV-ARM-PAN-CLEAR`：内核访问用户内存时 PAN 为 0。

共用的 `INV-CPU-LOCAL-BASE` 在 x86 上也不成立：`GsBase::save`/`load` 在 Rust 中
用 `wrgsbase` 写 GS 基址（`cpu/context/mod.rs:155-177`），两次 `swapgs` 之间 GS
基址是用户值。复核后这条不变量改为排除这个窗口。

另有一条 `INV-X86-NO-IST-WINDOW` 是纯粹的环境假设：x86 的几个窗口内不发生 NMI
和机器检查。没有代码维护它。窗口有三类：陷入入口从用户态进入、执行 `swapgs`
之前（`trap.S:67-78`）；系统调用入口和出口 `rsp` 指向 `TrapFrame` 内部的时候
（`syscall.S:90-132`、`146-190`），此时 NMI 压栈会改写保存的寄存器；上面
`GsBase` 的两次 `swapgs` 之间。

## 发现的问题

### 缺陷

按根因合并后共 19 个，“新”指附录 A 没有记录。“已核对”指我们对照源码确认了
所述代码确实如此；后果大多是读代码推断的，没有运行验证。

初稿里还有一条“i386 setup 调用 Rust 时栈只有 8 字节对齐，违反 LLVM 的 16 字节
假设”。复核时发现 setup 的目标是 `i386-unknown-none`，LLVM 对这个目标只假设
4 字节栈对齐，这一条不成立，已撤回，改记为没有写出的假设。复核时另发现一个新
缺陷（x86 `jmp halt`），并把 EFI 启动时 `boot_params` 可能在 4 GiB 以上一条从
假设改判为缺陷，所以总数是 17。之后对照 Rust Reference 时又发现一个（x86 陷入
向量表没有对齐，见[Rust Reference 对汇编的要求](asm-reference.md)），补写 15 处时发现一个
（RISC-V 的 H 扩展 CSR 宏），共 19 个。

| 缺陷 | 位置 | 后果 | 来源 | 核对 |
| --- | --- | --- | --- | --- |
| `PodOnce` 是 safe trait，x86 的 `read_once`/`write_once` 在大小不受支持时执行 `unreachable_unchecked`，`IoMem` 一侧只查范围和对齐 | `arch/x86/io/io_mem.rs:55,103`，`io/io_mem/mod.rs:285` | safe 代码可触发 UB | 新，上游已有 [#3894](https://github.com/asterinas/asterinas/issues/3894) | 已核对 |
| RISC-V `trap.S` 从内核态陷入返回时恢复旧的 `gp`；处理程序睡眠后任务若迁移，`gp` 指向原 CPU | `arch/riscv/trap/trap.S:152` | 访问别的 CPU 的 CPU-local 数据；kernel 调度器目前总回到原 CPU，所以不触发 | 附录 A | 已核对 |
| 同上，Arm 的 `tpidr_el1`、LoongArch 的 `r21` | `arm/trap/trap.S:69-70`，`loongarch/trap/trap.S:161` | 两者目前只支持单 CPU，不触发 | 附录 A | |
| RISC-V `atomic_cmpxchg_fallible` 返回符号扩展的旧值 | `arch/riscv/mm/atomic_cmpxchg_fallible.S:27` | 内存当前值为 `0xffffffff` 时，不论比较交换是否成功都报告缺页；成功时内存已被改写 | 附录 A | 已核对 |
| Arm 启动时 `SCTLR_EL1.SPAN = 0` | `arch/arm/boot/bsp_boot.S:109` | 在支持 PAN 的 CPU 上，内核访问用户内存全部出错 | 附录 A | 已核对 |
| RISC-V 启动时 Sv48 失败就静默退回 Sv39，Rust 一侧固定为 4 级、切换页表时固定写 Sv48 | `arch/riscv/boot/bsp_boot.S:103-126`，`arch/riscv/mm/mod.rs:31,170` | 只支持 Sv39 的硬件上启动早期就挂起：读设备树时缺页，而此时 `stvec` 尚未设置 | 新 | 已核对 |
| Arm 取异常类别时没有截到 6 位 | `arch/arm/cpu/context.rs:155` | 高 32 位（ISS2）非零时数据中止被当成未知异常；ISS2 只在软件启用的新特性下出现，目前是潜在缺陷 | 新 | 已核对 |
| LoongArch 把内核栈指针存进 `UserContext.general.zero`，kernel 的信号代码把它原样写进用户栈上的 sigcontext | `arch/loongarch/trap/trap.S:128`，`kernel/core/src/arch/loongarch/cpu.rs:94`，`kernel/src/process/signal/mod.rs:368` | 内核栈地址泄露给用户程序 | 新 | 已核对 |
| LoongArch 写 CRMD 时 DATF/DATM 为 0 | `arch/loongarch/boot/bsp_boot.S:83` | TLB 重填时以不可缓存方式读页表，可能看不到缓存中的新页表项；后果按手册推断 | 新 | 已核对代码 |
| Multiboot v1 头不要求内存信息，Rust 一侧读信息结构时从不检查 flags | `arch/x86/boot/multiboot/mod.rs:75` | 字段无定义时把垃圾当物理地址；GRUB 和 QEMU 实际都会填 | 新 | 已核对 |
| x86 BSP 启动在 32 位、未开分页时 `jmp halt`，而 `halt` 链接在高半区 `0xffffffff80000000` 之上 | `arch/x86/boot/bsp_boot.S:119`，`arch/x86/boot/ld.template:18,98` | 地址回绕到物理 `0x80000000` 附近，跳到未定义的位置；只在引导魔数不符的出错路径上执行 | 新（复核时发现） | 已核对 |
| EFI setup 用 `AnyPages` 分配 `boot_params`，头部还声明了 `XLF_CAN_BE_LOADED_ABOVE_4G`，而内核入口只恒等映射低 4 GiB 就解引用它 | `setup/src/x86/amd64_efi/efi.rs:49`，`header.S:54-56`，`arch/x86/boot/bsp_boot.S:193-230`，`arch/x86/boot/linux_boot/mod.rs:225` | 固件把它分配到 4 GiB 以上时，在没有 IDT 的情况下缺页，三重故障；是否触发取决于固件 | 新（复核时由假设改判） | 已核对代码 |
| x86 `trap.S` 的 `trap_handler_table` 前没有对齐指令，Rust 一侧声明为 `static [usize; 256]` 并取引用 | `arch/x86/trap/trap.S:48-55`，`arch/x86/trap/idt.rs:21-22,43` | `.rodata` 对齐为 1（用固定 rustc 编译确认），可能不对齐，按 `undefined.extern-static` 是 UB；x86 允许非对齐访问，实际不出错 | 新（对照 Reference 时发现） | 已核对代码 |
| RISC-V 的 CSR 宏以“都由 H 扩展定义”为由提供 safe 的 `read`，但 `vstimecmp` 属于 Sstc 扩展，`vstimecmph`、`htimedeltah`、`henvcfgh` 只在 RV32 存在 | `arch/riscv/vm/csr.rs:79-111`，`arch/riscv/vm/guest_mode.rs:14-19`，`arch/riscv/vm/timer.rs:10-22` | 有 H 而没有 Sstc（或固件没有打开它）的机器上，`read_timer_cmp`/`write_timer_cmp` 触发非法指令异常；目前没有调用者 | 新（补写时发现） | 已核对 |
| bzImage 跳进内核的 `asm!` 先写 `rsi`/`esi` 再读输入操作数 | `amd64_efi/mod.rs:20`，`legacy_i386/mod.rs:49` | 寄存器分配不巧时跳错地址 | 附录 A | |
| bzImage 头部长度字段多 1 | `libs/linux-bzimage/setup/src/x86/header.S:28` | 基本无害 | 附录 A | |
| LoongArch 内核态陷入帧 280 字节，调用 Rust 时栈不按 16 字节对齐 | `arch/loongarch/trap/trap.S:28` | 违反 psABI | 附录 A | |
| Arm DMA 同步循环后没有 `dsb` | `arch/arm/mm/mod.rs:165` | 返回时缓存维护可能尚未完成 | 附录 A | |
| Arm `dc ivac`、RISC-V `cbo.inval` 对不完整的首尾缓存行做失效 | `arch/arm/mm/mod.rs:160`，`arch/riscv/mm/mod.rs:152` | 丢弃同一行里范围外未写回的数据；RISC-V 一侧是新发现 | 附录 A（Arm）、新（RISC-V） | 已核对 RISC-V |

另有一处只影响性能：LoongArch 按地址刷新 TLB 时用了 `invtlb 0`，实际清空整个
TLB（附录 A 已记录）。

### `asm!` 声明与实际不符

| 位置 | 问题 | 来源 |
| --- | --- | --- |
| `arch/x86/irq/ops.rs:36` | `sti; hlt` 标了 `nomem`，而开中断后中断处理程序会访问内存 | 附录 A，已核对 |
| `arch/x86/cpu/context/mod.rs:820` | `fninit` 改动 x87 寄存器却没有声明 clobber，违反 `asm.rules.x86-x87`，按 Reference 是 UB；内核用软浮点，实际不会被误编译（见 [Rust Reference 对汇编的要求](asm-reference.md)） | 附录 A |
| `arch/riscv/mm/util.rs:28` | 声明返回 `u64` 的旧值，实际返回符号扩展值 | 与上面 cmpxchg 缺陷同源 |

其余各处的 `options` 都核对过：标了 `nomem`、`nostack`、`preserves_flags`、
`readonly` 的地方都属实；TLB、缓存维护和 VMX 指令都没有标 `nomem` 或
`preserves_flags`，这是对的。

### 没有写出的假设（摘要）

148 条，分布在 92 处（最初的 108 处中有 133 条，分布在 78 处）。较重要的：

- **x86 没有为任何异常配 IST。** 系统调用入口在换栈之前、`sysretq` 之前都有
  窗口，此时发生 NMI 会往用户给出的地址压栈（附录 A 已记录）；复核又找到两类
  窗口，见上节的 `INV-X86-NO-IST-WINDOW`。进出用户态的鲁棒安全性只能在这些窗口内
  没有 NMI 的假设下成立。
- **进入用户态时上下文里的特权位必须正确**（RISC-V 的 SPP/SIE、Arm 的
  `spsr.M`、LoongArch 的 PPLV）。目前靠私有字段和受限的 setter 保证，只有 x86 把它
  写进了 Safety 注释。
- **固件已打开相应特性**（RISC-V 的 SSEED、STCE，Arm 的 `ICC_SRE_EL2`），代码只查
  设备树。
- **`sysenter` 被挡住依赖复位值**：OSTD 从不写宿主的 `IA32_SYSENTER_CS`，它不为 0 时
  用户的 `sysenter` 会以内核特权级跳到固件留下的入口。
- **RISC-V 的 LR/SC 保留在陷入后可能仍有效**：`cmpxchg` 缺页重试的正确性靠切换任务时
  必然执行的另一条 `sc`；Linux 在返回路径上专门执行一条。
- **TDX 唤醒 AP 时把序号当作 APIC ID**，不对应时 BSP 会 panic。
- **启动交接**：RISC-V 发布启动数据后没有 fence，可见性全靠 SBI 实现；
  Arm 启动页表把 0–512 GiB 全部映射成普通内存，包括 MMIO。
- **DMA 的 FromDevice 方向交给设备前不清理缓存**，CPU 的脏行若在 DMA 期间被逐出，
  会覆盖设备写入的数据。
- **VMX 进出不切换浮点寄存器**，客户机会改写宿主用户任务的浮点状态，是否保存靠
  kernel 注入的钩子，默认是空实现。

### 写不出的（缺少规范或模型）

21 条，分布在 19 处。主要是：LoongArch 没有形式化模型，`invtlb` 的访存顺序、
重填处理程序遇到大页的行为、入口时 PC 是否为物理地址都查不到明确规定；Arm 读
`ICC_IAR1_EL1` 之后要不要 `dsb`、写 `ICC_EOIR1_EL1` 之后要不要 `isb`；x86
fast-string 模式下 `rep movsb` 缺页时，计数之后的字节是否可能已经写入。

## 复核

从这里到“存疑的处理”之前，说的都是对最初 108 处做的检查和审阅。

**引用检查。** [`check_citations.py`](../routes/asm-spec/check_citations.py)
取出记录里所有 `路径:行号` 形式的引用，在 asterinas `2912c5390` 上检查文件存在、
行号不超出文件长度。初稿有 325 处引用，9 处超出范围：g4 组 `gdt.rs` 的 8 处行号
都多了 200，g3 组一处把 EFI 入口写成了 `x86/mod.rs:322`（应为
`setup/src/x86/mod.rs:35-39`）。另有 54 处只写了文件名、在仓库里不唯一，脚本
标为“有歧义”，没有逐一消歧。这个检查只能发现行号越界，发现不了行号在范围内但
指错了行。

**交叉审阅。** 五组记录各交给一个没有参与该组写作的子代理，要求逐处对照源码和
手册检查，每处给出结论，问题按“错误”“存疑”“细节”分级，并附证据和修改建议。
审阅结果在 [`routes/asm-spec/review/`](../routes/asm-spec/review/)。

| 组 | 处数 | 错误 | 存疑 | 细节 |
| --- | ---: | ---: | ---: | ---: |
| 简单类和 FPU | 30 | 2 | 3 | 10 |
| MMIO/VMX/TLB/DMA | 31 | 10 | 2 | 25 |
| 启动 | 10 | 8 | 3 | 7 |
| 进出用户态和虚拟机 | 7 | 11 | 4 | 9 |
| 其余高阶类 | 29 | 8 | 5 | 16 |
| 合计 | 107 | 39 | 17 | 67 |

错误主要有这几种：

- **指令语义写错。** VMX 指令失败时 VMfailInvalid 置的是 CF，不是 ZF；`mov` 读写
  控制寄存器后标志位未定义，记录却说可以标 `preserves_flags`；x86 的 cmpxchg
  没有重试循环，记录写了有。
- **不变量写得过强。** `INV-CPU-LOCAL-BASE` 在 x86 上被 `GsBase` 打破；
  `INV-X86-NO-IST-WINDOW` 漏了两类窗口；`INV-VMCS-HOST-STATE` 没写由
  `Vmcs::load` 保持。
- **问题描述不准。** cmpxchg 的后果写窄了；RISC-V 退回 Sv39 的后果是早期挂起，
  不是静默运行；Arm ESR 是潜在缺陷；Arm 和 LoongArch 在这个提交里只支持单 CPU，
  “远端 TLB 刷新缺 `dsb`”描述的是目前不存在的路径，已从“写不出”改为“将来支持
  多核时要加 `dsb ishst`”的假设。
- **我们自己的核对出错。** i386 栈对齐一条，我们曾按 x86 的 data layout 认定为
  缺陷，审阅指出目标是 `i386-unknown-none`，我们查了目标描述后撤回。
- **事实和引用。** 例如 x86 异常表的引用应为 `ld.template:108-112`；Arm `vbar`
  的记录误称附录 A 列过它；修复建议 `in("esi")` 在 64 位下编译不过。

审阅还找出一个新缺陷（x86 `jmp halt`），我们核对了 `bsp_boot.S` 和链接脚本后
加入缺陷表。39 个错误全部改进了记录；67 条细节采纳 48 条（行号、路径和事实
措辞），跳过 19 条要求加内容或只关乎风格的；17 条存疑中 16 条写进对应记录的
`notes`（不变量写在陈述末尾），标为“审阅存疑”，ESR 一条直接改写。修改后
`check_specs.py` 仍为 0 个问题；引用增加到 353 处，没有越界，有歧义的 62 处。

**存疑的处理。** 17 条存疑后来逐条对照源码和手册处理过，记录里的“审阅存疑”换成了
“存疑已定”加结论和依据，不变量则直接改写陈述；审阅文件中对应的条目加了
`resolution` 字段。16 条得到了结论，其中 14 条审阅意见成立，1 条前提成立但后果说错
（TDX 唤醒 AP），1 条不影响规约（VMX 窗口里的 NMI，处理程序不会返回）。
ExitBootServices 之后的中断状态只定了一半：EDK2 会关中断，UEFI 规范没有读到。另有几处证据没有拿到，都写在记录里：
AMD 手册对 `sysenter` 的规定、各平台固件是否清零 Arm 的 `TCR2_EL1`、x86 fast-string
缺页时后续字节是否已写。处理中新增了 4 条没有写出的假设。补写 15 处并处理存疑之后，
引用共 398 处，没有越界，有歧义的 63 处。

改判有一处值得说明：EFI 启动时 `boot_params` 可能在 4 GiB 以上，初稿记为没有
写出的假设。审阅指出 setup 自己用 `AnyPages` 分配它，头部还声明可以放在 4 GiB
以上，而内核入口只映射低 4 GiB，于是改判为缺陷。我们核对了这几处代码。

## 格式的不足

子代理反馈的问题，下一版格式应当解决：

- **同一根因在多条记录里重复。** 例如 PAN 问题出现在 5 条记录里，格式没有记录
  之间互相引用的办法。
- **公理没有位置。** 用户代码公理 `RobustU`、陷入处理程序的缺页规则被每条记录
  各写一遍。应当像不变量一样单独成表。
- **一个汇编文件对应多个 Rust 入口时**（x86 启动有四个协议入口），签名只能塞进
  一个字符串；同一函数里的几段 `asm!` 只能共用一份 Rust 规约。
- **问题种类缺一个“只影响性能”。**
- **资源记法不够**：VMX 状态机、EPT 的 TLB、DMA 缓冲区归属、GIC 的中断确认都
  用了自造的令牌名。

## 局限

- 最初 108 处中的 107 处规约由子代理读代码写成，经过一轮另一个子代理的审阅；我们自己只核对了
  缺陷表和部分审阅意见。审阅一轮就找出 39 个错误，可见初稿的错误率不低，第二轮
  审阅很可能还会找出问题。后来补写的 15 处没有经过审阅。
- 除 RISC-V 任务切换的 Rust 一侧外，没有一条规约经过机器检查。机器码一层的
  三元组只是记号，没有对应的指令集模型。
- 只覆盖 OSTD 自己的 `asm!` 和 `global_asm!`。外部 crate（`x86_64`、`riscv` 等）
  里被 OSTD 调用的汇编封装没有写，其中包括 x86 的开关中断、写 CR3 和 RISC-V 的
  TLB 刷新这些重要操作。
- “处”按源码中的 `asm!`/`global_asm!` 计；宏体里的一处可能展开成多份，只算一处，
  例如 x86 `cpu/local.rs` 的整数宏为十种类型各展开一次。

## 下一步

1. 把问题表中的新缺陷整理成报告，决定是否提交上游（由团队决定）。
2. 改进格式：公理表、记录间引用、多入口签名。
3. 挑一类做机器检查：进出用户态在 MachCSL 里先证明 `RobustU`。

已完成的：外部 crate 中的汇编封装已补规约（121 种操作，97 种有转写证明，见
[每处汇编的规约](asm-verus.md)）；x86 开关中断一类已接到 vostd 的关中断守卫上（见
[`asm-vostd/`](../routes/asm-vostd/README.md)），x86 的任务切换已接到真实的 `processor.rs` 和 `scheduler/mod.rs` 上（见
[`asm-vostd/switch/`](../routes/asm-vostd/switch/README.md)），其余值和设备两类还没有接。

## 版本与复现

| 对象 | 版本 |
| --- | --- |
| Asterinas | `2912c5390` |
| 站点清单 | [`results/asm-classes.jsonl`](../results/asm-classes.jsonl) 中 `kind` 为 `asm` 的 123 行 |

```bash
cd routes/asm-spec
python3 classify.py ../../results/asm-inv-ostd.jsonl ../../results/asm-sites.jsonl > ../../results/asm-classes.jsonl
python3 check_specs.py                         # 0 problems
python3 check_citations.py ~/routes/asterinas  # 0 out of range
python3 summarize_specs.py > ../../results/asm-spec-summary.jsonl
```
