# OSTD 全部汇编的规约

[汇编的规约](asm-spec.md)从原则上讨论了能否给 OSTD 的汇编写出规约，
[任务切换的规约](switch-spec.md)实际写了一处。本文把 asterinas `2912c5390` 中
OSTD 自己的 108 处汇编全部写了一遍：每处给出 Rust 一侧、编译器约定、机器码一侧
三层规约，列出依赖的全局不变量和环境模型，并记下写规约时发现的问题。

规约本身在 [`routes/asm-spec/specs/`](../routes/asm-spec/specs/)，每处一条 JSON
记录，格式见 [`spec-lang.md`](../routes/asm-spec/specs/spec-lang.md)。本文是它们
的汇总。

## 结论

1. **108 处都写出了三层规约，没有一处写不出来。** 107 处标为“读完了汇编和直接
   调用者”，1 处（x86 VMX 的 `context_switch.S`）没有读完 EPT 的构造，标为部分
   完成。这些规约都是文字和记号，除 RISC-V 任务切换的 Rust 一侧外都没有机器检查。
2. **机器码一层真正需要高阶逻辑的只有 15 处。** 它们是进出用户态和虚拟机 7 处、
   任务切换 4 处、陷入向量 2 处、页表根切换 1 处、启动 1 处。asm-spec 把 47 处都
   归为高阶一类；逐处写下来，其余 32 处用一阶逻辑或分离逻辑就够了。但其中 12 处
   可能失败的用户内存访问之所以只需分离逻辑，是因为把陷入处理程序的规约当作了
   一条“缺页规则”公理，那条公理本身是高阶的。
3. **规约离不开全局不变量，一共用到 48 条。** 最常用的是“活动页表以相同方式映射
   内核”（48 处）、“`IrqOff` 令牌与硬件中断使能位一致”（44 处）、“CPU-local 基址
   寄存器指向本 CPU”（27 处）、“陷入入口寄存器指向 OSTD 的入口”（23 处）。
   这些不变量没有一条在 OSTD 源码中写成可检查的形式。
4. **写规约时发现了 16 个缺陷和 3 处 `asm!` 声明与实际不符。** 其中 8 个缺陷是
   附录 A 没有的新发现（1 个上游已有 issue），我们对照源码核对了其中 4 个
   （LoongArch 泄露内核栈地址一条只核对了一半）。
   能从 safe 代码触发 UB 的只有一个，即 x86 MMIO 在类型大小不受支持时执行
   `unreachable_unchecked`（[asterinas#3894](https://github.com/asterinas/asterinas/issues/3894)，
   未修）。
5. **还有 125 条“依赖源码没有写出的假设”和 25 条“缺少规范或模型，写不出”。**
   前者多是对固件、引导程序、硬件特性的假设；后者集中在 LoongArch（没有形式化
   模型，手册不全）和 Arm 的屏障语义。

## 做法

- **格式。** 每处一条记录，字段包括 Rust 一侧的签名、消耗和产生的 ghost 资源、
  前置和后置条件、副作用；逐项核对的编译器约定；机器码一层的规约；全局不变量；
  环境模型；机器码一层最少需要的逻辑；发现的问题和完成程度。全局不变量单独成表，
  每条写明陈述、由谁保持、谁依赖它。
- **分工。** RISC-V 任务切换由我们按 switch-spec 填写，作为示范。其余 107 处按
  类分成五组，交给五个子代理并行写：简单类和 FPU（30 处）、MMIO/VMX/TLB/DMA
  （31 处）、启动（10 处）、进出用户态和虚拟机（7 处）、其余高阶类（29 处）。
  每个子代理读完自己负责的汇编和直接调用者，复核附录 A 的旧结论。
- **校验。** [`check_specs.py`](../routes/asm-spec/check_specs.py) 检查每条记录的
  字段和取值、每个不变量名都有定义、108 处恰好各出现一次，结果为 0 个问题。
  [`summarize_specs.py`](../routes/asm-spec/summarize_specs.py) 生成
  [`results/asm-spec-summary.jsonl`](../results/asm-spec-summary.jsonl)。
- **复核。** 我们抽查了三条记录的内容（RISC-V `trap.S`、RISC-V `seed` 读取、
  Arm 按范围刷新 TLB），并对照源码核对了下表中标“已核对”的缺陷。其余内容出自
  子代理的阅读，没有逐条复核。

## 每类需要什么逻辑

| 类 | 处数 | 无 | 一阶 | 分离逻辑 | 高阶 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 数据 | 5 | 5 | | | |
| 值 | 10 | | 10 | | |
| 设备 | 33 | | 25 | 8 | |
| 内存模型 | 13 | | | 13 | |
| 高阶 | 47 | | 10 | 22 | 15 |
| 合计 | 108 | 5 | 45 | 43 | 15 |

高阶一类内部：

| 子类 | 处数 | 机器码一层的逻辑 |
| --- | ---: | --- |
| 进出用户态和虚拟机 | 7 | 全部高阶：要对任意用户或客户机代码成立（鲁棒安全性） |
| 任务切换 | 4 | 全部高阶：保存的上下文是代码指针加栈 |
| 陷入向量 | 3 | 2 处高阶（写入的地址必须满足陷入入口的规约），1 处一阶（清 `sscratch`） |
| 页表根切换 | 1 | 高阶：换页表后断言的含义随地址空间改变 |
| 启动 | 10 | 7 处分离逻辑，2 处一阶，1 处高阶（LoongArch 启动文件里含 TLB 重填处理程序） |
| 可能失败的用户内存访问 | 12 | 分离逻辑，前提是把陷入处理程序的缺页行为当作公理 |
| CPU-local | 5 | 一阶 |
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
| `INV-KERNEL-MAP` | 任何活动页表都以相同方式映射内核代码、数据、内核栈和 CPU-local 区域 | 48 |
| `INV-IRQ-TOKEN` | `IrqOff` 令牌存在当且仅当硬件中断使能位为关 | 44 |
| `INV-CPU-LOCAL-BASE` | 执行内核 Rust 代码时，CPU-local 基址寄存器指向本 CPU 的区域 | 27 |
| `INV-TRAP-VECTOR` | 陷入入口寄存器指向 OSTD 的陷入入口 | 23 |
| `INV-FPU-OWNER` | 浮点寄存器状态属于当前任务，内核其他代码不用浮点 | 16 |
| `INV-EXCEPTION-TABLE` | 每条可能缺页的访问指令都有异常表项，陷入处理程序会查表 | 16 |

新增的不变量里，有几条源码目前并不满足：

- `INV-PODONCE-SIZE`：`PodOnce` 类型的大小属于 {1, 2, 4, 8}。
- `INV-RISCV-PAGING-MODE`：启动时选定的分页模式与 Rust 一侧的页表层数一致。
- `INV-ARM-PAN-CLEAR`：内核访问用户内存时 PAN 为 0。

另有一条 `INV-X86-NO-IST-WINDOW` 是纯粹的环境假设：x86 进入和退出系统调用时的
换栈窗口内不发生 NMI 和机器检查。没有代码维护它。

## 发现的问题

### 缺陷

按根因合并后共 16 个，“新”指附录 A 没有记录。“已核对”指我们对照源码确认了
所述代码确实如此；后果大多是读代码推断的，没有运行验证。

| 缺陷 | 位置 | 后果 | 来源 | 核对 |
| --- | --- | --- | --- | --- |
| `PodOnce` 是 safe trait，x86 的 `read_once`/`write_once` 在大小不受支持时执行 `unreachable_unchecked`，`IoMem` 一侧只查范围和对齐 | `arch/x86/io/io_mem.rs:55,103`，`io/io_mem/mod.rs:285` | safe 代码可触发 UB | 新，上游已有 [#3894](https://github.com/asterinas/asterinas/issues/3894) | 已核对 |
| RISC-V `trap.S` 从内核态陷入返回时恢复旧的 `gp`；处理程序睡眠后任务若迁移，`gp` 指向原 CPU | `arch/riscv/trap/trap.S:152` | 访问别的 CPU 的 CPU-local 数据；kernel 调度器目前总回到原 CPU，所以不触发 | 附录 A | 已核对 |
| 同上，Arm 的 `tpidr_el1`、LoongArch 的 `r21` | `arm/trap/trap.S:69-70`，`loongarch/trap/trap.S:161` | 两者目前只支持单 CPU，不触发 | 附录 A | |
| RISC-V `atomic_cmpxchg_fallible` 返回符号扩展的旧值 | `arch/riscv/mm/atomic_cmpxchg_fallible.S:27` | 旧值为 `0xffffffff` 时把成功报告成缺页 | 附录 A | 已核对 |
| Arm 启动时 `SCTLR_EL1.SPAN = 0` | `arch/arm/boot/bsp_boot.S:109` | 在支持 PAN 的 CPU 上，内核访问用户内存全部出错 | 附录 A | 已核对 |
| RISC-V 启动时 Sv48 失败就静默退回 Sv39，Rust 一侧固定为 4 级、切换页表时固定写 Sv48 | `arch/riscv/boot/bsp_boot.S:103-126`，`arch/riscv/mm/mod.rs:31,170` | 只支持 Sv39 的硬件上状态与 Rust 的假设不一致 | 新 | 已核对 |
| Arm 取异常类别时没有截到 6 位 | `arch/arm/cpu/context.rs:155` | 高 32 位非零（新扩展）时数据中止被当成未知异常 | 新 | 已核对 |
| LoongArch 把内核栈指针存进 `UserContext.general.zero`，kernel 的信号代码把它原样写进用户栈上的 sigcontext | `arch/loongarch/trap/trap.S:128`，`kernel/core/src/arch/loongarch/cpu.rs:94` | 内核栈地址泄露给用户程序 | 新 | 已核对存入，未核对信号路径 |
| LoongArch 写 CRMD 时 DATF/DATM 为 0 | `arch/loongarch/boot/bsp_boot.S:83` | TLB 重填时以不可缓存方式读页表，可能看不到缓存中的新页表项；按手册推断 | 新 | |
| Multiboot v1 头不要求内存信息，Rust 一侧读信息结构时从不检查 flags | `arch/x86/boot/multiboot/mod.rs:75` | 字段无定义时把垃圾当物理地址；GRUB 和 QEMU 实际都会填 | 新 | |
| i386 setup 调用 Rust 时栈只有 8 字节对齐 | `libs/linux-bzimage/setup/src/x86/legacy_i386/setup.S:41-42,73-76` | 违反 LLVM 的 16 字节假设，无 SSE 时不出错 | 新 | |
| bzImage 跳进内核的 `asm!` 先写 `rsi`/`esi` 再读输入操作数 | `amd64_efi/mod.rs:20`，`legacy_i386/mod.rs:49` | 寄存器分配不巧时跳错地址 | 附录 A | |
| bzImage 头部长度字段多 1 | `libs/linux-bzimage/setup/src/x86/header.S:28` | 基本无害 | 附录 A | |
| LoongArch 内核态陷入帧 280 字节，调用 Rust 时栈不按 16 字节对齐 | `arch/loongarch/trap/trap.S:28` | 违反 psABI | 附录 A | |
| Arm DMA 同步循环后没有 `dsb` | `arch/arm/mm/mod.rs:165` | 返回时缓存维护可能尚未完成 | 附录 A | |
| Arm `dc ivac`、RISC-V `cbo.inval` 对不完整的首尾缓存行做失效 | `arch/arm/mm/mod.rs:160`，`arch/riscv/mm/mod.rs:152` | 丢弃同一行里范围外未写回的数据；RISC-V 一侧是新发现 | 附录 A（Arm）、新（RISC-V） | |

另有一处只影响性能：LoongArch 按地址刷新 TLB 时用了 `invtlb 0`，实际清空整个
TLB（附录 A 已记录）。

### `asm!` 声明与实际不符

| 位置 | 问题 | 来源 |
| --- | --- | --- |
| `arch/x86/irq/ops.rs:36` | `sti; hlt` 标了 `nomem`，而开中断后中断处理程序会访问内存 | 附录 A，已核对 |
| `arch/x86/cpu/context/mod.rs:820` | `fninit` 改动 x87 寄存器却没有声明 clobber，违反 `asm.rules.x86-x87`；内核用软浮点，无害 | 附录 A |
| `arch/riscv/mm/util.rs:28` | 声明返回 `u64` 的旧值，实际返回符号扩展值 | 与上面 cmpxchg 缺陷同源 |

其余各处的 `options` 都核对过：标了 `nomem`、`nostack`、`preserves_flags`、
`readonly` 的地方都属实；TLB、缓存维护和 VMX 指令都没有标 `nomem` 或
`preserves_flags`，这是对的。

### 没有写出的假设（摘要）

125 条，分布在 77 处。较重要的：

- **x86 没有为 NMI 和机器检查配 IST。** 系统调用入口在换栈之前、`sysretq` 之前
  都有一个窗口，此时发生 NMI 会往用户给出的地址压栈（附录 A 已记录）。进出用户态
  的鲁棒安全性只能在这个窗口内没有 NMI 的假设下成立。
- **进入用户态时上下文里的特权位必须正确**（RISC-V 的 SPP/SIE、Arm 的
  `spsr.M`、LoongArch 的 PPLV）。目前靠私有字段和受限的 setter 保证，只有 x86 把它
  写进了 Safety 注释。
- **固件已打开相应特性**（RISC-V 的 SSEED、STCE，Arm 的 `ICC_SRE_EL2`），代码只查
  设备树。
- **启动交接**：EFI setup 交给内核的 `boot_params` 可能在 4 GiB 以上，而内核此时
  只恒等映射了低 4 GiB；RISC-V 发布启动数据后没有 fence，可见性全靠 SBI 实现；
  Arm 启动页表把 0–512 GiB 全部映射成普通内存，包括 MMIO。
- **DMA 的 FromDevice 方向交给设备前不清理缓存**，CPU 的脏行若在 DMA 期间被逐出，
  会覆盖设备写入的数据。
- **VMX 进出不切换浮点寄存器**，客户机会改写宿主用户任务的浮点状态，是否保存靠
  kernel 注入的钩子，默认是空实现。

### 写不出的（缺少规范或模型）

25 条，分布在 23 处。主要是：LoongArch 没有形式化模型，`invtlb` 的访存顺序、
重填处理程序遇到大页的行为、入口时 PC 是否为物理地址都查不到明确规定；Arm 读
`ICC_IAR1_EL1` 之后要不要 `dsb`、写 `ICC_EOIR1_EL1` 之后要不要 `isb`；远端 CPU
刷新 TLB 前发起者没有 `dsb ish`，远端页表遍历能否看到新页表项，需要带页表遍历
的 Arm 内存模型才能判定；x86 fast-string 模式下 `rep movsb` 缺页时计数之后的字节
是否可能已经写入。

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

- 107 处规约由子代理读代码写成，我们只抽查了三条记录的内容和部分缺陷。规约的
  质量不均匀，可能有漏写的前提或错误的指令语义。
- 除 RISC-V 任务切换的 Rust 一侧外，没有一条规约经过机器检查。机器码一层的
  三元组只是记号，没有对应的指令集模型。
- 只覆盖 OSTD 自己的 `asm!` 和 `global_asm!`。外部 crate（`x86_64`、`riscv` 等）
  里被 OSTD 调用的汇编封装没有写，其中包括 x86 的开关中断、写 CR3 和 RISC-V 的
  TLB 刷新这些重要操作。
- “处”按 `asm-classes.jsonl` 计；x86 `cpu/local.rs` 的宏生成的多处同构汇编只算了
  两处。

## 下一步

1. 把问题表中的新缺陷整理成报告，决定是否提交上游（由团队决定）。
2. 改进格式：公理表、记录间引用、多入口签名。
3. 给外部 crate 中的汇编封装补规约（asm-spec 统计过不同的操作共 92 种）。
4. 挑一类做机器检查：值和设备两类在 Verus 中写成可信规约并让 vostd 的调用者
   通过验证；进出用户态在 MachCSL 里先证明 `RobustU`。

## 版本与复现

| 对象 | 版本 |
| --- | --- |
| Asterinas | `2912c5390` |
| 站点清单 | [`results/asm-classes.jsonl`](../results/asm-classes.jsonl) 中 `kind` 为 `asm` 的 108 行 |

```bash
cd routes/asm-spec
python3 check_specs.py                         # 0 problems
python3 summarize_specs.py > ../../results/asm-spec-summary.jsonl
```
