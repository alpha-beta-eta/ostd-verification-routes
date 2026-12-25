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
   内联汇编还必须遵守编译器优化所依赖的规则，否则周围的 Rust 代码也会编译错，
   见[内联汇编与编译器优化](#内联汇编与编译器优化)。
3. **另一些局限是 Anneal 尚未覆盖。** 例如 `ilog2`、`read_volatile`、
   `Atomic::from_ptr`、含裸指针字段的结构体的 `&mut`。这些原则上可以补，但每补
   一项都要扩充可信语义。
4. **对 OSTD 影响最大的是组合问题。** 页表代码同时需要整数转指针、指针运算和
   原子操作。Anneal 的并发模式禁止前两项，顺序模式不支持第三项，所以
   `write_pte` 的原貌在两种模式下都无法捕获。
5. **纯计算的叶子函数可以验证。** `paddr_to_vaddr` 去掉 `debug_assert!` 后，
   已端到端证明。
6. **vostd 还有 224 条未证明的假设。** 最多的两类是指针与内存布局（57 条）和
   硬件行为（40 条）。前者适合用 Anneal 补，后者需要机器码层的证明，见
   [vostd 的未证明假设](#vostd-的未证明假设)。
7. **OSTD 的 85 处 `asm!` 中，4 处有问题，9 处建议加固。** 都没有在真机上复现，
   见 [OSTD 的 asm! 逐处审查](#ostd-的-asm-逐处审查)。
8. **38 处 `global_asm!` 及其 `.S` 文件中，4 处有问题，5 处建议加固。** 其中
   RISC-V 的两处已在模拟器中用原始汇编复现，见
   [global_asm! 与 .S 文件审查](#global_asm-与-s-文件审查)。
9. **对外的主定理建议选“任何用户程序都破坏不了内核”。** 它对任意 safe 内核
   成立，以 No-UB 为地基，能串起页表、TLB 和陷入汇编。首个演示建议选百行内核
   的 Hello World，见[要证明什么性质](#要证明什么性质)。
10. **主定理已写成 Verus 陈述，并在单 CPU 模型里证完。** 真实的 OSTD 代码是否
    符合模型里的约定大多还没有证明，见[主定理的形式化陈述](#主定理的形式化陈述)。
11. **“页在 TLB 刷新之后才释放”已在 vostd 代码上证明了一部分。** 恢复了被注释掉的
    `page_keeper`，单个刷新队列和 `CursorMut` 的 `map`、`unmap` 已证完；跨 CPU
    派发刷新的 `dispatch_tlb_flush` 仍是可信的，见
    [补证明：刷新之后才释放页](#补证明刷新之后才释放页)。

建议：OSTD 的主体验证不要押在 Anneal 上。可以用它验证地址换算、位图、索引计算
这类叶子函数，前提是把它们抽成没有外部依赖的小 crate。

## 版本

| 对象 | 版本 |
| --- | --- |
| Anneal | google/anneal `67c96c46a` |
| Rust | nightly-2026-05-31（Anneal 固定） |
| Lean | 4.35.0（Anneal 固定） |
| Asterinas（探针与证明） | `12374d133` |
| Asterinas（`asm!` 审查） | `2a18de486` |
| vostd（假设盘点、补证明） | `bc8c9561f` |
| Verus（主定理） | `0.2026.11.20.5ef50d5` |
| Verus（补证明） | vostd 使用的 fork，提交 `7398a6c`，Rust 1.100.1 |

Asterinas 自己用的是 nightly-2026-11-16，比 Anneal 固定的版本新。探针都是用
Anneal 的版本编译的。

## 局限分类

| 类别 | 内容 | 能否靠扩充 Anneal 解决 |
| --- | --- | --- |
| A. 硬件语义 | 页表与 TLB、中断、上下文切换、DMA、MMIO、内联汇编 | 不能，MIR 里没有这些信息 |
| B. 编译 | MIR 到机器码之间的优化、代码生成和链接，以及优化与内联汇编的交互 | 不能；编译器只能信任或另行验证，每处 `asm!` 还要单独论证 |
| C. 内存与并发 | 整数转指针、弱内存、别名模型三者的组合 | 难，属于语义设计问题 |
| D. 覆盖面 | 未建模的 core 函数、类型、trait 对象、外部依赖、目标平台 | 能，工作量问题 |
| E. 证明成本 | 语义很细，大数值常量会让内核检查超出内存 | 能缓解 |

A 类的规模：`ostd/src` 有 49,543 行 Rust 和 3,156 行 `.S`；
含 `unsafe` 的行有 1,405 行，其中 695 行在 `arch`，402 行在 `mm`。整个 `ostd/`
目录有 85 处 `asm!` 和 38 处 `global_asm!`（`2a18de486`）。

C 类有两点要区分：

- `docs/trust-model.md` 说 Anneal 的语义只有单线程，但代码里已有实验性的
  `--concurrent`，它采用 ORC11 弱内存模型。文档落后于代码。
- `--concurrent` 与 `--experimental-tree-borrows` 不能同时使用，因此目前无法在
  同一个证明里既考虑弱内存，又检查 Tree Borrows 别名规则。

## 内联汇编与编译器优化

编译器把 `asm!` 当作黑盒，只看操作数和选项声明，再按 Rust 的规则优化周围的
代码。所以只写清汇编的硬件效果还不够，还要说明它没有破坏优化的前提。

### 已有的讨论

- Ralf Jung，
  [How to use storytelling to fit inline assembly into Rust][story]，2026 年
  3 月。他提议，每个 `asm!` 块都要能对应一段 Rust 代码（story），汇编对抽象机
  状态所做的事，不能超出这段代码可能做的事。他说明这还没有形式化证明，也不是
  官方规则。
- de Vilhena、Lahav、Vafeiadis、Raad，
  [Extending the C/C++ Memory Model with Inline Assembly][oopsla]，OOPSLA 2024。
  他们给出了支持 x86 内联汇编的 C++ 内存模型，并证明已有的编译优化在其中仍然
  正确。
- Rust 的 [unsafe-code-guidelines #422][ucg] 也在讨论内联汇编的规范。

[story]: https://ralfj.de/blog/2026/03/13/inline-asm.html
[oopsla]: https://arxiv.org/abs/2408.17208
[ucg]: https://github.com/rust-lang/unsafe-code-guidelines/issues/422

Jung 的文章中有几点与内核直接相关：

- 改页表可以理解为一种特殊的内存分配。其中的 `asm!` 块还负责阻止编译器把对
  新页的访问提到改页表之前。
- `asm!` 不是完全的编译器屏障。有 `&mut` 这类别名信息时，编译器仍可能跨过它
  重排。
- 把同一物理页映射到多个虚拟地址，一般来说是不可靠的，因为 LLVM 会假设不同
  地址互不重叠。由此推断，OSTD 的线性映射与其他映射并存时需要专门论证；这里
  没有逐处检查。
- 缩小已有的分配（如 `munmap`）目前还有未解决的问题。

### 实验

代码在 [`asm/`](asm)，用 `tools/run_asm.sh` 复现，编译器是 Anneal 固定的版本。

| 实验 | 结果 |
| --- | --- |
| 用汇编改写 `&i32` 指向的值，再检查原变量是否不变（改编自 Jung 的例子） | `-O0` 得到 `false`，`-O3` 得到 `true` |
| `sti; hlt` 前后各写一次普通变量，带 `nomem` | 第一次写入被删除 |
| 同上，不带 `nomem` | 两次写入都保留 |
| 同上，带 `nomem`，改用 `Relaxed` 原子写 | 两次写入都保留；只是一次观察，不是保证 |
| bzImage 的入口跳转，入口地址是常量（OSTD 的现状） | 正确 |
| 同上，入口地址恰好在 `rsi` 里 | 跳到了启动参数的地址 |
| 同上，改用 `in("rsi")` | 正确 |
| 读一次内存，读 MMIO，再读一次内存，MMIO 读取带 `readonly` | 两次内存读取都被删除 |
| 同上，不带 `readonly` | 两次都保留 |
| 同上，带 `readonly`，内存读取用 volatile | 两次都保留 |

第一个实验的程序含有未定义行为，所以两种结果都不算编译器出错。它说明的是，在
`-O0` 下观察到的行为不能代表优化后的行为。Anneal 固定在 `-O0` 捕获，而内核
通常按优化级别编译。

### `sti; hlt` 的 `nomem`

`ostd/src/arch/x86/irq/ops.rs` 的 `enable_local_and_halt` 执行 `sti; hlt`，选项
里有 `nomem`。OSTD 依赖的 `x86_64` 0.15.5 在 `interrupts::enable()` 里特意不加
`nomem`，注释说否则编译器可以随意把读写移过这段汇编。不过，同一个库的
`enable_and_hlt()` 也带 `nomem`。

**没有发现会出错的调用路径，所以只建议加固。** 该函数有三处调用。
`kernel/tsc.rs` 和 `timer/apic.rs` 等待中断结果时用的是原子变量或 `Once`，循环里
还有不带 `nomem` 的 `cli`。第三处是 `task/preempt/mod.rs` 的 `halt_cpu`，它的三个
调用者都是 `kernel/core/src/init.rs` 里的空闲循环，没有发现问题。

### 对验证方案的影响

- 为 `asm!` 写公理时，除了硬件效果，还要论证三件事：它有合理的 story，汇编符合
  这个 story，`nomem` 等选项的声明属实。
- Anneal 的 `--assume-stub` 和 Verus 的 `external_body` 都把这些变成了未经检查
  的假设。
- 在机器码层验证可以绕开这个问题，因为检查的是优化后的实际结果。代价是证明更
  难，而且更换编译器后可能要重做。

## OSTD 的 asm! 逐处审查

对象是上游 Asterinas，不是 vostd 中修改过的 `ostd`。对每处 `asm!`，检查选项是否
属实、寄存器声明是否完整、能否对应一段合理的 Rust 代码。逐处结论见
[`asm/ostd_audit.json`](asm/ostd_audit.json)。

| 结论 | 处数 |
| --- | --- |
| 有问题 | 4 |
| 建议加固 | 9 |
| 待查 Arm 手册 | 3 |
| 没发现问题 | 69 |

### 有问题的 4 处

**bzImage 跳进内核的代码，2 处。** 位置是
`ostd/libs/linux-bzimage/setup/src/x86/` 下的 `amd64_efi/mod.rs:19` 和
`legacy_i386/mod.rs:48`。代码先写 `rsi`，再读入口地址，但没有声明 `rsi` 会被
改写。编译器若把入口地址分配到 `rsi`，就会跳到启动参数的地址。上面的实验触发了
这种情况。按现在的写法，入口地址是常量，被分配到 `rax`，所以目前没有出错。改成
`in("rsi") boot_params_ptr` 加 `jmp {0}` 即可。i386 那处写法相同（用 `esi`），但
没有编译验证。

**ARM 的 DMA 缓存同步，2 处。** 位置是 `ostd/src/arch/arm/mm/mod.rs:160` 和
`:162`，属于同一个循环：

- 循环后没有 `dsb`，返回时缓存操作不一定完成。Linux 的 `dcache_clean_poc` 和
  `dcache_inval_poc` 在循环后都有 `dsb sy`。virtio 和 NVMe 驱动虽有
  `fence(SeqCst)`，但它不等于 `dsb`。
- 范围没有对齐到缓存行时，`dc ivac` 会把同一行里相邻的未写回数据一起丢弃。
  Linux 对首尾不完整的行改用 `dc civac`。

这两点只影响 DMA 与缓存不一致的硬件。它们是读代码得出的，没有运行验证。

### 建议加固的 9 处

| 位置（`ostd/src/arch/`） | 处数 | 理由 |
| --- | --- | --- |
| `x86/io/io_mem.rs` 的 `read_once` | 4 | `readonly` 允许编译器跨过 MMIO 读取沿用旧的内存值。OSTD 的常规内存拷贝是 volatile 的，没有找到实际出错的路径。Linux 的 `readl` 带 `"memory"` |
| `loongarch/mm/mod.rs` 的 `tlb_flush_addr` | 1 | `invtlb 0` 清空整个 TLB，传入的地址不起作用；刷新 N 页就全清 N 次。结果正确但慢，操作码 6 才按地址匹配 |
| `riscv/mm/mod.rs` 的 `sync_dma_range` | 2 | 循环后没有 fence，顺序全靠驱动保证 |
| `x86/irq/ops.rs` 的 `sti; hlt` | 1 | 见上文 |
| `x86/cpu/context/mod.rs` 的 `fninit` | 1 | 没有声明改动 x87 寄存器；内核不用浮点，实际无害 |

待查的 3 处都在 ARM 上，可能缺少屏障：读中断号（`gicv3.rs:326`）、读计时器
（`mod.rs:86`）、设置异常向量（`trap.rs:59`）。

## global_asm! 与 .S 文件审查

对象同样是上游 `2a18de486`，内核调用方的代码看的是 `12374d133`。检查内容是寄存器
保存与恢复、栈布局与对齐、调用约定、异常表、系统寄存器的写入值，以及与 Rust 侧
结构体的偏移是否一致。逐处结论见
[`asm/ostd_global_asm_audit.json`](asm/ostd_global_asm_audit.json)：4 处有问题，
5 处建议加固，29 处没发现问题。

### 有问题的 4 处（global_asm!）

**RISC-V 的用户态原子比较交换（已在模拟器中复现）。**
`riscv/mm/atomic_cmpxchg_fallible.S` 用 `lr.w` 读旧值，结果带符号扩展，返回前没有
清掉高 32 位。旧值是 `0xffffffff` 时，返回值恰好等于表示缺页失败的 `!0`：内存已经
改成新值，函数却报告失败。从内核代码推断，`FUTEX_WAKE_OP` 会把它当成缺页并重试，
同一个操作因此执行两次，拿到的旧值也不对。改法是返回前零扩展。ARM 和 x86 没有
这个问题。

**RISC-V 的内核陷入返回（已在模拟器中复现恢复行为）。** `riscv/trap/trap.S` 返回时
恢复陷入前的 `gp`，而 `gp` 是当前 CPU 本地数据的基址。内核访问用户内存时缺页，
处理过程可以睡眠；任务若在另一个 CPU 上恢复，`gp` 就会指向原来那个 CPU 的数据。
`12374d133` 的内核调度器总让任务回到原来的 CPU，所以不会触发。但 OSTD 的
`Scheduler` 是安全接口，允许迁移任务，因此这是 OSTD 自身的可靠性漏洞。

**ARM 的启动代码（读代码得出，未运行）。** `arm/boot/bsp_boot.S` 写 `SCTLR_EL1` 时
SPAN 位为 0。在支持 PAN 的 CPU（ARMv8.1 起）上，每次进入 EL1 都会禁止访问用户
内存，读写用户数据会出错。默认的 QEMU 型号 cortex-a72 没有 PAN，测不出来。

**龙芯的内核陷入（读代码得出，未运行）。** `loongarch/trap/trap.S` 把栈下移 280
字节后调用 Rust 函数，而 ABI 要求栈 16 字节对齐。

### 建议加固的 5 处

| 位置 | 理由 |
| --- | --- |
| x86 `syscall.S` | 进入系统调用后、换栈前若发生 NMI 或机器检查异常，CPU 会往用户控制的栈地址写数据；通常的做法是为它们配独立的 IST 栈 |
| x86 `trap.S` | 21 号和 29 号异常也会压入错误码，但没有处理；目前应该用不到 |
| ARM `trap.S` | 与 RISC-V 的 `gp` 问题同类（`tpidr_el1`），目前只支持单 CPU |
| 龙芯 `bsp_boot.S` | 没有清零 BSS，依赖加载器；ARM 的启动代码也一样 |
| bzImage `header.S` | 头部长度字段比启动协议规定的多 1，基本无害 |

上面几处有问题的代码都错在寄存器和栈这一层，Anneal 和 Verus 都看不到，只能把这些
函数的行为写成假设。它们的规格很小，例如“返回值等于零扩展后的旧值”“返回后 `gp`
指向当前 CPU”“调用时栈 16 字节对齐”，适合作为机器码层证明的第一批目标。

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

### vostd 的未证明假设

盘点了 `external_body` 函数、`assume`、`admit` 和 `axiom`，共 224 条。原因是逐条
阅读后人工判定的，结果见 [`vostd/classes.json`](vostd/classes.json)。

| 原因 | 条数 | 靠什么补 |
| --- | --- | --- |
| 指针、内存布局、类型转换 | 57 | 最适合 Anneal |
| 硬件行为（TLB、页表切换、MMIO、中断） | 40 | 机器码层证明加硬件模型 |
| 外部库 | 21 | 审查规格，或验证库本身 |
| 并发（页表锁、原子读写、唤醒） | 20 | 并发证明；Anneal 目前难以胜任 |
| 还没做完 | 20 | 继续在 Verus 里证明 |
| 用公理重述已有函数的规格 | 18 | 在 Verus 里推出 |
| 仅测试代码 | 12 | 不影响结论 |
| 全局状态与初始化 | 11 | 补启动阶段的不变量 |
| Verus 自身限制 | 9 | 等 Verus 改进 |
| 计数不会溢出 | 8 | 加检查，或证明上界 |
| 缺少前置条件 | 7 | 补到函数规格里 |
| 已知 bug（`unmap` 溢出，asterinas#3159） | 1 | 修代码 |

- **43 个函数在 vostd 里没有实现**，函数体只有 `unimplemented!()` 或者干脆没有，
  包括 x86 的 TLB 刷新、页表激活和页表项读写。
- **60 个 `external_body` 函数没有写后置条件。** 这通常不会引入错误的假设，但也
  说明它们的效果没有建模。
- **页表项读写按独占访问建模。** 真实硬件会同时遍历页表，还可能改写访问位和脏位。
- **`lock_range` 直接假设了整个游标不变量**，页表操作的证明都依赖它，值得优先补上。

另有 165 条 `assume_specification`、68 个 `uninterp` 声明和 78 条外部类型或 trait
的规格，只计了数，没有分类。这里判断的是为什么没有证明，没有判断每条规格是否
正确。

## 要证明什么性质

最小目标是 No-UB 和 panic-free。它们不容易向外行解释，所以还需要应用层的性质：
说法易懂、含义明确，并且能把底层性质串起来。

### 最小目标的准确含义

- **No-UB**：OSTD 是库，所以要对任意只用 safe Rust 写的内核都成立。
- **Panic-free**：拆成两条。一是 OSTD 只在文档写明的条件下 panic：
  `ostd/src` 有 81 处 `# Panics` 文档（`2a18de486`），违反约定时 panic 是设计
  行为。二是对具体的内核，任何用户程序都不能触发 panic。第二条要由内核证明，
  OSTD 单独保证不了。

### 候选性质

| 对外的说法 | 精确含义 | 依赖的底层性质 | 由谁保证 |
| --- | --- | --- | --- |
| A. 用户程序破坏不了内核 | 用户态只能访问内核交给用户的页，且地址须是当前 `VmSpace` 映射的，或刚解除映射、尚未刷新 TLB 的；只能从陷入入口进内核 | 页引用计数、页表、TLB 刷新、地址空间切换、陷入汇编 | OSTD，对任意 safe 内核成立 |
| B. 程序察觉不到被打断 | 中断或切换前后，寄存器和私有内存不变 | 上下文保存与恢复、CPU 本地数据、调度 | OSTD 为主，加内核调度 |
| C. 进程之间互不破坏 | 除显式共享外，一个进程改不了另一个的内存 | A，加 fork、写时复制、mmap | 还要验证内核的内存管理 |
| D. 屏幕上只会出现 Hello World | 控制台的所有可能输出都符合规格 | A、B，加系统调用、用户内存读取、控制台 | OSTD、具体内核和用户程序 |
| E. 进程之间不泄密 | 一个进程的行为不影响另一个能观察到的结果 | C，加页清零、调度等 | 整个内核，最难 |

建议以 A 为主定理，以 D 为首个演示：

- A 最能体现星绽的架构：只验证 OSTD，就能保护其上任意 safe 内核。
- A 不等于进程隔离。safe 内核可以把同一页映射给两个进程，所以 C 不能只靠 OSTD。
- D 是安全性，应写成“只可能输出 Hello World”。“一定会输出”是活性，还要证明
  调度和硬件会持续推进。

A 证完后，可以这样对外表述：

> 在列明的硬件和编译器假设下，无论运行什么用户程序，也无论上层 safe 内核代码
> 有什么 bug，用户程序都无法读写内核内存。

这里的读写指正常的内存访问，不包括 Spectre 一类侧信道，也不包括内核主动把数据
交给用户。

### 同类工作的顶层定理

- **[xv6 / MachCSL][machcsl]**（MIT，2026 年 12 月修订版）：输入
  `echo hello world`，系统只可能输出 `hello world` 或列明的错误。内核完整性、
  进程隔离、崩溃安全和硬件安全都是内核定理的推论。它验证 6,657 行 C 和汇编编译
  出的二进制，用了约 160 万行 Rocq 证明，借助 AI 历时 102 天。它不含活性和不
  泄密，部分资源耗尽时的 panic 仍然保留。
- **[Atmosphere][atmo]**（SOSP 2025，Rust 与 Verus）：证明了功能正确性，以及
  特定容器配置下的隔离与不泄密。
- **[Beyond isolation][brun]**（HotOS 2023）：主张用应用看到的执行环境来定义
  操作系统的正确性，可以作为 D 的理论依据。

这三篇只读了相关段落。与它们相比，A 的特点是对任意 safe 内核成立，并且面向一个
兼容 Linux 的实用内核。

### vostd 离 A 还差什么

vostd（`bc8c9561f`）现有的顶层性质是页表映射的虚拟地址互不重叠且格式正确，另有
一条“每步 API 调用保持不变量”的定理。还缺：

1. **用户态执行的模型。** 现有的操作列表里没有“运行一段任意用户代码”这一步。
2. **TLB 与页表的联系。** vostd 有 TLB 模型，但硬件刷新和激活页表的函数还是
   没有规格的可信函数，修改页表也不会在模型里留下过期条目。保管待释放页的
   `page_keeper` 被注释掉了，所以“刷新之前不释放页”在该版本里没有证明，而 A 正好
   依赖它。后来补了一部分，见[补证明](#补证明刷新之后才释放页)。
3. **硬件对页表的并发访问。** `load_pte` 和 `store_pte` 被当成独占访问。
4. **陷入汇编。** 要在机器码层证明，或者明确列为假设。
5. **规格同步。** 18 条公理重述了接口规格，目前只靠命名与代码对应。

### 路线

1. 写出 A 的定理陈述，限定 x86-64 和单 CPU，列全信任假设。已完成，见下一节。
2. 证明 OSTD 代码符合陈述里的各条约定，陷入汇编先作为假设。已开始，见
   [补证明](#补证明刷新之后才释放页)。下一步是 `dispatch_tlb_flush`，要先为“当前
   是哪个 CPU”和跨 CPU 中断建模。
3. 证明 Asterinas 文档里的“百行内核”满足 D。它禁用 `unsafe`，用户程序也只有
   十来行汇编。从代码看，用户传入非法地址、超大长度或未知的系统调用号都会让
   它 panic，但 D 只运行固定的 Hello World 程序，可以证明走不到这些分支。
4. 消去汇编假设，扩展到多核，再证明星绽内核的 C。

### 主定理的形式化陈述

陈述在 [`theorem/user_confinement.rs`](theorem/user_confinement.rs) 的
`theorem_a`，范围是 x86-64、单 CPU、不用 PCID。它说的是：从启动后的状态出发，
无论硬件步骤和内核步骤怎样交错，用户态的每一步都满足 `confined`：

1. 访问的物理页是内核交给用户的页，并且该地址当前映射到它，或者刚解除映射、
   还没有刷新 TLB。
2. 其他内存不变，只有两个例外由 CPU 自己写入：页表项的 A/D 位和陷入帧。
3. 只能通过 IDT 或 `LSTAR` 登记的入口进入内核。
4. 改不了 `cr3`、入口和 OSTD 的记录。

“任意用户程序”体现为硬件步骤不对用户代码作任何假设；“任意 safe 内核”体现为
内核可以按任意顺序执行下面的步骤。页表遍历按硬件的四级格式直接读内存。

第 1 条比最初的设想弱：`CursorMut` 解除映射之后、刷新之前，TLB 里可能还有旧
条目，所以不能说“只能访问当前映射的页”。`protect_next` 也不刷新 TLB，因此收回
的写权限要等调用方刷新后才生效。这两种情况都碰不到内核内存。

Verus 检查通过（25 项，没有 `assume` 或公理），包括：

- 模型满足 `theorem_a`。
- 存在一次执行，完成启动、映射、进入用户态和写内存，所以陈述不是空话。
- 如果允许在刷新 TLB 之前释放页，用户程序就能写到已收回的页，`confined` 会判为
  违反。这正是 vostd 注释掉 `page_keeper` 后没有证明的地方，后来
  [补了一部分](#补证明刷新之后才释放页)。

`tools/check_theorem.py` 还逐条削弱 9 条约定或硬件规则，每次都有证明失败，结果
在 [`results/theorem.jsonl`](results/theorem.jsonl)。

**还要证明的：真实代码符合各内核步骤的约定。**

| 步骤 | OSTD 中的对应 | 约定的要点 |
| --- | --- | --- |
| `Private` | 一切不改页表的内核代码 | 不写页表页；对 safe 代码，这来自 No-UB |
| `Alloc`、`Release` | 页的分配，引用计数归零 | 归零时没有映射，也没有待刷新的条目 |
| `Map`、`Unmap`、`Protect` | `CursorMut` 的同名操作 | 只改变指定页的翻译；只映射用户页；解除映射的页在刷新前不释放 |
| `Flush` | `TlbFlusher` | 刷新后才放开保管的页 |
| `NewSpace`、`DropSpace`、`Activate` | `VmSpace` 的创建、销毁和激活 | 激活时清掉用户的 TLB 条目；不销毁激活中的页表 |
| `EnterUser`、`Trap` | `UserMode::execute` 和陷入汇编 | 陷入帧落在内核页里 |
| `init` | 启动代码 | 初始页表没有用户映射 |

**模型的简化，也就是当前的信任假设：**

- 没有建模中间页表项的缓存，因此不能发现页表页释放过早的错误。
- IDT、TSS 和 `LSTAR` 的内容被当作独立的状态，没有从内存中读取。
- 没有建模系统调用入口换栈之前的几条指令，所以上文提到的 NMI 栈问题不在范围内。
- 没有建模 DMA。用户若能访问某个设备的 MMIO，还要靠 IOMMU 或设备本身来保证它
  不会改写内核内存。
- 不跟踪用户寄存器，所以没有排除内核把数据遗留在寄存器里带进用户态。
- 不含虚拟机（EPT）、多 CPU 和侧信道。

### 补证明：刷新之后才释放页

`Unmap`、`Flush` 和 `Release` 的约定要求：解除映射的页，要等 TLB 里相关的条目刷掉
之后才能释放。原版 OSTD 用 `page_keeper` 保管这些页，vostd（`bc8c9561f`）却把它
注释掉了，页在登记刷新请求后就被丢弃。

补丁 [`patches/vostd-tlb-page-keeper.patch`](patches/vostd-tlb-page-keeper.patch)
恢复了 `page_keeper`，并让每一页都用 ghost 字段记下它在等哪次刷新。已证明：

- **`flush_all` 先刷新，再释放。** 释放用的 `clear_without_flush` 现在有前置条件：
  当前 CPU 的 TLB 里已经没有这些刷新该清掉的条目。
- **`push` 和 `push_from` 不丢页，也不丢刷新请求**，请求过多而改成全刷新时也一样。
- **`unmap` 移除的每个映射，在派发前都有一次覆盖其起始地址的刷新在等待。** 移除
  单个页时，保管的就是那一页；移除整张页表时，保管的是页表页。
- **`map` 换下的旧页会交出去保管**，等待的正是它的地址的刷新。

| 检查 | 结果 |
| --- | --- |
| x86-64 整个 `ostd` | 2421 项通过，0 错误（打补丁前 2413 项） |
| RISC-V、LoongArch、AArch64 | 2009、2049、2068 项通过，0 错误 |
| 反向对照 | 改坏 11 处，每处都在被改的函数里验证失败 |
| `cargo dv build`（x86-64，不验证） | 通过 |

反向对照包括先释放后刷新、跳过刷新、刷错地址和不保管页，结果在
[`results/page_keeper.jsonl`](results/page_keeper.jsonl)。另外三个架构和编译是在
最后一次排版之前检查的，之后没有重跑。

**这条性质还没有端到端证明。** 仍然可信或没有覆盖的部分：

- `dispatch_tlb_flush`、`sync_tlb_flush` 和 `do_remote_flush` 的函数体仍是注释。
  因此 `flush_all` 和 `push_from` 虽已证明，还没有经过验证的调用者。
- 补丁没有新增 `external_body`、`assume` 或公理，但给一些原本就可信的函数补了
  规约，需要人工审阅：四个架构的 `tlb_flush_all_excluding_global`、
  `perform_on_current`、`dispatch_tlb_flush`、`OpsStack::new` 和
  `Frame::into_dyn`。调用者传入的 TLB 状态确实属于当前 CPU，这一点也是可信的。
- 修改页表时，模型不会记入可能残留的旧条目，所以 TLB 与页表的一致性没有证明。
- `Vec::clear` 丢弃页时，没有核对 ghost 引用计数。
- `unmap` 里“地址相加不溢出”的 `assume`（asterinas#3159）仍然保留。

补丁对可执行代码也有小改动：保管的页外面包了一层 `KeptPage`；`push_from` 里的
`extend` 改写成了逐个克隆的循环；`RCClone` 对 `Frame` 的实现放宽到了
`Frame<dyn AnyFrameMeta>`。

[machcsl]: https://people.csail.mit.edu/nickolai/papers/kaashoek-machcsl.pdf
[atmo]: https://mars-research.github.io/doc/2025-sosp-atmo.pdf
[brun]: https://sigops.org/s/conferences/hotos/2023/papers/brun.pdf

## 没有验证的内容

- 除 `paddr_to_vaddr` 外，没有证明任何探针的性质，包括自旋锁的互斥性。
- 没有尝试捕获整个 `ostd` crate；上面的判断来自对各项障碍的单独测试，以及
  Anneal 文档对外部依赖的限制。
- `btree_cursors` 的探针因编写错误无法编译，已删去，对它没有结论。
- 探针用了替身，例如把 `abort` 写成死循环，把锁的 guard 写成空操作。
- 其他 `feature` 探针只含一个简单函数，不能说明该 feature 的实际用法受支持。
- Anneal 的探针只测了 x86-64。
- 主定理只在模型里证明。OSTD 的代码是否符合模型，只证明了“刷新之后才释放页”的
  一部分，而且没有与模型形式地连接起来。
- `asm!` 和 `global_asm!` 审查是人工阅读，“没发现问题”不等于证明正确；只有列出的
  实验经过编译或模拟，没有在真机上运行。

## 复现

需要 Linux 或 WSL、`rustup`、`bwrap`，以及由 `elan` 安装的 Lean 4.35.0。工具默认放在
`$HOME/anneal-eval`，可用 `ANNEAL_EVAL` 修改。

```bash
tools/setup.sh /path/to/anneal
python3 tools/run_probes.py
tools/verify.sh proofs/paddr_to_vaddr
tools/controls.sh
tools/run_asm.sh
tools/run_riscv.sh /path/to/asterinas  # 需要 Python 包 unicorn
```

重新盘点 vostd 的假设（先检出 `bc8c9561f`；换版本后分类表需要更新，脚本会指出
没有归类的条目）：

```bash
python3 tools/list_vostd_assumptions.py /path/to/vostd vostd/assumptions.json
python3 tools/classify_vostd_assumptions.py vostd/assumptions.json vostd/classes.json
```

检查主定理（约 11 秒；`VERUS_Z3_PATH` 指向 Verus 自带的 Z3）：

```bash
python3 tools/check_theorem.py /path/to/verus
```

检查 `page_keeper` 补丁。先检出 vostd `bc8c9561f`，在 `tools/verus` 放好提交
`7398a6c` 的 Verus 并构建，打上补丁，然后（反向对照约需两分钟）：

```bash
cargo dv verify --package ostd
python3 tools/check_page_keeper.py /path/to/vostd results/page_keeper.jsonl
```

`controls.sh` 会同时启动四个验证，在 32 线程、23 GB 内存的环境中约需 80 秒。

## 许可证

`asm/` 中的代码主要是为本调研编写的，其中 `shared_ref.rs` 改编自上文 Jung 的文章。
`probes/` 和 `proofs/` 中的 Rust 代码摘自或改写自
[Asterinas](https://github.com/asterinas/asterinas)，`asm/` 中的部分汇编也摘自
Asterinas，`vostd/assumptions.json` 摘录了 vostd 的代码，
`patches/` 是对 vostd 的修改。这些内容按 MPL-2.0
授权，全文见 [`LICENSE-MPL`](LICENSE-MPL)。
