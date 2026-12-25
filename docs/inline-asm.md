# 附录 A：内联汇编

[正文](../README.md)的论据之一：`asm!` 的效果在 MIR 里不可见，只能写成假设，而写对
这些假设并不容易。这里是相关的讨论、实验，以及对 OSTD 全部内联汇编的逐处审查。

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

代码在 [`asm/`](../asm)，用 `tools/run_asm.sh` 复现，编译器是 Anneal 固定的版本。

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
[`asm/ostd_audit.json`](../asm/ostd_audit.json)。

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
[`asm/ostd_global_asm_audit.json`](../asm/ostd_global_asm_audit.json)：4 处有问题，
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
