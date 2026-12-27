# Rust Reference 对汇编的要求

> **更正（2026-12-27）**：原来的清单漏了 15 处，OSTD 自己的汇编一共是 123 处，不是 108 处。
> 其中 6 处写在 `macro_rules!` 里（RISC-V 的 `vm/csr.rs` 3 处，Arm 的 `power.rs` 1 处，
> x86 的 `io_mem.rs` 2 处），9 处在 x86 的 `cpu/local.rs`。本文的统计仍按 108 处计算。
> 补全后的清单是 [`results/asm-sites.jsonl`](../results/asm-sites.jsonl)，123 处的 Verus
> 规约见[逐处规约](asm-verus.md)。

[全部汇编的规约](asm-spec-catalog.md)把每处汇编的规约分成三层：Rust 一侧、
编译器约定、机器码一侧。中间一层的依据应当是 Rust Reference。本文先读了 Reference
中“被视为未定义的行为”和“内联汇编”两章，整理它对汇编提了哪些要求、哪些没有
规定，再用其中能机械检查的几条去查 OSTD；然后读了与 `global_asm!` 接口相关的
外部块、调用约定、panic 等章，查了 OSTD 的 extern 声明和链接器符号。

所引的 Reference 是 `rust-lang/reference` 的 `e88e8314`（2026-12-15），下文用
它的规则编号（如 `asm.rules.only-on-exit`）指代条文。OSTD 是 asterinas
`2912c5390`。

## 结论

1. **Reference 把违反架构手册也算作 Rust 的未定义行为。**
   `undefined.asm` 把“错误使用内联汇编”列为 UB，`asm.validity.non-exhaustive`
   又说汇编的规则“可能包括几千页架构手册”。所以证明 OSTD 没有 UB，必须证明
   机器码一层：三层规约里的第三层不是可选的。
2. **Reference 的规则只约束 `asm!`。OSTD 108 处汇编中 38 处是 `global_asm!`**，
   其中 11 处属于需要高阶逻辑的 15 处。对 `global_asm!`，Reference 只限制它能用
   哪些操作数、选项和汇编器指令；它的语义只能经 Rust 一侧的 `extern` 声明，
   按调用约定（`undefined.call`）和 Rust 运行时的假设（`undefined.runtime`）
   来定。后者 Reference 自己说“大多没有明确写出”。
3. **Reference 有四处空白，正是规约要靠全局不变量补上的地方。**
   - 汇编可以访问的内存“与 FFI 函数相同”，但 FFI 函数可以访问哪些内存没有定义。
   - 非操作数寄存器“遵循目标相关的规则”，而这些规则没有写出。页表根、中断
     使能、CPU-local 基址、陷入入口都属于这一类。
   - 没有提到异步中断。
   - 用 `asm!` 切换上下文有专门的规则（`asm.rules.only-on-exit`），但在
     `extern` 函数内部换栈没有任何规定。OSTD 四个架构的任务切换都属于后者。
4. **用 Reference 能机械检查的规则查 OSTD，发现 7 处模板没有恢复汇编器状态。**
   它们都在 x86 的启动头和 bzImage setup 中，结束时停在别的 section，其中两处
   还停在 `.code32`。这不符合 `asm.ts-args.llvm-syntax`。目前不会出错，因为其余
   每个模板开头都显式设置了 section 和模式。其他几条规则（标志位、DF、帧指针、
   命名标签、`noreturn`）没有发现问题。
5. **对规约目录有三处修正。**
   - `fninit` 没有声明 x87 clobber：按 `asm.rules.x86-x87`，这是 UB，不因内核用
     软浮点而成为无害，只是实际不会被误编译。
   - `sti; hlt` 标 `nomem`：要判为不符，需要把中断处理程序的访存算到这段汇编
     头上。Reference 没有这样说，但 `nomem` 同时禁止“与其他线程同步”，等待
     中断正是一种同步。
   - 任务退出后它的内核栈被释放，栈上帧的析构函数没有运行。按
     `undefined.runtime`，只有这些帧此时不再拥有需要析构的局部变量才不算 UB。
     OSTD 目前满足这一点，但注释只把它当作“资源泄露”问题。这应当作为一条全局
     不变量写进规约。
6. **Rust 与汇编、链接脚本的接口上还有两类问题。**
   - x86 的陷入向量表 `trap_handler_table` 在汇编中没有对齐，Rust 却当作
     `[usize; 256]` 取引用。我们用固定的 rustc 编译确认它的 section 对齐为 1。
   - OSTD 有三处把链接器 section 当数组遍历（CPU-local 区域、敏感 I/O 端口表、
     ktest 表），条目是 `#[link_section]` 的 static。Reference 明确把这种访问列为
     UB，并给出了改用 `global_asm!` 写条目的合规写法。
   - 这些目前都不会被误编译，但按 Rust 语义建模内存的验证工具会拒绝它们。
     panic 与 ABI 边界、其余 5 个汇编定义的 extern static 都没有问题。

## Reference 说了什么

### 未定义行为一章

与汇编有关的条目：

| 规则 | 内容 | 与 OSTD 的关系 |
| --- | --- | --- |
| `undefined.asm` | 错误使用内联汇编，细节见汇编一章的规则 | 70 处 `asm!` |
| `undefined.call` | 用错误的调用约定调用函数，或展开越过不允许展开的帧 | 38 处 `global_asm!` 都经 `extern` 声明调用 |
| `undefined.runtime` | 违反 Rust 运行时的假设。其一：栈帧被释放时必须已执行其中局部变量的析构函数（`longjmp` 会违反）。其二：硬浮点目标上舍入模式和浮点异常必须是默认值 | 任务退出时释放内核栈；OSTD 各目标都是软浮点 |
| `undefined.target-feature` | 执行用当前平台不支持的特性编译的代码 | 只约束编译器生成的代码，不约束汇编 |
| `undefined.invalid` | 产生无效值 | 汇编的输出写到 `bool`、枚举等类型时需要注意；OSTD 的输出都是整数 |

这一章开头警告：列表不完整，Rust 没有形式化语义。

### 内联汇编一章

**适用范围。** 三个宏：`asm!` 嵌在函数里，`naked_asm!` 构成整个函数体，
`global_asm!` 在函数外。`asm.rules` 一节明确只针对 `asm!`；`naked_asm!` 另有
一节；`global_asm!` 没有规则一节，只有两条限制：只能用 `sym` 和 `const` 操作数
（`asm.operand-type.global_asm-restriction`），只能用 `att_syntax` 和 `raw` 选项
（`asm.options.global_asm-restriction`）。OSTD 没有用 `naked_asm!`。

**操作数。** `in` 的寄存器在入口含输入值，出口必须不变；`out` 的寄存器在入口
值未定义；`lateout` 可以与某个 `in` 共用寄存器，所以要在读完全部输入后再写。
值比寄存器窄时，输入的高位未定义，输出的高位被忽略
（`asm.register-operands.smaller-value`）。栈指针和帧指针不能作操作数
（`asm.register-names.not-for-io`）。

**选项。** `nomem` 表示不读写汇编之外可访问的内存，并且不与其他线程同步；
`readonly` 表示只读；`pure` 表示没有副作用、一定返回、输出只取决于输入；
`preserves_flags` 表示不改标志寄存器；`noreturn` 表示不会落空；`nostack` 表示
不压栈、不写红区。

**规则**（`asm.rules`，违反即 UB）：

- 不是输入的寄存器在入口值未定义；不是输出的寄存器在出口必须恢复。这只适用于
  能作操作数的寄存器，“其他寄存器遵循目标相关的规则”。
- 不能从汇编中展开出去。
- 可访问的内存“与 FFI 函数允许的相同”；`readonly` 只能读，`nomem` 不能读写；
  汇编私有的内存（如它自己分配的栈空间）不受限。
- 编译器把汇编当作黑盒，只看接口；允许运行时改写代码；编译器可以复制或合并
  `asm!` 块。
- 没有 `nostack` 时可以用栈指针以下的空间，入口处栈按调用约定对齐，出口必须
  恢复栈指针。
- `preserves_flags` 要恢复的标志按架构列出：x86 是 EFLAGS 的六个状态标志、
  x87 状态字和 MXCSR 的异常标志；RISC-V 是 `fflags` 和向量状态；LoongArch 是
  `$fcc`；AArch64 是 NZCV 和 FPSR。中断使能位不在其中。
- x86 入口 DF 为 0，出口必须为 0；x87 栈必须不变，除非把 `st(0)` 到 `st(7)`
  全部声明为 clobber。
- 恢复寄存器的要求只在离开汇编时适用（`asm.rules.only-on-exit`）。不落空、
  不跳到 `label` 块的汇编不必恢复。从另一个 `asm!` 块返回时（如上下文切换），
  寄存器必须是**所离开的那个块**入口时的值；不能离开一个没有进入、或者已经
  离开过的块；线程局部存储、栈边界等目标相关状态由程序员负责切换；可访问的
  内存是所进入和所离开的块允许范围的交集。
- 不能假设相邻的两个 `asm!` 块在二进制中相邻，也不能假设一个块只出现一次。

**正确性。** 遵守上面的规则是必要的，但不充分：指令可能写对了而操作数在架构上
无效，可能汇编出架构上未规定的编码，几条各自正确的指令紧挨着也可能产生未定义
行为。编译器和汇编器都不保证检查这些（`asm.validity`）。

**汇编器状态。** 汇编结束时必须把汇编器状态（如当前 section）恢复原样
（`asm.ts-args.llvm-syntax`）；有状态的指令必须撤销
（`asm.directives.stateful`）；x86 的 `.code16`/`.code32`/`.code64` 只有在结束时
恢复默认才受支持。这几条对三个宏都适用。

## 对三层规约的意义

**编译器约定一层的依据因宏而异。** 70 处 `asm!` 的依据是 `asm.rules`；38 处
`global_asm!` 的依据是 Rust 一侧 `extern` 声明的调用约定，加上 Rust 运行时的
假设。规约目录目前把两者都写成自由文本，108 处总共只引用了 6 次规则编号。下一版
格式应当让每条编译器约定都注明依据：`asm!` 写规则编号，`global_asm!` 写调用
约定和运行时假设。

**机器码一层是 No-UB 的一部分。** `asm.validity` 把架构手册的要求也算进来，
这一层不能只当作功能正确性。

**全局不变量补的是 Reference 的空白。** 下表把规约目录中的机制对应到 Reference
没有规定的地方：

| Reference 没有规定的 | 规约目录中的对应物 |
| --- | --- |
| FFI 函数可以访问哪些内存 | 每条规约的 `consumes`/`produces` 令牌 |
| 非操作数寄存器的规则 | `INV-KERNEL-MAP`、`INV-IRQ-TOKEN`、`INV-CPU-LOCAL-BASE`、`INV-TRAP-VECTOR` 等 |
| 异步中断 | `IrqOff` 令牌、陷入入口的规约 |
| 在 `extern` 函数里换栈 | `Running`/`Suspended` 令牌、`INV-TASK-PARK`、`INV-NO-EXITED-RESUME` |
| 运行时假设：栈帧释放前要析构 | 目前没有，应补一条（见下文） |

## 用 Reference 的规则查 OSTD

**汇编器状态。** [`check_asm_state.py`](../routes/asm-spec/check_asm_state.py)
逐个读出 OSTD 中 123 个 `asm!`/`global_asm!` 模板（包括 `include_str!` 引入的
文件），模拟 section、x86 模式、语法和 RISC-V `.option` 的变化，检查结束时是否
恢复。结果在 [`results/asm-state-check.jsonl`](../results/asm-state-check.jsonl)。
脚本不展开宏：宏体里若有有状态的指令，只报“未检查”，本次没有出现。我们删掉
x86 `bsp_boot.S` 结尾的 `.text` 做了变异测试，脚本能报出来。7 处不符合：

| 模板 | 结束时的状态 |
| --- | --- |
| `arch/x86/boot/multiboot/header.S` | section `.multiboot_header`，`.code32` |
| `arch/x86/boot/multiboot2/header.S` | section `.multiboot2_header`，`.code32` |
| `arch/x86/boot/pvh/note.S` | section `.note.Xen` |
| `libs/linux-bzimage/setup/src/x86/header.S` | section `.header` |
| `libs/linux-bzimage/setup/src/x86/mod.rs:42`（内联） | section `.payload` |
| `libs/linux-bzimage/setup/src/x86/amd64_efi/setup.S` | section `.setup` |
| `libs/linux-bzimage/setup/src/x86/legacy_i386/setup.S` | section `.bss` |

同一个 codegen unit 里的 `global_asm!` 会拼成一段模块级汇编，所以遗留的状态会
传给后面的模板。目前不出错：我们核对了 x86 内核和 setup 中每个 `global_asm!`
模板，开头都显式设置了 section，含代码的都设置了 `.code64`。其他三个架构的启动
文件和 x86 的 `bsp_boot.S`、`ap_boot.S` 都在结尾切回 `.text`，`trap.S` 用完
`.altmacro` 后关掉并注明“否则会泄露到别的文件”，可见作者知道这条规则，只是这
7 个文件漏了。函数里的 `asm!` 和编译器生成的代码不受影响：按 LLVM 的实现，
它们各自设置 section 和模式。这一点是推断，没有核对 LLVM 源码。

**其他可以直接查的规则：**

| 规则 | 检查 | 结果 |
| --- | --- | --- |
| `asm.rules.preserved-registers` | 19 处标了 `preserves_flags` 的 `asm!` 逐条看指令 | 都不改所列标志。x86 `sti; hlt` 改的是 IF，不在列表中；`rep movsb`/`rep stosb` 不改标志，并依赖入口 DF = 0 |
| `asm.rules.x86-df` | 从用户态进入内核时 DF 是否清零 | 陷入入口 `trap.S:68` 执行 `cld`，系统调用由 SFMASK 清 DF（`syscall.rs:144`），各启动入口都有 `cld` |
| `asm.register-names.fp-bp-reserved` | `asm!` 中是否显式使用帧指针 | 没有 |
| `asm.rules.not-exactly-once` | `asm!` 中的命名标签 | 没有用 `allow(named_asm_labels)` 关掉这个默认拒绝的 lint |
| `asm.rules.noreturn` | 标 `noreturn` 的块 | 2 处，都是 bzImage 跳进内核，已在规约目录中 |

`asm.register-operands.smaller-value`（窄值的高位未定义）没有机械检查。

**进入用户态。** x86 的 `run_user_mode`（`syscall.rs:218-231`）用一个 `asm!` 块
跳到 `enter_user_mode`，从用户态回来时跳回同一块中的标签 `2:`。它的安全注释
逐条引用了 `asm.rules.only-on-exit` 和 `asm.rules.not-exactly-once`，是 OSTD 中
唯一按 Reference 条文论证的汇编。其他三个架构通过 `extern "C"` 声明的
`run_user` 进入用户态，函数体在 `global_asm!` 中：在 Rust 看来是一次普通的
函数调用，依据是调用约定。

**任务退出。** 任务的函数返回后，`kernel_task_entry` 调用 `exit_current`，后者
经 `reschedule`、`switch_to_task` 最终调用 `context_switch`，之后不再返回，这个
任务的内核栈随后被释放。按 `undefined.runtime`，这几个帧此时都不能还拥有需要
析构的局部变量。我们读了这四个函数（`task/mod.rs:201-224`、
`scheduler/mod.rs:525-601`、`processor.rs:40-91`），现在满足：
- `irq_guard` 被 `forget`；
- `next_task` 经 `Arc::into_raw` 交出或被移走；
- `current_task` 是不带析构的 `CurrentTask` 或引用；
- 闭包只捕获 `bool` 的可变引用。

源码注释说“确保栈上变量都可以被遗忘而不泄露资源”，把这件事当作泄露问题。按
Reference 它是 UB 问题：将来有人在这几个帧里加一个持锁的守卫，就成了 UB。规约中
应当加一条不变量，要求任务最后一次切换时，栈上各帧没有待析构的局部变量。

## 调用约定、extern 声明与链接器符号

`global_asm!` 与 Rust 的接口全在 `extern` 声明上，所以接着读了 Reference 的
外部块（`items.extern`）、函数的 extern 部分（`items.fn.extern`）、ABI
（`abi`）、panic（`panic`）、内存模型（`memory`）和运行时（`runtime`）几章。
后三章与汇编有关的内容很少：内存模型一章只有“字节可以是带出处的 `u8` 或未初始化”
两条，并声明模型“不完整、未定”；运行时一章只讲全局分配器。

**展开与 ABI 边界。** Reference 规定，从声明为不可展开 ABI（如 `"C"`）的外部
函数展开进 Rust 是 UB（`panic.unwind.ffi.undefined`）；Rust 的 panic 到达不可
展开的 ABI 边界时变成 abort（`items.fn.extern.unwind.behavior`）。OSTD 以
`panic = "unwind"` 编译（`Cargo.toml:303,307`）。被汇编调用的 Rust 函数共 15 个
（各架构的 `trap_handler`、启动入口、`kernel_task_entry`、`ap_early_entry`），
全部声明为 `"C"` 或 `"sysv64"`。所以 panic 到达它们时会转成不可展开的 panic，
而 kernel 的处理程序只在 `info.can_unwind()` 为真时才开始展开
（`kernel/core/src/thread/oops.rs:82`）。这一块是一致的。汇编本身不会展开。

**extern static 的大小、对齐和可变性。** `undefined.extern-static` 规定，extern
static 解析到的分配若比声明的更小、对齐更低或可变性更低，就是 UB。OSTD 在汇编
中定义、在 Rust 中声明为 extern static 的有 6 个，我们逐个核对了定义处：

| 符号 | Rust 声明 | 汇编定义 | 结果 |
| --- | --- | --- | --- |
| `__boot_page_table_pointer` | `static mut u32` | `ap_boot.S:122-125`，`.align 4`、`.skip 4` | 符合 |
| x86 `__ap_boot_info_array_pointer` | `static mut *const _` | `ap_boot.S:145-147`，`.align 8`、`.quad` | 符合 |
| RISC-V `__ap_boot_info_array_pointer`、`__ap_boot_page_table_pointer` | `static mut` 8 字节 | `riscv/boot/ap_boot.S:74-81`，`.balign 8` | 符合 |
| `__kernel_loaded_offset` | 不可变 `static usize` | `riscv/boot/bsp_boot.S:175-178`，Rust 运行前写入 | 符合 `items.extern.static.read-only` |
| `trap_handler_table`（`VECTORS`） | `static [usize; 256]` | `x86/trap/trap.S:48-55`，**没有对齐指令** | 可能不对齐 |

最后一项：`trap_handler_table` 是 x86 模块级汇编中唯一放在 `.rodata` 的内容，
前面没有 `.align`。我们用 Asterinas 固定的 `nightly-2026-11-16` 单独编译
`trap.S`，目标文件中 `.rodata` 的对齐为 1。链接器因此可以把这张表放在不是 8 的
倍数的地址上，而 `idt.rs:43` 对它取 `&VECTORS`。按 `undefined.extern-static` 和
`undefined.validity.reference-box`，这是 UB。x86 允许非对齐访问，实际不会出错；
我们没有链接出内核去看实际地址。修复只需加一行 `.balign 8`。这一条已加入规约
目录的缺陷表。

**链接器 section 当数组用。** 这是本次发现的最大一类问题，不在汇编里，而在 Rust
与链接脚本的接口上。Reference 明确规定，不同符号的 static 各是独立的分配；标记
section 起点的符号不能用来访问放在这个 section 里的 static
（`items.extern.static.allocations-disjoint`），并给出了 UB 的示例。它同时给出了
合规的写法：条目用 `global_asm!` 的 `.pushsection` 写入，不属于任何 static，
就可以经起点符号读取（`items.extern.static.decentralized-registration`）。OSTD
有四处按 section 遍历：

| 位置 | section 内容 | 读法 | 按 Reference |
| --- | --- | --- | --- |
| `mm/fault/ex_table.rs` | 汇编用 `.pushsection .ex_table` 写入 | 经起点符号地址读 | 内容合规；起点符号声明为 `fn` 而非 `static`，见下文 |
| `io/io_port/allocator.rs:94-110` | `#[link_section]` 的 static `_RANGE`（`io_port/mod.rs:141`） | 起点地址加偏移，整数转指针后读 | UB：读的是另一个 static 的字节，而 `_RANGE` 从未被 Rust 引用过，没有暴露出处 |
| `cpu/local/mod.rs:229-247` | `cpu_local!` 生成的 `#[link_section = ".cpu_local"]` static | 一次 `copy_nonoverlapping` 复制整个 section | UB：一次访问跨越多个分配（`undefined.dangling.def`） |
| `ostd-test/src/lib.rs:186-201` | `#[link_section = ".ktest_array"]` 的 static | 对整个 section 造 `&[KtestItem]` | UB：一个引用跨越多个分配；只在测试中运行 |

这些写法在 C 中很常见，LLVM 目前看不到也利用不了，所以不会被误编译。但任何
按 Rust 语义建模内存的验证工具（Miri、MiniRust、Anneal 的 MIR 语义）都会拒绝
它们。要验证 OSTD，要么照 Reference 的示例改写（条目由 `global_asm!` 写入），
要么把这几处当作公理。

**符号的声明方式。** 上面这些 section 边界，以及 `__kernel_start` 等地址标记，
OSTD 一律声明为 `extern "C" fn`，再写成 `sym as *const () as usize`。Reference
给的写法是 `static __start: [u8; 0]`。经函数地址读数据，Reference 没有规定。
另有一类符号不是函数，只能由汇编跳转，例如 x86 的 `syscall_entry`、
`enter_user_mode`，RISC-V 和 LoongArch 的 `trap_entry`，Arm 的 `__vectors`，
它们也声明为 `unsafe extern "C" fn`，靠注释“这不是函数，绝不能调用”约束。
Reference 为此提供了 `extern "custom"`（`items.fn.extern.custom`）：编译器拒绝从
Rust 调用它。我们用固定的 nightly 试过，`unsafe extern "custom" { fn entry(); }`
无需 feature 即可编译，调用它时报错“functions with the "custom" ABI cannot be
called”。改成这种声明，注释里的约束就由编译器检查了。

## 对规约目录的修正

- **`fninit`**（`arch/x86/cpu/context/mod.rs:820`）：目录写“内核用软浮点，
  无害”。按 `asm.rules.x86-x87` 它是 UB，只是编译器不会生成 x87 代码，所以实际
  不会被误编译。
- **`sti; hlt` 标 `nomem`**（`arch/x86/irq/ops.rs:36`）：判为不符的理由应写成：
  这段汇编等待中断，中断处理程序会写内存，调用者随后要读到这些写入，这属于
  `nomem` 排除的“同步”。Reference 没有直接说明异步中断算不算汇编的访存。
- **RISC-V cmpxchg 的返回值**：它是 `extern` 函数的功能错误，不违反 `asm.rules`
  的任何一条。目录把它列在“声明与实际不符”里，依据应写成调用约定和函数文档，
  而不是 Reference 的汇编规则。

## 局限

- 读了 UB、内联汇编、外部块、函数（extern 部分）、ABI、panic、内存模型、运行时
  八章。类型布局、析构、内部可变性各章没有读；`std::ptr` 文档中关于出处
  （provenance）的部分只按 Reference 的引用理解，没有细读。
- 链接器 section 一类只查了按 section 遍历的四处，没有系统地查所有链接脚本
  符号的用法。`.init_array` 的内容由谁写入没有查。
- Reference 自己声明规则不完整，“允许什么、不允许什么没有形式化模型”。以上
  判断都以条文的字面为准。
- 汇编器状态的检查只模拟了列出的几种指令，不展开宏。其他检查是按规则逐条
  grep 后人工核对。

## 版本与复现

| 对象 | 版本 |
| --- | --- |
| Rust Reference | `rust-lang/reference` `e88e83147c199adbf35ebf3619278fb20d310037` |
| Asterinas | `2912c5390` |
| rustc（编译 `trap.S`、试 `extern "custom"`） | `nightly-2026-11-16`（`rustc 1.102.0-nightly 5f4effd57`），与 Asterinas 的 `rust-toolchain.toml` 一致 |

```bash
cd routes/asm-spec
python3 check_asm_state.py ~/routes/asterinas > ../../results/asm-state-check.jsonl
```
