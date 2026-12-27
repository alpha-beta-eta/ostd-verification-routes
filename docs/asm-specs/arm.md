# AArch64：逐处规约

由 `routes/asm-verus/gendoc.py` 生成，不要手工修改。中文说明后面是 Verus 中的前提和保证；
转写和证明在源码里。`derived` 表示已证明转写出的指令满足契约，`contract` 表示只有契约。

| 位置 | 名称 | 级别 |
| --- | --- | --- |
| `src/arch/arm/boot/mod.rs:20` | [`bsp_boot`](#bsp_boot) | derived |
| `src/arch/arm/cpu/context.rs:142` | [`read_esr`](#read_esr) | derived |
| `src/arch/arm/cpu/context.rs:147` | [`read_far`](#read_far) | derived |
| `src/arch/arm/cpu/context.rs:431` | [`fpu`](#fpu) | derived |
| `src/arch/arm/cpu/local.rs:11` | [`get_base`](#get_base) | derived |
| `src/arch/arm/irq/chip/gicv3.rs:187` | [`init_cpu_interfaces`](#init_cpu_interfaces) | derived |
| `src/arch/arm/irq/chip/gicv3.rs:294` | [`read_affinity`](#read_affinity) | derived |
| `src/arch/arm/irq/chip/gicv3.rs:326` | [`read_iar`](#read_iar) | derived |
| `src/arch/arm/irq/chip/gicv3.rs:339` | [`eoi_unmapped`](#eoi_unmapped) | derived |
| `src/arch/arm/irq/chip/gicv3.rs:359` | [`complete_interrupt`](#complete_interrupt) | derived |
| `src/arch/arm/irq/ops.rs:11` | [`enable_local`](#enable_local) | derived |
| `src/arch/arm/irq/ops.rs:31` | [`wfi_then_enable`](#wfi_then_enable) | derived |
| `src/arch/arm/irq/ops.rs:38` | [`disable_local`](#disable_local) | derived |
| `src/arch/arm/irq/ops.rs:46` | [`wfi_forever`](#wfi_forever) | derived |
| `src/arch/arm/irq/ops.rs:56` | [`read_daif`](#read_daif) | derived |
| `src/arch/arm/mm/mod.rs:79` | [`tlb_flush_addr`](#tlb_flush_addr) | derived |
| `src/arch/arm/mm/mod.rs:92` | [`flush_range_begin`](#flush_range_begin) | derived |
| `src/arch/arm/mm/mod.rs:94` | [`flush_range_page`](#flush_range_page) | derived |
| `src/arch/arm/mm/mod.rs:96` | [`flush_range_end`](#flush_range_end) | derived |
| `src/arch/arm/mm/mod.rs:110` | [`tlb_flush_nonglobal`](#tlb_flush_nonglobal) | derived |
| `src/arch/arm/mm/mod.rs:116` | [`tlb_flush_all`](#tlb_flush_all) | derived |
| `src/arch/arm/mm/mod.rs:139` | [`read_ctr`](#read_ctr) | derived |
| `src/arch/arm/mm/mod.rs:160` | [`dc_ivac`](#dc_ivac) | derived |
| `src/arch/arm/mm/mod.rs:162` | [`dc_cvac`](#dc_cvac) | derived |
| `src/arch/arm/mm/mod.rs:180` | [`set_ttbr`](#set_ttbr) | derived |
| `src/arch/arm/mm/mod.rs:196` | [`read_ttbr`](#read_ttbr) | derived |
| `src/arch/arm/mm/util.rs:3` | [`memcpy_fallible`](#memcpy_fallible) | derived |
| `src/arch/arm/mm/util.rs:4` | [`memset_fallible`](#memset_fallible) | derived |
| `src/arch/arm/mm/util.rs:6` | [`atomic_load_fallible`](#atomic_load_fallible) | derived |
| `src/arch/arm/mm/util.rs:7` | [`atomic_cmpxchg_fallible`](#atomic_cmpxchg_fallible) | derived |
| `src/arch/arm/mod.rs:76` | [`read_cntfrq`](#read_cntfrq) | derived |
| `src/arch/arm/mod.rs:86` | [`read_cntvct`](#read_cntvct) | derived |
| `src/arch/arm/mod.rs:107` | [`enable_fpu`](#enable_fpu) | derived |
| `src/arch/arm/mod.rs:121` | [`enable_el0_counter`](#enable_el0_counter) | derived |
| `src/arch/arm/power.rs:68` | [`psci_call`](#psci_call) | derived |
| `src/arch/arm/task/mod.rs:7` | [`context_switch`](#context_switch) | derived |
| `src/arch/arm/timer/mod.rs:106` | [`enable_timer`](#enable_timer) | derived |
| `src/arch/arm/timer/mod.rs:137` | [`set_timer_cval`](#set_timer_cval) | derived |
| `src/arch/arm/trap/trap.rs:42` | [`trap`](#trap) | derived |
| `src/arch/arm/trap/trap.rs:59` | [`set_vbar`](#set_vbar) | derived |

## bsp_boot

`src/arch/arm/boot/mod.rs:20`，`bsp_boot.S`。[源码](../../routes/asm-verus/arm_sys.rs#L1905)

- **作用**：启动 CPU 的入口. 检查装载地址和异常级, 设置 TCR, MAIR 和两个 TTBR (指向同一张静态页表), 刷 TLB, 打开 MMU 和缓存, 切到高地址的栈, 设置 TPIDR_EL1, 跳到 arm_boot.
- **前提**：arm64 Linux 启动协议: x0 = 设备树物理地址 (dtb), MMU 关, DAIF 全部屏蔽, 镜像已清理到内存 (缓存里没有镜像的脏数据). 当前用 SP_EL1 (PSTATE.SP = 1, 即 EL1h). 只有一个 CPU 进入, 没有别的 CPU 在运行内核 (sw.alone). 陷入向量还没有设过 (sw.vec 为假), 没有代码登记依赖关中断 (sw.irq_off = 0). __cpu_local_start 是这个 CPU 的基址 cpu_base. 静态页表与汇编中的数据一致, 三张表都按 4 KiB 对齐, 物理地址小于 2^48.
- **保证**：到达 arm_boot 时 x0 仍是设备树地址, x1 到 x3 不变; TTBR0 和 TTBR1 都指向 boot_l4pt; sp 是启动栈顶, TPIDR_EL1 是启动 CPU 的 CPU-local 基址, 所以 get_base 的前提成立. sw 不变, DAIF 不变, 所以 set_vbar 的前提也成立. 内存没有改动, 除 x4, x30, sp 和上面六个系统寄存器外, 其他寄存器都不变. tlbi 之前的地址翻译一条不留, 此后 TLB 里只会有新页表的翻译.
- **保证**：页表把 [0, 512 GiB) 恒等映射, 把 0xffff800000000000 起的 512 GiB 线性映射, 把 0xffffffff00000000 起的 3 GiB 映射到物理地址 0 起. 链接脚本断言内核不超出这 3 GiB.
- **注意**：装载地址不等于链接地址, 或当前不是 EL1 时, 代码停在死循环, 不会到达 arm_boot. 以 EL2 启动时也会停住. 代码只检查异常级, 不检查 PSTATE.SP; 若以 EL1t 进入, mov sp 写的是 SP_EL0, 以后的陷入也会走错入口. 这里的规约只描述到达的情形.
- **注意**：SCTLR_EL1 整个写成 I | C | M, 所以 SPAN = 0. 在实现了 FEAT_PAN 的 CPU 上, 每次陷入 EL1 都会置 PSTATE.PAN, 内核随后访问用户内存会失败 (boot_span_clear, pan_breaks_user_access). 其他在旧版架构中应为 1 的保留位也被写成 0, 其中 EIS 和 EOS 为 0 时, 在实现了 FEAT_ExS 的 CPU 上陷入和 eret 不再同步上下文.
- **注意**：ARM 的汇编和 OSTD 的启动代码都没有清零 .bss, 依赖装载器. 启动页表把设备地址也映射成可缓存的普通内存.
- **注意**：屏障只记下顺序, 作用没有建模. 开 MMU 前后取指连续依赖恒等映射. VBAR_EL1 还没有设置, 此时发生异常后果未定义. x29 和 x30 没有清零.

```rust
pub open spec fn bsp_boot_req(s: Pe, y: BootSyms) -> bool {
    &&& legal(s, TCR_EL1) && legal(s, MAIR_EL1) && legal(s, TTBR0_EL1) && legal(s, TTBR1_EL1)
    &&& legal(s, SCTLR_EL1) && legal(s, TPIDR_EL1) && legal(s, CURRENTEL)
    &&& s.sys[SCTLR_EL1] & 1 == 0  // MMU off
    &&& s.sys[DAIF] == SPSR_DAIF
    &&& s.sys[SPSEL] == 1
    &&& s.x[0] == y.dtb
    &&& s.sw.alone && !s.sw.vec && s.sw.irq_off == 0
    &&& y.cpu_local_va == cpu_base(s.cpu)
    &&& image_clean(s, y) && in_image(y, y.l4) && in_image(y, y.l3_id) && in_image(y, y.l3_k)
    &&& y.l4 % 4096 == 0 && y.l3_id % 4096 == 0 && y.l3_k % 4096 == 0
    &&& y.l4 < 0x1_0000_0000_0000 && y.l3_id < 0x1_0000_0000_0000 && y.l3_k < 0x1_0000_0000_0000
    &&& boot_tables(s.mem, y)
}

pub open spec fn bsp_boot_ens(s: Pe, y: BootSyms, s2: Pe) -> bool {
    &&& only_regs(s.x, s2.x, iset![4int, LR, SP])
    &&& s2.x[0] == y.dtb
    &&& s2.cpu == s.cpu && s2.sw == s.sw
    &&& s2.sw.alone && !s2.sw.vec && s2.sw.irq_off == 0
    &&& s2.sys[TPIDR_EL1] == cpu_base(s2.cpu)
    &&& s2.x[SP] == y.stack_top_va
    &&& s2.sys == s.sys.insert(TCR_EL1, TCR_BOOT).insert(MAIR_EL1, MAIR_BOOT).insert(
        TTBR0_EL1,
        y.l4,
    ).insert(TTBR1_EL1, y.l4).insert(SCTLR_EL1, SCTLR_BOOT).insert(TPIDR_EL1, y.cpu_local_va)
    &&& s2.sys[CURRENTEL] == 4
    &&& tlb_from(s2.tlb, s2.mem, y.l4)  // none from before the tlbi remains
    &&& s2.ev == s.ev + seq![Ev::Isb, Ev::TlbiAll, Ev::Dsb("nsh"@), Ev::Isb]
    &&& s2.mem == s.mem && s2.v == s.v
    &&& cache_wf(s) ==> cache_wf(s2)
    &&& boot_maps(s2.mem, y.l4)
}
```

已证明：`page_va_ok`、`walk_block`、`boot_maps_ok`、`boot_consts`、`bsp_boot_ok`、`boot_span_clear`、`rd_bytes`、`words_ok`。

## read_esr

`src/arch/arm/cpu/context.rs:142`，`fn new`。[源码](../../routes/asm-verus/arm.rs#L138)

```rust
asm!("mrs {}, esr_el1", out(reg) esr_el1)
```

- **作用**：读 ESR_EL1, 得到同步异常的原因.
- **前提**：ESR_EL1 可访问.
- **保证**：IRQ 已屏蔽时, 返回状态中 ESR_EL1 的值. 没有屏蔽时, 返回值是任意的. 除输出寄存器外什么都不变.
- **注意**：同步异常进入 EL1 时硬件写 ESR_EL1. IRQ 和 FIQ 不写它, 但从 EL1 的异常返回会让它变成不确定的值. 所以要在屏蔽 IRQ 时读, 并且从进入异常到这里不能有别的同步异常. 内核态和用户态两条陷入路径都在重新开中断之前读.
- **注意**：状态中的值就是这次异常的原因, 这一点要由陷入入口的规约给出.
- **注意**：后面的分类用 esr >> 26, 没有截到 6 位. 高 32 位为 0 时它等于 EC 字段 (esr_ec_ok). 位 55:32 是 ISS2, 非零时结果大于 63, 落入 match 的 _ 分支, 数据中止会被当作未知异常 (esr_ec_bad). 只有一些较新的扩展会让 ISS2 非零, 目前的配置下没有发现触发的办法, 所以是潜在缺陷. 应写成 (esr >> 26) & 0x3f.

```rust
pub open spec fn read_esr_req(s: Pe) -> bool {
    legal(s, ESR_EL1)
}

pub open spec fn read_esr_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& irq_masked(s) ==> ret == s.sys[ESR_EL1]
    &&& only_out(s, s2)
}
```

已证明：`read_esr_ok`、`esr_ec_ok`、`esr_ec_bad`。

## read_far

`src/arch/arm/cpu/context.rs:147`，`fn fault_address`。[源码](../../routes/asm-verus/arm.rs#L214)

```rust
asm!("mrs {}, far_el1", out(reg) far_el1)
```

- **作用**：指令中止或数据中止时读 FAR_EL1, 得到出错的地址.
- **前提**：FAR_EL1 可访问.
- **保证**：IRQ 已屏蔽时, 返回状态中 FAR_EL1 的值. 没有屏蔽时, 返回值是任意的. 除输出寄存器外什么都不变.
- **注意**：什么会让 FAR_EL1 失效, 同 read_esr.
- **注意**：代码从不看 ESR 的 DFSC/IFSC 字段 (位 5:0), 所以同步外部中止 (例如访问坏的物理地址) 也被当作缺页交给缺页处理. 这是缺陷. 其中 DFSC 为 0b010000 时还可能 FnV = 1 (位 10), 这时 FAR_EL1 的内容无效, 代码仍把它当作出错地址 (far_bad).

```rust
pub open spec fn read_far_req(s: Pe) -> bool {
    legal(s, FAR_EL1)
}

pub open spec fn read_far_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& irq_masked(s) ==> ret == s.sys[FAR_EL1]
    &&& only_out(s, s2)
}
```

已证明：`read_far_ok`、`far_bad`。

## fpu

`src/arch/arm/cpu/context.rs:431`，`fpu.S`。[源码](../../routes/asm-verus/arm_sys.rs#L673)

- **作用**：保存或恢复 q0 到 q31, FPSR 和 FPCR.
- **前提**：CPACR_EL1.FPEN = 0b11 (浮点指令不陷入); 上下文内存 (528 字节) 归调用者; 执行期间不切换任务: IRQ 已屏蔽, 或禁止了抢占 (pinned), 否则浮点寄存器可能换成别的任务的.
- **保证**：保存后偏移 8 处是 FPSR, 12 处是 FPCR, 16 处起依次是 q0 到 q31; 开头的 magic 和 size 不变, 浮点状态不变. 恢复后浮点寄存器等于内存中的值. 两者只改动 x1, x2.
- **保证**：先保存再恢复, 浮点状态与原来相同 (fpu_roundtrip).
- **注意**：代码不改 CPACR_EL1, 浮点一直是打开的. FPEN 由 enable_cpu_features 在启动时设置, 函数声明为 safe, 源码注释里写明了依赖这一点.
- **注意**：代码不关中断, 中途若切换任务, 存下的浮点状态可能混有别的任务的值, 转写对这种情况不说结果. 目前的调用者 (内核的 CpuSync) 靠内核态不可抢占来满足这个前提: CpuSync::get 既不关中断, 也不持有 DisabledPreemptGuard, 但中间不调用会切换任务的函数, sw.no_preempt 包括这种情况. 函数声明为 safe, 没有写出它.
- **注意**：恢复时 FPSR 和 FPCR 的值可能是用户给的 (rt_sigreturn 从用户栈读入整个上下文), 其中的保留位写入后读回什么由硬件决定, 用 fpsys 表示.
- **注意**：恢复会改写 v8 到 v15, 按 AAPCS64 它们的低 64 位应由被调用者保存. 内核用 softfloat 目标编译, 不用这些寄存器, 所以没有影响.

```rust
pub open spec fn fpu_req(s: Pe, ctx: u64) -> bool {
    &&& pinned(s)
    &&& s.sys[CPACR_EL1] & FPEN == FPEN
    &&& legal(s, FPSR) && legal(s, FPCR)
    &&& fpu_wf(s)
    &&& owns(s.mem, ctx as int, FPU_SIZE)
    &&& ctx + FPU_SIZE <= u64::MAX
}

pub open spec fn fpu_save_ens(s: Pe, ctx: u64, s2: Pe) -> bool {
    &&& same_but_x_mem(s, s2)
    &&& only_regs(s.x, s2.x, iset![1int, 2])
    &&& mem_frame(s.mem, s2.mem, ctx + 8, FPU_SIZE - 8)  // magic and size are kept
    &&& holds_fpu(s2.mem, ctx as int, s.v, s.sys[FPSR], s.sys[FPCR])
}

pub open spec fn fpu_load_ens(s: Pe, ctx: u64, s2: Pe) -> bool {
    &&& settled(s, Pe { x: s2.x, v: s2.v, sys: s2.sys, ..s }, s2)
    &&& only_regs(s.x, s2.x, iset![1int, 2])
    &&& s2.sys.dom() == s.sys.dom()
    &&& forall|c: int| c != FPSR && c != FPCR ==> #[trigger] s2.sys[c] == s.sys[c]
    &&& fpu_wf(s2)
    &&& holds_arr(s.mem, ctx + 16, 16, s2.v, 32)
    &&& s2.sys[FPSR] == fpsys(FPSR, rd(s.mem, ctx + 8, 4) as u64)
    &&& s2.sys[FPCR] == fpsys(FPCR, rd(s.mem, ctx + 12, 4) as u64)
}
```

已证明：`axiom_fpsys`、`fpu_save_ok`、`fpu_load_ok`、`fpu_roundtrip`。

## get_base

`src/arch/arm/cpu/local.rs:11`，`fn get_base`。[源码](../../routes/asm-verus/arm.rs#L283)

```rust
asm!(
            "mrs {base}, tpidr_el1",
            base = out(reg) base,
            options(preserves_flags, nostack)
        )
```

- **作用**：读 TPIDR_EL1, 得到本 CPU 的 CPU-local 基址.
- **前提**：TPIDR_EL1 可访问, 并且等于当前 CPU 的 CPU-local 基址 cpu_base(s.cpu).
- **保证**：返回当前 CPU 的基址, 即 TPIDR_EL1 的值; 除输出寄存器外什么都不变. 不改条件标志, 不动栈, 所以声明的 preserves_flags 和 nostack 属实.
- **注意**：TPIDR_EL1 由启动代码设置 (bsp_boot 的保证给出这一条).
- **注意**：返回后任务若迁移到别的 CPU, 这个基址就过期. 使用期间要关中断或禁止抢占. 这是对返回之后的要求, 不是执行这条指令时的条件, 所以不在前提里.
- **注意**：内核态陷入返回时会恢复陷入前的 TPIDR_EL1. 任务若在缺页处理中迁移, 恢复的就是旧 CPU 的基址. Arm 目前只支持单 CPU, 所以还不会触发.

```rust
pub open spec fn get_base_req(s: Pe) -> bool {
    legal(s, TPIDR_EL1) && s.sys[TPIDR_EL1] == cpu_base(s.cpu)
}

pub open spec fn get_base_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[TPIDR_EL1]
    &&& ret == cpu_base(s2.cpu)
    &&& only_out(s, s2)
}
```

已证明：`get_base_ok`。

## init_cpu_interfaces

`src/arch/arm/irq/chip/gicv3.rs:187`，`fn init_cpu_interfaces`。[源码](../../routes/asm-verus/arm.rs#L364)

```rust
asm!(
                "mrs {tmp}, icc_sre_el1",
                "orr {tmp}, {tmp}, #1", // System Register Enable (SRE)
                "msr icc_sre_el1, {tmp}",
                "isb",

                "mov {tmp}, #0xff", // Lowest priority
                "msr icc_pmr_el1, {tmp}",
                "mov {tmp}, #7", // No preemption
                "msr icc_bpr1_el1, {tmp}",
                "isb",

                "mrs {tmp}, icc_ctlr_el1",
                "and {tmp}, {tmp}, #~2", // EOI deactivates the interrupt
                "msr icc_ctlr_el1, {tmp}",
                "isb",

                "mov {tmp}, #1", // Enable
                "msr icc_igrpen1_el1, {tmp}",
                "isb",

                tmp = out(reg) _
            )
```

- **作用**：配置本 CPU 的 GICv3 接口: 改用系统寄存器访问, 优先级门限设为最低, 不按优先级抢占, 写 EOI 时同时解除激活, 最后打开 Group 1 中断.
- **前提**：DAIF 和 ICC_SRE_EL1 可访问. 后者要求更高特权级的固件允许, 代码没有检查. 代码用到的位确实可写, 并且优先级门限写 0xff 后大于 0x80 (驱动给每个中断设的优先级). IRQ 已屏蔽.
- **保证**：SRE = 1, EOImode = 0, Group 1 已打开, 优先级门限大于 0x80. 其他 GIC 系统寄存器变为可访问. ICC_CTLR 写回的是读到的值 c 清掉位 1. 每组写入后有 isb, 共四条. 通用寄存器只改动 tmp, 内存不变.
- **注意**：要求 IRQ 已屏蔽, 是因为 from_fdt 先打开 Group 1, 之后才逐个禁用中断, 再之后才设置 IRQ_CHIP. 这时若来中断, 陷入处理会在 IRQ_CHIP.get().unwrap() 处 panic. 内核启动代码没有自己屏蔽 IRQ, 要靠引导程序. 源码没有写明.
- **注意**：其余四个寄存器在 SRE 写入并 isb 之后才可访问, 所以前提里只要求 ICC_SRE_EL1.
- **注意**：写入后寄存器里是什么取决于硬件, 用参数 keep 表示. 优先级门限可能只实现高几位, 所以读回不一定是 0xff.
- **注意**：打开 SRE 之前 ICC_CTLR 的内容看不到, 所以读到的 c 是任意值, 不与原状态联系.
- **注意**：写 SRE 后没有读回检查.
- **注意**：这段代码只在启动 CPU 上执行. 将来支持多核时, 每个 CPU 都要执行一遍.

```rust
pub open spec fn init_cpu_interfaces_req(s: Pe, keep: Keep) -> bool {
    &&& legal(s, ICC_SRE_EL1) && legal(s, DAIF)
    &&& gic_writable(keep)
    &&& irq_masked(s)
}

pub open spec fn init_cpu_interfaces_ens(s: Pe, keep: Keep, c: u64, s2: Pe) -> bool {
    &&& settle(
        Pe {
            x: s2.x,
            ev: s.ev.push(Ev::Isb).push(Ev::Isb).push(Ev::Isb).push(Ev::Isb),
            sys: icc_on(s).sys.insert(ICC_SRE_EL1, keep(ICC_SRE_EL1, s.sys[ICC_SRE_EL1] | 1)).insert(
                ICC_PMR_EL1,
                keep(ICC_PMR_EL1, 0xff),
            ).insert(ICC_BPR1_EL1, keep(ICC_BPR1_EL1, 7)).insert(
                ICC_CTLR_EL1,
                keep(ICC_CTLR_EL1, c & !2),
            ).insert(ICC_IGRPEN1_EL1, keep(ICC_IGRPEN1_EL1, 1)),
            ..s
        },
        s2,
    )
    &&& s2.x[SP] == s.x[SP]
    &&& gic_ready(s2) && irq_masked(s2)
    &&& legal(s2, ICC_IAR1_EL1) && legal(s2, ICC_EOIR1_EL1)
    &&& s2.sys[ICC_IGRPEN1_EL1] & 1 == 1
    &&& s2.sys[ICC_PMR_EL1] > 0x80
}
```

已证明：`init_cpu_interfaces_ok`。

## read_affinity

`src/arch/arm/irq/chip/gicv3.rs:294`，`fn read_affinity`。[源码](../../routes/asm-verus/arm.rs#L489)

```rust
asm!(
                "mrs {mpidr}, mpidr_el1",
                mpidr = out(reg) mpidr,
            )
```

- **作用**：读 MPIDR_EL1, 得到本 CPU 的亲和性编号, 用来找到本 CPU 的 redistributor 和设置中断的目标 CPU.
- **前提**：MPIDR_EL1 可访问.
- **保证**：返回 MPIDR_EL1 的值; 除输出寄存器外什么都不变.
- **注意**：返回值除了亲和性字段 (位 23:0 和位 39:32), 还含有其他位. 两个使用处都只取这两个字段.
- **注意**：结果指的是执行这条指令的 CPU. 一处调用在启动时, 另一处持有关中断的自旋锁, 所以期间不会迁移.

```rust
pub open spec fn read_affinity_req(s: Pe) -> bool {
    legal(s, MPIDR_EL1)
}

pub open spec fn read_affinity_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[MPIDR_EL1]
    &&& only_out(s, s2)
}
```

已证明：`read_affinity_ok`。

## read_iar

`src/arch/arm/irq/chip/gicv3.rs:326`，`fn claim_interrupt`。[源码](../../routes/asm-verus/arm.rs#L551)

```rust
asm!("mrs {}, icc_iar1_el1", out(reg) iar1)
```

- **作用**：读 ICC_IAR1_EL1, 确认一个待处理的 Group 1 中断, 得到它的编号.
- **前提**：本 CPU 的 GIC 接口已按 init_cpu_interfaces 配置好; IRQ 已屏蔽.
- **保证**：返回一个小于 2^24 的编号. 若是 1020 到 1023, 表示没有确认任何中断. 否则这个中断变为激活, 必须由本 CPU 恰好结束一次. 通用寄存器只改动输出的那个, 内存不变.
- **注意**：返回哪个编号由硬件决定, 两次读的结果没有关系. 这个读操作有副作用, 所以不能标 pure, 源码没有标, 是对的.
- **注意**：确认中断会改变运行优先级和待处理中断等 GIC 寄存器. 规约对它们不作保证.
- **注意**：读完后没有 dsb. 按 GICv3 规范 4.1.1, 读 IAR 的效果要等随后的 dsb 才保证对 GIC 的其他部分可见. Linux 在这里有 dsb sy. 所以缺少它是真正的遗漏. 规范的内容引自 Linux 加入这条 dsb 的补丁, 没有核对原文.

```rust
pub open spec fn read_iar_req(s: Pe) -> bool {
    &&& legal(s, ICC_IAR1_EL1)
    &&& gic_ready(s)
    &&& irq_masked(s)
}

pub open spec fn read_iar_ens(s: Pe, g: GicCpu, ret: u64, s2: Pe, g2: GicCpu) -> bool {
    &&& ret < 0x100_0000
    &&& settle(Pe { x: s2.x, ..s }, s2) && s2.x[SP] == s.x[SP]
    &&& intid_special(ret) ==> g2 == g
    &&& !intid_special(ret) ==> g2.active == g.active.push(ret)
    &&& read_iar_req(s2)
}

pub open spec fn eoi_req(s: Pe, g: GicCpu, v: u64) -> bool {
    &&& legal(s, ICC_EOIR1_EL1)
    &&& gic_ready(s)
    &&& irq_masked(s)
    &&& g.active.len() > 0 && g.active.last() == v
    &&& !intid_special(v)
}

pub open spec fn eoi_ens(s: Pe, g: GicCpu, s2: Pe, g2: GicCpu) -> bool {
    &&& settle(s, s2)
    &&& gic_ready(s2) && irq_masked(s2)
    &&& g2.active == g.active.drop_last()
}
```

已证明：`read_iar_ok`、`masked_state`。

## eoi_unmapped

`src/arch/arm/irq/chip/gicv3.rs:339`，`fn claim_interrupt`。[源码](../../routes/asm-verus/arm.rs#L637)

```rust
asm!("msr icc_eoir1_el1, {}", in(reg) iar1)
```

- **作用**：刚确认的中断没有对应的 IRQ 号时, 写 ICC_EOIR1_EL1 立即结束它.
- **前提**：iar 是本 CPU 最近一次确认, 尚未结束的中断, 编号不是 1020 到 1023. GIC 接口已配置好, EOImode = 0. IRQ 已屏蔽.
- **保证**：这个中断不再激活, 其他已确认的中断不受影响; 通用寄存器和内存都不变. 与前面的读 IAR 合起来, 已确认的中断与读之前相同 (claim_unmapped_ok), 所以循环可以继续确认下一个.
- **注意**：顺序不对或重复结束属于 UNPREDICTABLE, 规约对此不作任何保证.
- **注意**：运行优先级等 GIC 寄存器会随之改变, 规约对它们不作保证.
- **注意**：写完后没有 isb. 预计只会让运行优先级晚一点降下来, 不影响正确性.
- **注意**：这里没有禁用这个中断. 若它是电平触发且一直有效, 循环会反复确认它.

```rust
pub open spec fn eoi_unmapped_req(s: Pe, g: GicCpu, iar: u64) -> bool {
    eoi_req(s, g, iar)
}

pub open spec fn eoi_unmapped_ens(s: Pe, g: GicCpu, s2: Pe, g2: GicCpu) -> bool {
    eoi_ens(s, g, s2, g2)
}
```

已证明：`eoi_unmapped_ok`、`claim_unmapped_ok`。

## complete_interrupt

`src/arch/arm/irq/chip/gicv3.rs:359`，`fn complete_interrupt`。[源码](../../routes/asm-verus/arm.rs#L712)

```rust
asm!("msr icc_eoir1_el1, {}", in(reg) interrupt_source.interrupt as u64)
```

- **作用**：中断回调执行完后, 写 ICC_EOIR1_EL1 结束这个中断.
- **前提**：intid 来自本 CPU 的 claim_interrupt, 是最近一次确认, 尚未结束的中断. GIC 接口已配置好, EOImode = 0. IRQ 已屏蔽.
- **保证**：这个中断不再激活, 其他已确认的中断不受影响; 通用寄存器和内存都不变. 从确认到结束, 已确认的中断恢复原样 (claim_complete_ok).
- **注意**：编号先存成 u32 再转回 u64. 编号小于 2^24, 所以不丢信息 (claim_complete_ok 用到这一点).
- **注意**：InterruptSourceOnChip 是 Copy, 类型系统不能保证恰好结束一次, 要由调用者保证.
- **注意**：其余同 eoi_unmapped.

```rust
pub open spec fn complete_interrupt_req(s: Pe, g: GicCpu, intid: u32) -> bool {
    eoi_req(s, g, intid as u64)
}

pub open spec fn complete_interrupt_ens(s: Pe, g: GicCpu, s2: Pe, g2: GicCpu) -> bool {
    eoi_ens(s, g, s2, g2)
}
```

已证明：`complete_interrupt_ok`、`claim_complete_ok`、`daif_bits`。

## enable_local

`src/arch/arm/irq/ops.rs:11`，`fn enable_local`。[源码](../../routes/asm-verus/arm.rs#L799)

```rust
asm!("msr daifclr, 0b0010")
```

- **作用**：清除 PSTATE.I, 打开本 CPU 的 IRQ.
- **前提**：DAIF 可访问, 在 EL1 总是如此. 没有代码还依赖中断关闭 (sw.irq_off = 0), 例如没有存活的 DisabledLocalIrqGuard. 陷入向量已设好, 即 VBAR_EL1 是 __vectors 的地址.
- **保证**：I 位为 0, D, A, F 三位不变; 通用寄存器和内存不变. ESR_EL1, FAR_EL1 等变为任意值, 因为随时可能有中断进入并返回; 时钟中断还会改写 CNTV_CVAL_EL0, 所以它也不作保证.
- **注意**：sw.irq_off 是幽灵状态, 汇编看不到它. 依赖关中断的代码用 axiom_irq_off_begin 登记, 得到一个线性的 IrqOffUser, 交还之后 (axiom_irq_off_end) 才能调用这个函数. 没有登记的依赖检查不出来. DisabledLocalIrqGuard 析构时先交还, 再调用这个函数.
- **注意**：这条之后, 中断处理程序可以在任意两条指令之间插入. 规约只描述这条指令本身, 处理程序的影响要由使用者另外考虑.
- **注意**：没有标 nomem, 这是必要的: 编译器不会把临界区内的内存访问移到开中断之后.
- **注意**：函数没有标 unsafe, 源码的 FIXME 承认应当标.

```rust
pub open spec fn enable_local_req(s: Pe) -> bool {
    &&& legal(s, DAIF)
    &&& s.sw.irq_off == 0
    &&& s.sys[VBAR_EL1] == vectors_addr()
}

pub open spec fn enable_local_ens(s: Pe, s2: Pe) -> bool {
    &&& moved(setsys(s, DAIF, s.sys[DAIF] & !DAIF_I), s2, true)
    &&& !irq_masked(s2)
}
```

已证明：`enable_local_ok`。

## wfi_then_enable

`src/arch/arm/irq/ops.rs:31`，`fn enable_local_and_halt`。[源码](../../routes/asm-verus/arm.rs#L851)

```rust
asm!("wfi")
```

- **作用**：在中断仍屏蔽时等待中断到来. 随后的 enable_local 才让中断被处理.
- **前提**：IRQ 已屏蔽. 若没有屏蔽, 中断可能在检查 need_preempt 之后, wfi 之前就处理完, wfi 就会一直等下一个中断. 参数 dev 包括设备此时可能写的全部字节 (sw.lent).
- **保证**：IRQ 仍屏蔽, 通用寄存器不变, dev 之外的内存不变. ESR_EL1, FAR_EL1 等变为任意值. 若 enable_local 的前提也成立, 接着执行它后 I 位为 0 (halt_ok).
- **注意**：等待期间设备可能写它借用的内存, 规约对 dev 的内容不作保证. sw.lent 是幽灵状态, 驱动用 axiom_lend 登记, 设备写完后用 axiom_take_back 收回. 登记期间这些字节不在 mem 中.
- **注意**：等待期间计数器, 待处理中断等会自己变化, 规约对它们不作保证.
- **注意**：wfi 可以在没有中断时返回, 所以返回不表示有中断到来. 调用者 halt_cpu 也没有这样假设.
- **注意**："被屏蔽的 IRQ 也能唤醒 wfi" 是不丢失唤醒的依据, 来自源码注释引用的 Arm 手册. 规约没有时间和待处理中断, 表达不了这一点.

```rust
pub open spec fn wfi_then_enable_req(s: Pe, dev: ISet<int>) -> bool {
    irq_masked(s) && s.sw.lent.subset_of(dev)
}

pub open spec fn wfi_then_enable_ens(s: Pe, dev: ISet<int>, s2: Pe) -> bool {
    waited(s, dev, s2) && irq_masked(s2)
}
```

已证明：`wfi_then_enable_ok`、`halt_ok`。

## disable_local

`src/arch/arm/irq/ops.rs:38`，`fn disable_local`。[源码](../../routes/asm-verus/arm.rs#L913)

```rust
asm!("msr daifset, 0b0010")
```

- **作用**：置位 PSTATE.I, 屏蔽本 CPU 的 IRQ.
- **前提**：DAIF 可访问, 在 EL1 总是如此.
- **保证**：I 位为 1, D, A, F 三位不变; 其他都不变.
- **注意**：只屏蔽 IRQ, 不屏蔽 FIQ, SError 和调试异常.
- **注意**：没有标 nomem, 这是必要的: 编译器不会把临界区内的内存访问移到关中断之前.

```rust
pub open spec fn disable_local_req(s: Pe) -> bool {
    legal(s, DAIF)
}

pub open spec fn disable_local_ens(s: Pe, s2: Pe) -> bool {
    &&& s2 == setsys(s, DAIF, s.sys[DAIF] | DAIF_I)
    &&& irq_masked(s2)
}
```

已证明：`disable_local_ok`。

## wfi_forever

`src/arch/arm/irq/ops.rs:46`，`fn disable_local_and_halt`。[源码](../../routes/asm-verus/arm.rs#L960)

```rust
asm!("wfi")
```

- **作用**：关中断后在死循环里执行 wfi, 让本 CPU 永远停下.
- **前提**：IRQ 已屏蔽, 由前面的 disable_local 保证. 参数 dev 包括设备此时可能写的全部字节 (sw.lent).
- **保证**：每次 wfi 返回后 IRQ 仍屏蔽, 通用寄存器不变, dev 之外的内存不变, 所以循环多少次都不会处理 IRQ (halt_forever_ok). 函数不返回, 这由 Rust 的 loop 保证, 不靠汇编.
- **注意**：参数 dev 同 wfi_then_enable.
- **注意**：有 IRQ 一直待处理时, wfi 会立即返回, 循环变成忙等, 只多耗电.
- **注意**：这里没有屏蔽 FIQ 和 SError, 它们到来时仍会进入陷入处理.

```rust
pub open spec fn wfi_forever_req(s: Pe, dev: ISet<int>) -> bool {
    irq_masked(s) && s.sw.lent.subset_of(dev)
}

pub open spec fn wfi_forever_ens(s: Pe, dev: ISet<int>, s2: Pe) -> bool {
    waited(s, dev, s2) && irq_masked(s2)
}
```

已证明：`wfi_forever_ok`、`halt_forever_ok`。

## read_daif

`src/arch/arm/irq/ops.rs:56`，`fn is_local_enabled`。[源码](../../routes/asm-verus/arm.rs#L1027)

```rust
asm!("mrs {}, daif", out(reg) daif)
```

- **作用**：读 DAIF, 用来判断本 CPU 的 IRQ 是否打开.
- **前提**：DAIF 可访问, 在 EL1 总是如此.
- **保证**：返回 DAIF 的值; 位 7 (PSTATE_I) 为 0 当且仅当 IRQ 没有屏蔽. 除输出寄存器外什么都不变.
- **注意**：读出的布局与 daifset, daifclr 的立即数不同: I 在前者是位 7, 在后者是位 1. 代码两边都用对了.

```rust
pub open spec fn read_daif_req(s: Pe) -> bool {
    legal(s, DAIF)
}

pub open spec fn read_daif_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[DAIF]
    &&& ret & (1u64 << 7) == 0 <==> !irq_masked(s)
    &&& only_out(s, s2)
}
```

已证明：`read_daif_ok`、`dsb_kinds`、`pending_push`、`vaddr_to_vpn_ok`、`vpn_operand`、`empty_tlb`。

## tlb_flush_addr

`src/arch/arm/mm/mod.rs:79`，`fn tlb_flush_addr`。[源码](../../routes/asm-verus/arm.rs#L1197)

```rust
asm!(
            "dsb nshst",
            "tlbi vaae1, {vpn}",
            "dsb nsh",
            "isb",
            vpn = in(reg) vaddr_to_vpn(vaddr),
        )
```

- **作用**：清除本 CPU 上某一页的 TLB 项, 不分 ASID, 全局项也清除. 先用 dsb nshst 等前面的页表写入完成, 再 tlbi, 再用 dsb nsh 等清除完成, 最后 isb.
- **前提**：操作数是 vaddr_to_vpn 的结果, 即高 20 位为 0. e 列出当前可能缓存的 TLB 项. 调用期间不迁移 CPU: IRQ 已屏蔽, 或禁止了抢占 (pinned).
- **保证**：执行之前缓存的这一页的翻译不再留在本 CPU 上. 若之前没有未完成的 tlbi, tlb 就是原来的集合去掉这一页. 通用寄存器和内存不变.
- **注意**：tlb 是"可能还缓存着"的页, 不是"一定缓存着"的页. 所以集合里其他页没有去掉, 不表示它们还在缓存中.
- **注意**：tlb 只指执行之前缓存的翻译. 硬件随时会按当前页表重新填充 TLB, 没有建模. 所以调用者要先改好页表.
- **注意**：现有的调用者都关了中断, 或在启动时还没有任务. 没有固定在一个 CPU 上时, 几条指令可能在不同的 CPU 上执行, 转写对这种情况不说结果.
- **注意**：两条 dsb 对页表遍历和其他 CPU 的排序作用没有建模, 只记录了事件的先后.
- **注意**：这一页若属于大页, 整个大页的项都会清除. 规约只保证去掉这一页.
- **注意**：只作用于本 CPU. 别的 CPU 要各自执行.

```rust
pub open spec fn tlb_flush_addr_req(s: Pe, e: ISet<TlbEnt>, vpn: u64) -> bool {
    pinned(s) && tlb_view(s, e) && vpn <= VPN_MASK
}

pub open spec fn tlb_flush_addr_ens(s: Pe, vpn: u64, s2: Pe) -> bool {
    &&& settle(Pe { tlb: s2.tlb, ev: s2.ev, ..s }, s2)
    &&& s2.ev == s.ev.push(Ev::Dsb("nshst"@)).push(Ev::TlbiVa(vpn)).push(Ev::Dsb("nsh"@)).push(
        Ev::Isb,
    )
    &&& !s2.tlb.contains(vpn as int)
    &&& s2.tlb.subset_of(s.tlb)
    &&& quiet(s.ev) ==> s2.tlb == s.tlb.remove(vpn as int)
    &&& quiet(s2.ev)
}
```

已证明：`tlb_flush_addr_ok`、`tlb_flush_addr_va`。

## flush_range_begin

`src/arch/arm/mm/mod.rs:92`，`fn tlb_flush_addr_range`。[源码](../../routes/asm-verus/arm.rs#L1293)

```rust
asm!("dsb nshst")
```

- **作用**：tlb_flush_addr_range 的开头. 等本 CPU 前面的写入 (包括页表写入) 完成, 然后才开始 tlbi.
- **前提**：从这里到 flush_range_end 不迁移 CPU: IRQ 已屏蔽, 或禁止了抢占 (pinned).
- **保证**：只多出一条 dsb nshst 的记录; TLB, 寄存器, 内存不变.
- **注意**：它只等写入, 不等 tlbi 完成, 所以不能代替最后的 dsb nsh. 它让页表遍历看到新的页表项, 这个作用没有建模.

```rust
pub open spec fn flush_range_begin_req(s: Pe) -> bool {
    pinned(s)
}

pub open spec fn flush_range_begin_ens(s: Pe, s2: Pe) -> bool {
    settle(emit(s, Ev::Dsb("nshst"@)), s2)
}
```

已证明：`flush_range_begin_ok`。

## flush_range_page

`src/arch/arm/mm/mod.rs:94`，`fn tlb_flush_addr_range`。[源码](../../routes/asm-verus/arm.rs#L1338)

```rust
asm!("tlbi vaae1, {vpn}", vpn = in(reg) vaddr_to_vpn(vaddr))
```

- **作用**：tlb_flush_addr_range 的循环体. 对一页发出 tlbi vaae1.
- **前提**：操作数是 vaddr_to_vpn 的结果, 即高 20 位为 0. 不迁移 CPU, 同 flush_range_begin.
- **保证**：发出了对这一页的清除, 其他都不变. 这一页的 TLB 项要等到后面的 dsb nsh 才保证消失.
- **注意**：硬件可以提前清除. tlb 表示"可能还缓存着"的页, 所以在 dsb 之前让它保持不变是安全的.

```rust
pub open spec fn flush_range_page_req(s: Pe, vpn: u64) -> bool {
    pinned(s) && vpn <= VPN_MASK
}

pub open spec fn flush_range_page_ens(s: Pe, vpn: u64, s2: Pe) -> bool {
    &&& s2 == emit(s, Ev::TlbiVa(vpn))
    &&& forall|t: TlbEnt| #[trigger] pending(s2.ev, t) == (t.vpn == vpn || pending(s.ev, t))
}
```

已证明：`flush_range_page_ok`。

## flush_range_end

`src/arch/arm/mm/mod.rs:96`，`fn tlb_flush_addr_range`。[源码](../../routes/asm-verus/arm.rs#L1386)

```rust
asm!("dsb nsh", "isb")
```

- **作用**：tlb_flush_addr_range 的结尾. dsb nsh 等本 CPU 已发出的 tlbi 全部完成, isb 让后面的指令按新翻译重新取指.
- **前提**：e 列出当前可能缓存的 TLB 项. 不迁移 CPU, 同 flush_range_begin.
- **保证**：所有已发出的 tlbi 都已生效, 只剩下没有被它们覆盖的 TLB 项. 寄存器和内存不变.
- **注意**：三段合起来, 范围内每一页的旧翻译都清除 (flush_range_whole). 这要求范围的起点按页对齐. 起点不对齐时, 按 4096 步进可能漏掉最后一页 (flush_range_unaligned 给出反例). 函数没有写出这个要求. 现有的两处调用, 即 mm/tlb.rs 和内核栈, 给出的范围都按页对齐.
- **注意**：三段各自要求 pinned, 又都不改变它, 所以从第一段到第三段都在同一个 CPU 上 (flush_range_whole). 若中途迁移, dsb nsh 等的就不是前面发出的 tlbi, 转写对这种情况不说结果.
- **注意**：三段汇编之间有编译器生成的循环代码, 它可能访问栈. 栈的映射不能是正在修改的映射.

```rust
pub open spec fn flush_range_end_req(s: Pe, e: ISet<TlbEnt>) -> bool {
    pinned(s) && tlb_view(s, e)
}

pub open spec fn flush_range_end_ens(s: Pe, e: ISet<TlbEnt>, s2: Pe) -> bool {
    &&& settle(
        Pe {
            tlb: vpns(survivors(s.ev, e)),
            ev: s.ev.push(Ev::Dsb("nsh"@)).push(Ev::Isb),
            ..s
        },
        s2,
    )
    &&& s2.tlb.subset_of(s.tlb)
    &&& quiet(s2.ev)
}
```

已证明：`flush_range_end_ok`、`flush_range_iter_ok`、`flush_range_whole`、`flush_range_unaligned`。

## tlb_flush_nonglobal

`src/arch/arm/mm/mod.rs:110`，`fn tlb_flush_all_excluding_global`。[源码](../../routes/asm-verus/arm.rs#L1602)

```rust
asm!("dsb nshst", "tlbi aside1, {asid}", "dsb nsh", "isb", asid = in(reg) SHARED_ASID << ASID_SHIFT)
```

- **作用**：清除本 CPU 上 ASID 为 0 的全部非全局 TLB 项. 内核一直只用 ASID 0, 所以这就是全部非全局映射.
- **前提**：操作数的 ASID 字段 (位 63:48) 是要清除的 ASID, 这里整个操作数为 0. e 列出当前可能缓存的 TLB 项. 调用期间不迁移 CPU: IRQ 已屏蔽, 或禁止了抢占 (pinned).
- **保证**：剩下的 TLB 项都是全局的, 或属于别的 ASID. 寄存器和内存不变.
- **注意**：全局项会留下. 改了全局映射后不能靠它刷新.
- **注意**：不迁移 CPU 这一条, 以及屏障的排序作用, 重新填充 TLB 和别的 CPU, 都同 tlb_flush_addr.

```rust
pub open spec fn tlb_flush_nonglobal_req(s: Pe, e: ISet<TlbEnt>, asid: u64) -> bool {
    &&& pinned(s)
    &&& tlb_view(s, e)
    &&& asid == 0u64 << 48  // SHARED_ASID << ASID_SHIFT
}

pub open spec fn tlb_flush_nonglobal_ens(s: Pe, e: ISet<TlbEnt>, s2: Pe) -> bool {
    &&& settle(Pe { tlb: s2.tlb, ev: s2.ev, ..s }, s2)
    &&& s2.ev == s.ev.push(Ev::Dsb("nshst"@)).push(Ev::TlbiAsid(0)).push(Ev::Dsb("nsh"@)).push(
        Ev::Isb,
    )
    &&& s2.tlb.subset_of(vpns(not_asid0(e)))
    &&& quiet(s.ev) ==> s2.tlb == vpns(not_asid0(e))
    &&& quiet(s2.ev)
}
```

已证明：`tlb_flush_nonglobal_ok`。

## tlb_flush_all

`src/arch/arm/mm/mod.rs:116`，`fn tlb_flush_all_including_global`。[源码](../../routes/asm-verus/arm.rs#L1684)

```rust
asm!("dsb nshst", "tlbi vmalle1", "dsb nsh", "isb")
```

- **作用**：清除本 CPU 上内核和用户的全部 TLB 项, 包括全局项.
- **前提**：e 列出当前可能缓存的 TLB 项. 调用期间不迁移 CPU: IRQ 已屏蔽, 或禁止了抢占 (pinned).
- **保证**：执行之前缓存的翻译一条不剩. 寄存器和内存不变.
- **注意**：不迁移 CPU 这一条, 以及屏障的排序作用, 重新填充 TLB 和别的 CPU, 都同 tlb_flush_addr.

```rust
pub open spec fn tlb_flush_all_req(s: Pe, e: ISet<TlbEnt>) -> bool {
    pinned(s) && tlb_view(s, e)
}

pub open spec fn tlb_flush_all_ens(s: Pe, s2: Pe) -> bool {
    &&& settle(Pe { tlb: ISet::empty(), ev: s2.ev, ..s }, s2)
    &&& s2.ev == s.ev.push(Ev::Dsb("nshst"@)).push(Ev::TlbiAll).push(Ev::Dsb("nsh"@)).push(Ev::Isb)
    &&& quiet(s2.ev)
}
```

已证明：`tlb_flush_all_ok`。

## read_ctr

`src/arch/arm/mm/mod.rs:139`，`fn sync_dma_range`。[源码](../../routes/asm-verus/arm.rs#L1745)

```rust
asm!("mrs {}, ctr_el0", out(reg) ctr)
```

- **作用**：读 CTR_EL0, 从中取出最小数据缓存行的大小.
- **前提**：CTR_EL0 可访问.
- **保证**：返回 CTR_EL0 的值; 除输出寄存器外什么都不变. 由它算出的行大小是 4 << DminLine 字节, 在 4 到 131072 之间, 是 2 的幂 (dmin_line_ok).
- **注意**：行大小超过 4096 时后面的 assert 会 panic.
- **注意**：只在第一次执行时读, 结果供所有 CPU 使用. 若各 CPU 的最小行大小不同, 用较大的值会漏掉一些行. Arm 目前只支持单 CPU.

```rust
pub open spec fn read_ctr_req(s: Pe) -> bool {
    legal(s, CTR_EL0)
}

pub open spec fn read_ctr_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[CTR_EL0]
    &&& only_out(s, s2)
}

pub open spec fn dc_req(s: Pe, b: int, addr: u64) -> bool {
    &&& b == line_size(s)
    &&& cache_wf(s)
    &&& forall|i: int| in_line(b, addr as int, i) ==> #[trigger] s.mem.dom().contains(i)
    &&& not_lent(s, b, addr as int)
}
```

已证明：`read_ctr_ok`、`dmin_line_ok`、`lent_cache_wf`、`drift_trans`、`same_line`、`clean_drift`、`drop_drift`、`dc_pending_push`。

## dc_ivac

`src/arch/arm/mm/mod.rs:160`，`fn sync_dma_range`。[源码](../../routes/asm-verus/arm.rs#L2028)

```rust
asm!("dc ivac, {}", in(reg) vaddr, options(nostack, preserves_flags))
```

- **作用**：让地址所在的缓存行失效, 使 CPU 之后读到设备写入内存的数据.
- **前提**：整行都归调用者, 可读可写 (dc ivac 要求地址有写权限). 设备已写完, 即行内没有字节在 sw.lent 中. 行大小 b 等于 CTR_EL0 报告的最小行. 行内没有脏字节, 否则结果取决于平台.
- **保证**：发出了对这一行的失效 (记录 DcIvac). 在后面的 dsb sy 之前, 行内每个字节 CPU 读到的是旧值或主存中的值, 不确定是哪个. 主存中的这一行不变. 其他行里设备正在写的字节 (sw.lent) 不作保证. 不改条件标志, 不动栈, 所以声明的 nostack 和 preserves_flags 属实.
- **注意**：可写这一条没有单独的条件: mem 的定义域就是调用者可读可写的字节. sw.lent 是幽灵状态, 由 axiom_lend 和 axiom_take_back 改变. 没有登记的设备写入检查不出来.
- **注意**：DminLine 是各级数据缓存中最小的行. 若某一级的行更大, 一次 dc 会影响更多字节, 没有建模.
- **注意**：缓存维护操作要等随后的 dsb 才保证完成, 而循环后面没有 dsb. 所以函数返回时 CPU 仍可能读到旧数据 (dc_ivac_not_done 给出反例). 这是缺陷. 循环后若有 dsb sy, 范围内每个字节都读到主存的值 (dc_ivac_range).
- **注意**：平台可以把它做成先写回再失效, 参数 flush 表示这种情况. 有脏字节时, 写回会盖掉设备写的数据, 直接丢弃会丢失 CPU 写的数据.
- **注意**：源码没有写出"行内没有脏字节"的要求, 也没有对首尾作特殊处理. 起点向下对齐, 最后一行超出终点, 所以范围不按行对齐时, 首尾两行里范围之外 CPU 刚写的字节会丢失 (dc_ivac_loses). 空范围的起点若不对齐, 也会处理一行 (dc_empty_range).
- **注意**：DmaStream 由整页组成, 行不超过一页, 所以丢失的字节属于同一个 DmaStream. 但 DmaPool 把一个 DmaStream 切成小段分给不同的使用者, 段最小 64 字节. 行比段长时, 会丢失别的使用者的数据. 现有的 DmaPool 都用 4096 字节的段, 还不会触发.
- **注意**：DmaStream 的 map 和 alloc_uninit 没有先清理缓存, 所以交给设备时行内可能还有脏字节. 它们若在传输期间被写回, 也会盖掉设备写的数据.
- **注意**：缓存随时可能自己写回或丢弃一些行, 用 drift 表示, 参数 t 是执行时的状态.

```rust
pub open spec fn dc_ivac_req(s: Pe, b: int, addr: u64) -> bool {
    dc_req(s, b, addr) && line_clean(s, b, addr as int)
}

pub open spec fn dc_ivac_ens(s: Pe, b: int, addr: u64, s2: Pe) -> bool {
    &&& s2.ev == s.ev.push(Ev::DcIvac(addr))
    &&& drift(b, s, s2)
    // this line: old value or memory, and memory itself is unchanged
    &&& forall|i: int| in_line(b, addr as int, i) ==> #[trigger] s2.dram[i] == s.dram[i] && (s2.mem[i]
        == s.mem[i] || s2.mem[i] == s.dram[i])
}
```

已证明：`dc_ivac_ok`、`line_64`、`two_bytes_wf`、`dc_ivac_not_done`、`dc_ivac_loses`。

## dc_cvac

`src/arch/arm/mm/mod.rs:162`，`fn sync_dma_range`。[源码](../../routes/asm-verus/arm.rs#L2198)

```rust
asm!("dc cvac, {}", in(reg) vaddr, options(nostack, preserves_flags))
```

- **作用**：把地址所在缓存行的脏数据写回内存, 使不参与缓存一致性的设备能读到 CPU 写的数据.
- **前提**：整行都归调用者. 行大小 b 等于 CTR_EL0 报告的最小行. 行内没有字节正被设备写 (sw.lent).
- **保证**：发出了对这一行的写回 (记录 DcCvac). 在后面的 dsb sy 之前, 行内脏字节在主存中的值是旧值或 CPU 看到的值, 不确定是哪个. CPU 看到的脏字节不变. 没有脏字节的行在主存中不变. 其他行里设备正在写的字节不作保证. 不改条件标志, 不动栈, 所以声明的 nostack 和 preserves_flags 属实.
- **注意**：设备读完之前 CPU 不能再写这段内存. 这是对返回之后的要求, 不是执行这条指令时的条件, 所以不能写成前提. dc_cvac_range 把它写成引理的条件: 到 dsb sy 为止没有写过 (touched 为空).
- **注意**：行内只要有一个脏字节, 硬件就可能写回整行, 干净的字节也一起写回. 设备若改过同一行的其他字节, 设备写的值会被旧值盖掉 (dc_cvac_overwrites 给出反例). 参数 wb 是实际写回的字节. 首尾两行会多写回范围之外的字节.
- **注意**：循环后面没有 dsb, 所以函数返回时不保证已写回, 设备可能读到旧数据 (dc_cvac_not_done 给出反例). 这是缺陷. virtio 和 NVMe 驱动随后有 fence(SeqCst), 它编译成 dmb ish, 不是 dsb. 对不参与缓存一致性的设备, 看来不能靠它保证写回已完成.
- **注意**：循环后若有 dsb sy, 范围内每个脏字节都已写回 (dc_cvac_range).
- **注意**：缓存随时可能自己写回或丢弃一些行, 用 drift 表示, 参数 t 是执行时的状态.

```rust
pub open spec fn dc_cvac_req(s: Pe, b: int, addr: u64) -> bool {
    dc_req(s, b, addr)
}

pub open spec fn dc_cvac_ens(s: Pe, b: int, addr: u64, s2: Pe) -> bool {
    &&& s2.ev == s.ev.push(Ev::DcCvac(addr))
    &&& drift(b, s, s2)
    // this line: memory holds its old value or what the CPU sees
    &&& forall|i: int| in_line(b, addr as int, i) ==> #[trigger] s2.dram[i] == s.dram[i] || s2.dram[i]
        == s.mem[i]
}
```

已证明：`dc_cvac_ok`、`dc_cvac_not_done`、`dc_cvac_overwrites`、`line_at`、`line_of`、`dc_loop`、`dc_cvac_range`、`dc_ivac_range`、`dc_lines_cover`、`dc_empty_range`。

## set_ttbr

`src/arch/arm/mm/mod.rs:180`，`fn activate_page_table`。[源码](../../routes/asm-verus/arm.rs#L2556)

```rust
asm!(
            "msr ttbr0_el1, {ttbr}",
            "msr ttbr1_el1, {ttbr}",
            "isb",
            ttbr = in(reg) ttbr,
        )
```

- **作用**：把根页表地址同时写入 TTBR0_EL1 和 TTBR1_EL1, 然后 isb.
- **前提**：ttbr 是根页表的物理地址, 按 4096 对齐, 小于 2^48 (所以 ASID 为 0, CnP 位为 0). 新页表已写好, 本 CPU 的页表遍历能看到 (在 sw.pt 中). 正在使用的内核代码, 数据, 栈的页 (sw.live) 在新旧页表中指向相同的物理页, 否则下一条指令就取不到.
- **保证**：两个寄存器都等于 ttbr, 随后有一条 isb; 其他都不变, 内核正在用的页仍指向原来的物理页. 旧的 TLB 项还在.
- **注意**：调用者 activate_page_table 接着调用 tlb_flush_all_excluding_global. 两步合起来后, ASID 0 的非全局项都清除, 读回的根页表就是新的 (activate_whole). 两步之间不能访问用户地址.
- **注意**：写寄存器之前没有 dsb. 新页表的写入是否已对页表遍历可见, 这里没有保证, 源码也没有说明. 所以它是调用者的前提, 现有的调用者没有给出理由.
- **注意**：sw.pt 和 sw.live 是幽灵状态, 由调用者用 axiom_set_sw 声明, 不是从 mem 中的页表项算出来的. 映射的权限和内存属性没有比较.
- **注意**：第一次激活内核页表时, 旧页表是启动页表, 它用 1 GiB 的全局块映射内核代码, 新页表用较小的页或块映射同一段地址. 从写 TTBR 到后面的 tlbi vmalle1 之间, 新旧两种大小的翻译可能同时在 TLB 中. 架构要求改变块大小时先断开映射并刷新 (break-before-make), 否则可能发生 TLB 冲突异常, 或得到不确定的翻译. 这里没有先断开. Linux 换 TTBR1 时特意避开这种冲突 (cpu_replace_ttbr1 的注释). 这是读代码得出的, 没有运行验证, 规约没有建模.
- **注意**：用户和内核共用一张根页表. "用户用低半部分表项, 内核用高半部分表项"只是软件的约定. 启动代码把两边的地址宽度都设为 48 位, 所以用户页除了自己的地址, 还能从高位全为 1 的别名地址 (0xffff_0000_0000_0000 加上用户地址) 访问到. 页表项的用户权限位对别名同样有效, 启动代码也没有关闭用户态对这一半地址的访问.
- **注意**：按用户地址执行的 tlbi vaae1 不覆盖别名的 TLB 项 (user_alias 给出反例). 用户态若先访问别名, 解除映射后只刷新用户地址, 旧翻译可能还在. 按 ASID 的全部刷新可以清掉它. 这是读代码得出的, 没有运行验证.

```rust
pub open spec fn set_ttbr_req(s: Pe, ttbr: u64) -> bool {
    &&& legal(s, TTBR0_EL1)
    &&& legal(s, TTBR1_EL1)
    &&& root_ok(ttbr)
    &&& kernel_kept(s, s.sys[TTBR1_EL1], ttbr)
}

pub open spec fn set_ttbr_ens(s: Pe, ttbr: u64, s2: Pe) -> bool {
    &&& settle(emit(setsys(setsys(s, TTBR0_EL1, ttbr), TTBR1_EL1, ttbr), Ev::Isb), s2)
    &&& kernel_kept(s2, s.sys[TTBR1_EL1], s2.sys[TTBR1_EL1])
}
```

已证明：`set_ttbr_ok`、`user_alias`、`activate_whole`。

## read_ttbr

`src/arch/arm/mm/mod.rs:196`，`fn current_page_table_paddr`。[源码](../../routes/asm-verus/arm.rs#L2692)

```rust
asm!(
            "mrs {ttbr}, ttbr0_el1",
            ttbr = out(reg) ttbr,
        )
```

- **作用**：读 TTBR0_EL1, 得到当前根页表的物理地址.
- **前提**：TTBR0_EL1 是 set_ttbr 写入的形式: ASID 为 0, CnP 为 0, 按 4096 对齐. 启动代码写入的值也要满足.
- **保证**：返回 TTBR0_EL1 的值, 它就是根页表的物理地址; 除输出寄存器外什么都不变.
- **注意**：代码只用 debug_assert 检查 ASID. 发布版里若格式不对, 会直接返回错误的地址.

```rust
pub open spec fn read_ttbr_req(s: Pe) -> bool {
    legal(s, TTBR0_EL1) && root_ok(s.sys[TTBR0_EL1])
}

pub open spec fn read_ttbr_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[TTBR0_EL1]
    &&& root_ok(ret)
    &&& only_out(s, s2)
}
```

已证明：`read_ttbr_ok`。

## memcpy_fallible

`src/arch/arm/mm/util.rs:3`，`memcpy_fallible.S`。[源码](../../routes/asm-verus/arm_sys.rs#L123)

- **作用**：逐字节复制 size 字节. 源或目的可以是用户内存. 遇到处理不了的缺页就停下, 返回还没有复制的字节数.
- **前提**：源和目的各自是下面三种之一: 调用者拥有的内核内存; 映射好的共享内核内存 (如 MMIO, 与用户或设备共用的页); 整个在用户空间. 若有用户地址, 陷入向量已设好, 缺页处理程序已注册 (sw.faults), 这样陷入处理程序才会查异常表.
- **保证**：返回值 r <= size, 恰好前 size - r 个字节被复制, 其余内存不变. 目的的第 j 个字节是第 j 次循环读到的值. 两边都是内核地址时 r = 0. 都归调用者且不重叠时, 目的内容等于源原来的内容. 只改动 x0 到 x3.
- **保证**：两边都是内核地址时, 系统寄存器, 浮点寄存器和 TLB 不变. 有一边在用户空间时可能缺页, 这时只保证 DAIF, PAN, VBAR, 页表根, TPIDR_EL1 等不变; ESR, FAR, ELR, SPSR, 浮点寄存器, TLB, sw.pt 可能改变. 只有一个 CPU (sw.alone), 或 IRQ 已屏蔽, 或禁止了抢占时, 还保证没有换 CPU.
- **保证**：若 PSTATE.PAN = 1 且有一边在用户空间, 则一个字节也复制不了, r = size.
- **注意**：汇编文件开头要求源和目的的虚拟地址不重叠, 但 mm/io 的文档允许重叠 (只说结果没有保证), 而且安全接口 VmSpace::reader_writer 加 read_fallible 就能以 dst = src 调到这里. 所以前提里不要求不重叠. 重叠时按从低到高逐字节复制, 后面读到的可能是前面写入的值.
- **注意**：缺页处理返回后页表根不变, 靠内核在任务切换后重新激活同一个 VmSpace. 与缺页无关的中断没有建模.
- **注意**：代码没有清除 PAN, 也没有用 ldtr/sttr. 启动代码把 SCTLR_EL1.SPAN 设为 0, 所以在实现了 FEAT_PAN 的 CPU 上, 从用户态陷入后 PAN = 1, 访问用户内存总是失败 (或反复缺页, 不返回). 见 pan_breaks_user_access.
- **注意**：用户内存随时可能被别的线程改写, 所以从用户读到的内容只知道是"某个时刻的值", 写到用户的内容不作保证.
- **注意**：缺页处理成功后重试同一条指令, 对规约没有影响. 后变址只在访问成功时更新基址. 处理程序可能睡眠, 那是陷入入口规约的事.

```rust
pub open spec fn memcpy_fallible_req(s: Pe, dst: u64, src: u64, n: u64) -> bool {
    &&& no_user_owned(s.mem)
    &&& dst + n <= u64::MAX && src + n <= u64::MAX
    &&& accessible(s.mem, dst as int, n as int)
    &&& accessible(s.mem, src as int, n as int)
    &&& dst < max_user() || src < max_user() ==> can_recover(s)
}

pub open spec fn memcpy_fallible_ens(s: Pe, dst: u64, src: u64, n: u64, ret: u64, s2: Pe) -> bool {
    let user = dst < max_user() || src < max_user();
    &&& ret <= n
    &&& landed(s, user, Pe { x: s2.x, mem: s2.mem, ..s }, s2)
    &&& only_regs(s.x, s2.x, iset![0int, 1, 2, 3])
    &&& mem_frame(s.mem, s2.mem, dst as int, n - ret)
    // byte j of the destination is what iteration j loaded
    &&& exists|obs: spec_fn(int) -> u8| #[trigger]
        obs_ok(s.mem, dst as int, src as int, (n - ret) as nat, obs) && s2.mem == copied(
            s.mem,
            dst as int,
            (n - ret) as nat,
            obs,
        )
    &&& !user ==> ret == 0
    &&& owns(s.mem, dst as int, n as int) && owns(s.mem, src as int, n as int) && disjoint(
        dst as int,
        src as int,
        n as int,
    ) ==> ret == 0 && forall|j: int| 0 <= j < n ==> #[trigger] s2.mem[dst + j] == s.mem[src + j]
    &&& (dst < max_user() || src < max_user()) && s.sys[PAN] != 0 ==> ret == n
}
```

已证明：`memcpy_iter_ok`、`memcpy_fallible_ok`。

## memset_fallible

`src/arch/arm/mm/util.rs:4`，`memset_fallible.S`。[源码](../../routes/asm-verus/arm_sys.rs#L291)

- **作用**：把 size 个字节逐个设为 value. 目的可以是用户内存. 遇到处理不了的缺页就停下, 返回还没有写的字节数.
- **前提**：目的是调用者拥有的内核内存, 映射好的共享内核内存, 或整个在用户空间. 若有用户地址, 陷入向量已设好, 缺页处理程序已注册 (sw.faults), 这样陷入处理程序才会查异常表.
- **保证**：返回值 r <= size, 恰好前 size - r 个字节被写成 value, 其余内存不变. 目的是内核地址时 r = 0. 只改动 x0 和 x2.
- **保证**：目的是内核地址时其他状态不变; 在用户空间时可能缺页, 系统寄存器和浮点寄存器只有与 memcpy_fallible 相同的保证.
- **保证**：若 PSTATE.PAN = 1 且目的在用户空间, 则 r = size.
- **注意**：代码没有处理 PAN, 后果与 memcpy_fallible 相同.

```rust
pub open spec fn memset_fallible_req(s: Pe, dst: u64, n: u64) -> bool {
    &&& no_user_owned(s.mem)
    &&& dst + n <= u64::MAX
    &&& accessible(s.mem, dst as int, n as int)
    &&& dst < max_user() ==> can_recover(s)
}

pub open spec fn memset_fallible_ens(s: Pe, dst: u64, v: u8, n: u64, ret: u64, s2: Pe) -> bool {
    &&& ret <= n
    &&& landed(s, dst < max_user(), Pe { x: s2.x, mem: s2.mem, ..s }, s2)
    &&& only_regs(s.x, s2.x, iset![0int, 2])
    &&& mem_frame(s.mem, s2.mem, dst as int, n - ret)
    &&& dst >= max_user() ==> ret == 0
    &&& owns(s.mem, dst as int, n as int) ==> ret == 0 && forall|i: int|
        dst <= i < dst + n ==> #[trigger] s2.mem[i] == v
    &&& dst < max_user() && s.sys[PAN] != 0 ==> ret == n
}

pub open spec fn atomic_req(s: Pe, p: u64) -> bool {
    &&& no_user_owned(s.mem)
    &&& p % 4 == 0
    &&& accessible(s.mem, p as int, 4)
    &&& p < max_user() ==> can_recover(s)
}
```

已证明：`memset_iter_ok`、`memset_fallible_ok`。

## atomic_load_fallible

`src/arch/arm/mm/util.rs:6`，`atomic_load_fallible.S`。[源码](../../routes/asm-verus/arm_sys.rs#L426)

- **作用**：原子地读一个 32 位值, 零扩展后返回. 缺页且处理不了时返回全 1 (u64::MAX).
- **前提**：地址按 4 字节对齐; 是调用者拥有的内核内存, 映射好的共享内核内存, 或在用户空间. 若有用户地址, 陷入向量已设好, 缺页处理程序已注册 (sw.faults), 这样陷入处理程序才会查异常表.
- **保证**：返回 u64::MAX 表示缺页失败, 否则返回值小于 2^32, 是该地址某个时刻的值. 两种情况不会混淆. 内存不变, 只改动 x0. 是内核地址时一定成功, 其他状态也不变; 在用户空间时系统寄存器和浮点寄存器只有与 memcpy_fallible 相同的保证.
- **保证**：若 PSTATE.PAN = 1 且地址在用户空间, 则返回 u64::MAX.
- **注意**：内存序是 Relaxed, 不与其他访问建立先后关系. 代码没有处理 PAN, 后果与 memcpy_fallible 相同.

```rust
pub open spec fn atomic_load_fallible_req(s: Pe, p: u64) -> bool {
    atomic_req(s, p)
}

pub open spec fn atomic_load_fallible_ens(s: Pe, p: u64, ret: u64, s2: Pe) -> bool {
    &&& ret == u64::MAX || (ret <= u32::MAX && sees(s, p, ret as u32))
    &&& p >= max_user() ==> ret != u64::MAX
    &&& p < max_user() && s.sys[PAN] != 0 ==> ret == u64::MAX
    &&& landed(s, p < max_user(), Pe { x: s2.x, ..s }, s2)
    &&& only_regs(s.x, s2.x, iset![0int])
}
```

已证明：`atomic_load_fallible_ok`、`atomic_witness`。

## atomic_cmpxchg_fallible

`src/arch/arm/mm/util.rs:7`，`atomic_cmpxchg_fallible.S`。[源码](../../routes/asm-verus/arm_sys.rs#L504)

- **作用**：用 ldxr/stxr 循环实现 32 位比较并交换. 返回交换前的值 (零扩展), 缺页且处理不了时返回全 1.
- **前提**：地址按 4 字节对齐; 是调用者拥有的内核内存, 映射好的共享内核内存, 或在用户空间; 映射成普通回写内存, 不是设备内存. 若有用户地址, 陷入向量已设好, 缺页处理程序已注册 (sw.faults), 这样陷入处理程序才会查异常表.
- **保证**：返回 u64::MAX 表示缺页失败, 此时内存没有被本函数改动. 否则返回值小于 2^32, 是旧值; 旧值等于 old_val 时内存变为 new_val, 否则不变. 两种情况不会混淆. 只改动 x0, x4, x5 和条件标志. 系统寄存器和浮点寄存器的保证与 atomic_load_fallible 相同.
- **保证**：若 PSTATE.PAN = 1 且地址在用户空间, 则返回 u64::MAX.
- **注意**：对设备内存执行 ldxr/stxr 是否可用由实现决定, 可能直接报错. OSTD 可以把设备内存映射进用户空间 (map_iomem), atomic_compare_exchange 没有检查这一点.
- **注意**：RISC-V 版本返回符号扩展的值, 会与失败混淆. 这里 mov w0, w4 会清除高 32 位, 没有这个问题.
- **注意**：内存序是 Relaxed. stxr 失败时重试, 因此不会因为伪失败而返回. 循环是否终止取决于硬件, 规约只描述返回的情形.
- **注意**：stxr 缺页后重试时, 架构规定异常返回会清除本地独占监视器 (ClearExclusiveLocal), 于是 stxr 失败并从 ldxr 重来. 独占监视器没有建模. PAN 的后果与 memcpy_fallible 相同.

```rust
pub open spec fn atomic_cmpxchg_fallible_req(s: Pe, p: u64) -> bool {
    &&& atomic_req(s, p)
    &&& owns(s.mem, p as int, 4) || normal_wb(p as int, 4)
}

pub open spec fn atomic_cmpxchg_fallible_ens(
    s: Pe,
    p: u64,
    old_val: u32,
    new_val: u32,
    ret: u64,
    s2: Pe,
) -> bool {
    &&& landed(s, p < max_user(), Pe { x: s2.x, mem: s2.mem, nzcv: s2.nzcv, ..s }, s2)
    &&& only_regs(s.x, s2.x, iset![0int, 4, 5])
    &&& mem_frame(s.mem, s2.mem, p as int, 4)
    &&& ret == u64::MAX || ret <= u32::MAX
    &&& ret == u64::MAX ==> s2.mem == s.mem
    &&& p >= max_user() ==> ret != u64::MAX
    &&& p < max_user() && s.sys[PAN] != 0 ==> ret == u64::MAX
    &&& owns(s.mem, p as int, 4) ==> {
        let v = rd(s.mem, p as int, 4);
        &&& ret == v
        &&& rd(s2.mem, p as int, 4) == (if v == old_val { new_val as nat } else { v })
    }
}
```

已证明：`cmpxchg_iter_ok`、`atomic_cmpxchg_fallible_ok`。

## read_cntfrq

`src/arch/arm/mod.rs:76`，`fn tsc_freq`。[源码](../../routes/asm-verus/arm.rs#L2741)

```rust
asm!("mrs {}, cntfrq_el0", out(reg) cntfrq)
```

- **作用**：读 CNTFRQ_EL0, 得到计数器的频率 (Hz).
- **前提**：CNTFRQ_EL0 可访问, 固件已把计数器的实际频率 counter_hz() 写进去.
- **保证**：返回计数器的实际频率, 即 CNTFRQ_EL0 的值; 除输出寄存器外什么都不变.
- **注意**：CNTFRQ_EL0 只是固件写入的一个数, 硬件不检查它, 代码也没有检查. 若小于 TIMER_FREQ, 时钟步长算出来是 0, 时钟中断会不停触发; 若是其他错误的值, 时钟周期就不对.

```rust
pub open spec fn read_cntfrq_req(s: Pe) -> bool {
    legal(s, CNTFRQ_EL0) && s.sys[CNTFRQ_EL0] == counter_hz()
}

pub open spec fn read_cntfrq_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[CNTFRQ_EL0]
    &&& ret == counter_hz()
    &&& only_out(s, s2)
}
```

已证明：`read_cntfrq_ok`。

## read_cntvct

`src/arch/arm/mod.rs:86`，`fn read_tsc`。[源码](../../routes/asm-verus/arm.rs#L2788)

```rust
asm!("mrs {}, cntvct_el0", out(reg) cntvct)
```

- **作用**：读虚拟计数器 CNTVCT_EL0, 当作时间戳.
- **前提**：CNTVCT_EL0 可访问.
- **保证**：返回值不小于本 CPU 上一次读到的值. 除输出寄存器外, 通用寄存器和内存都不变.
- **注意**：寄存器说明规定, 对 CNTVCT_EL0 的各次读取按程序顺序执行. 这里还假设虚拟偏移不变, 计数没有回绕.
- **注意**：状态中的 CNTVCT_EL0 是下一次读取的下界, 不是当前值.
- **注意**：前面没有 isb, 硬件可能提前执行这次读取, 所以规约不说它与其他指令的先后. 这不影响内存安全, 但用它给一段代码计时可能不准.

```rust
pub open spec fn read_cntvct_req(s: Pe) -> bool {
    legal(s, CNTVCT_EL0)
}

pub open spec fn read_cntvct_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret >= s.sys[CNTVCT_EL0]
    &&& settle(Pe { x: s2.x, ..setsys(s, CNTVCT_EL0, ret) }, s2)
    &&& s2.x[SP] == s.x[SP]
}
```

已证明：`read_cntvct_ok`、`read_cntvct_twice`。

## enable_fpu

`src/arch/arm/mod.rs:107`，`fn enable_cpu_features`。[源码](../../routes/asm-verus/arm.rs#L2850)

```rust
asm!(
            "mov {tmp}, #(3 << 20)",
            "msr cpacr_el1, {tmp}",
            "isb",
            tmp = out(reg) _,
        )
```

- **作用**：把 CPACR_EL1 设为 3 << 20, 使 EL0 和 EL1 的浮点与 SIMD 指令不再陷入.
- **前提**：CPACR_EL1 可访问.
- **保证**：CPACR_EL1 = 0x300000, 即 FPEN 为 0b11, 其他位都写成 0; 随后有一条 isb. 只改动 tmp.
- **注意**：是整体写入, 不保留旧值. 其他功能 (例如 SVE) 的访问位也写成 0, 源码没有说明.

```rust
pub open spec fn enable_fpu_req(s: Pe) -> bool {
    legal(s, CPACR_EL1)
}

pub open spec fn enable_fpu_ens(s: Pe, s2: Pe) -> bool {
    &&& settle(Pe { x: s2.x, ..emit(setsys(s, CPACR_EL1, 0x30_0000), Ev::Isb) }, s2)
    &&& s2.x[SP] == s.x[SP]
    &&& (s2.sys[CPACR_EL1] >> 20) & 3 == 3  // FPEN
}
```

已证明：`enable_fpu_ok`。

## enable_el0_counter

`src/arch/arm/mod.rs:121`，`fn enable_cpu_features`。[源码](../../routes/asm-verus/arm.rs#L2900)

```rust
asm!(
            "mov {tmp}, #(1 << 1)",
            "msr cntkctl_el1, {tmp}",
            "isb",
            tmp = out(reg) _,
        )
```

- **作用**：把 CNTKCTL_EL1 设为 2, 允许用户态读虚拟计数器和频率寄存器.
- **前提**：CNTKCTL_EL1 可访问.
- **保证**：CNTKCTL_EL1 = 2, 即 EL0VCTEN 为 1, 其他位都写成 0; 随后有一条 isb. 只改动 tmp.
- **注意**：其他位为 0, 所以没有允许用户态读物理计数器或访问定时器的控制寄存器.

```rust
pub open spec fn enable_el0_counter_req(s: Pe) -> bool {
    legal(s, CNTKCTL_EL1)
}

pub open spec fn enable_el0_counter_ens(s: Pe, s2: Pe) -> bool {
    &&& settle(Pe { x: s2.x, ..emit(setsys(s, CNTKCTL_EL1, 2), Ev::Isb) }, s2)
    &&& s2.x[SP] == s.x[SP]
}
```

已证明：`enable_el0_counter_ok`。

## psci_call

`src/arch/arm/power.rs:68`，`fn asm_smccc`。[源码](../../routes/asm-verus/arm.rs#L2969)

```rust
asm!(
                $insn,
                in("w0") $func_id,
                lateout("x0") _, out("x1") _, out("x2") _, out("x3") _, out("x4") _, out("x5") _,
                out("x6") _, out("x7") _, out("x8") _, out("x9") _, out("x10") _, out("x11") _,
                out("x12") _, out("x13") _, out("x14") _, out("x15") _, out("x16") _, out("x17") _,
            )
```

- **作用**：用 smc 或 hvc 请求固件关机 (SYSTEM_OFF) 或重启 (SYSTEM_RESET).
- **前提**：固件响应的指令就是 smc 参数指明的那条 (smc 或 hvc). 功能号是这两个之一. 固件实现了 PSCI, 并遵守 SMC 调用约定 v1.0.
- **保证**：成功时不返回. 若返回, 说明请求没有成功: 固件收到了这个功能号, x0 到 x17 和条件标志可能改变, x18 到 x30, 栈指针, 内存不变. 会改变的寄存器都声明了.
- **注意**：返回后 x0 中的错误码被丢弃. poweroff 和 restart 在返回后打印错误, 再停下 CPU, 不会继续运行.
- **注意**："成功时不返回"和"固件不改其他状态"都是对固件的信任, 无法从汇编证明. 它们是前提中"遵守约定" (Firmware 的 psci) 的含义: 固件不遵守约定时, 转写对调用后的状态什么也不说.
- **注意**：汇编没有声明浮点寄存器被改动. 这是对的: SMC 调用约定 (DEN0028B 2.8 节) 规定 smc 和 hvc 保留全部 SIMD 和浮点寄存器.
- **注意**：在 power::init 之前, 或设备树中没有合适的 PSCI 节点时, 函数什么都不做就返回.

```rust
pub open spec fn psci_call_req(f: Firmware, smc: bool, func: u32) -> bool {
    &&& f.smc == smc && f.psci
    &&& func == SYSTEM_OFF || func == SYSTEM_RESET
}

pub open spec fn psci_call_ens(s: Pe, f: Firmware, func: u32, s2: Pe, f2: Firmware) -> bool {
    &&& f2 == (Firmware { calls: f.calls.push(func), ..f })
    &&& settle(Pe { x: s2.x, nzcv: s2.nzcv, ..s }, s2)
    &&& forall|r: int| 18 <= r <= 31 ==> #[trigger] s2.x[r] == s.x[r]
}
```

已证明：`psci_call_ok`、`ctl_bits`。

## context_switch

`src/arch/arm/task/mod.rs:7`，`switch.S`。[源码](../../routes/asm-verus/arm_sys.rs#L880)

- **作用**：把当前任务的 x19 到 x29, sp, x30 存进 cur, 再从 nxt 装入这些寄存器并跳到其中的 x30. first_context_switch 只做后一半. kernel_task_entry_wrapper 只是用 bl 调用 kernel_task_entry 的栈底.
- **前提**：cur 和 nxt 两块 104 字节的上下文都归调用者, 互不重叠; 中断已关; nxt 里保存的是一个可以恢复的任务.
- **保证**：cur 里是切换前的寄存器; 切换后的寄存器来自 nxt; 其他内存和系统寄存器 (包括 TPIDR_EL1) 都不变.
- **保证**：任务被切走后, 只要上下文没有被改, 再切回来时 x19 到 x30 和 sp 与切走前完全相同 (switch_roundtrip).
- **注意**："nxt 可以恢复" 是高阶的: x30 指向的代码从那个栈继续执行必须安全. 这里的规约只管寄存器和内存. Rust 一侧怎样用线性令牌表达这一点, 见 routes/switch-spec/switch.rs.
- **注意**：函数在另一个任务的栈上返回, 所以没有为它写可执行的桩, 以免被误当作普通函数调用.
- **注意**：x0, x1, x2 也被改动, 它们是调用者保存的. AAPCS64 要求保存的 v8 到 v15 低 64 位没有保存, 依赖内核用 softfloat 目标编译. x18 也不保存.

```rust
pub open spec fn context_switch_req(s: Pe, nxt: u64, cur: u64) -> bool {
    &&& s.sys[DAIF] & DAIF_I != 0
    &&& owns(s.mem, cur as int, CTX_SIZE)
    &&& owns(s.mem, nxt as int, CTX_SIZE)
    &&& cur + CTX_SIZE <= u64::MAX && nxt + CTX_SIZE <= u64::MAX
    &&& apart(nxt as int, CTX_SIZE, cur as int, CTX_SIZE)
}

pub open spec fn context_switch_ens(s: Pe, nxt: u64, cur: u64, s2: Pe) -> bool {
    &&& same_but_x_mem(s, s2)
    &&& only_regs(s.x, s2.x, switch_regs())
    &&& mem_frame(s.mem, s2.mem, cur as int, CTX_SIZE)
    &&& holds_regs(s2.mem, cur as int, s.x, ctx_slots(SP))
    &&& holds_regs(s.mem, nxt as int, s2.x, ctx_slots(SP))  // includes the new x30, i.e. the next pc
}
```

已证明：`ctx_slots_ok`、`first_context_switch_ok`、`context_switch_ok`、`switch_roundtrip`。

## enable_timer

`src/arch/arm/timer/mod.rs:106`。[源码](../../routes/asm-verus/arm.rs#L3069)

```rust
asm!(
            // IMASK,  bit [1]:  0 - Timer interrupt is not masked.
            // ENABLE, bit [0]:  1 - Timer enabled.
            "mov {tmp}, #1",
            "msr cntv_ctl_el0, {tmp}",
            tmp = out(reg) _,
        )
```

- **作用**：把 CNTV_CTL_EL0 设为 1: 打开虚拟定时器, 不屏蔽它的中断.
- **前提**：CNTV_CTL_EL0 可访问. 定时器的中断线已映射, 回调已注册 (sw.timer_irq).
- **保证**：ENABLE 为 1, IMASK 为 0. 若 IRQ 已屏蔽, CNTV_CVAL_EL0 不变, 所以计数到达它时就产生中断. 通用寄存器只改动 tmp, 内存不变.
- **注意**：sw.timer_irq 是幽灵状态, 由调用者用 axiom_set_sw 声明. init_impl 在这条指令之前先映射中断线, 再注册回调. 若没有映射, 中断到来时 claim_interrupt 会直接结束它, 时钟不走.
- **注意**：CNTV_CTL_EL0 的 ISTATUS 位由硬件给出, 规约不说它是什么.
- **注意**：这时 CNTV_CVAL_EL0 还没有设置, 里面是什么都可能, 所以中断可能立即挂起 (enable_timer_early). 随后的 set_next_timer 写入未来的时刻会撤销它. timer::init 在内核第一次开中断之前调用, 所以这个中断会先挂起. 引导程序若没有屏蔽 IRQ, 只是提前进一次回调, 因为回调和 COUNTER_VAL 都已设好.
- **注意**：后面没有 isb, 生效的时刻没有保证.

```rust
pub open spec fn enable_timer_req(s: Pe) -> bool {
    legal(s, CNTV_CTL_EL0) && s.sw.timer_irq
}

pub open spec fn enable_timer_ens(s: Pe, s2: Pe) -> bool {
    &&& settle(Pe { x: s2.x, ..setsys(s, CNTV_CTL_EL0, 1) }, s2)
    &&& s2.x[SP] == s.x[SP]
    // with IRQs on, the callback may already have run and moved CVAL
    &&& irq_masked(s) ==> forall|now: u64| #[trigger]
        timer_fires(s2, now) <==> now >= s.sys[CNTV_CVAL_EL0]
}
```

已证明：`enable_timer_ok`、`enable_timer_early`。

## set_timer_cval

`src/arch/arm/timer/mod.rs:137`，`fn set_next_timer`。[源码](../../routes/asm-verus/arm.rs#L3139)

```rust
asm!(
            "msr cntv_cval_el0, {new_val}",
            new_val = in(reg) new_val,
        )
```

- **作用**：把下一次时钟中断的时刻写入 CNTV_CVAL_EL0.
- **前提**：CNTV_CVAL_EL0 可访问.
- **保证**：若 IRQ 已屏蔽, CNTV_CVAL_EL0 等于写入的值, 计数到达这个时刻之前不会产生中断, 所以写入未来的时刻会撤销当前的中断. 若没有屏蔽, 时钟中断可能紧接着又改写它, 这两点都不保证. 现有的两处调用都屏蔽了 IRQ. 定时器的开关和屏蔽位, 通用寄存器, 内存都不变.
- **注意**：CNTV_TVAL_EL0 和 ISTATUS 位会随之改变, 规约对它们不作保证.
- **注意**：前面对 COUNTER_VAL 先读后写, 屏蔽 IRQ 时才不会被另一次时钟中断打断. 这是外层函数的要求, 不是这条指令的.
- **注意**：新时刻是旧时刻加固定步长, 不看当前计数. 处理迟了一个步长以上时, 新时刻已经过去, 中断会立即再次触发, 直到追上.
- **注意**：后面没有 isb, 生效的时刻没有保证.

```rust
pub open spec fn set_timer_cval_req(s: Pe) -> bool {
    legal(s, CNTV_CVAL_EL0)
}

pub open spec fn set_timer_cval_ens(s: Pe, when: u64, s2: Pe) -> bool {
    &&& settle(setsys(s, CNTV_CVAL_EL0, when), s2)
    &&& irq_masked(s) ==> s2.sys[CNTV_CVAL_EL0] == when && forall|now: u64|
        now < when ==> !#[trigger] timer_fires(s2, now)
}
```

已证明：`set_timer_cval_ok`、`timer_start_ok`。

## trap

`src/arch/arm/trap/trap.rs:42`，`trap.S`。[源码](../../routes/asm-verus/arm_sys.rs#L1044)

- **作用**：trap.S 是所有陷入的入口, 也包含进入用户态的 run_user. run_user 保存内核寄存器, 装入用户寄存器, eret 进入用户态, 并让 SP_EL1 停在上下文的末尾. 用户态发生陷入时, 入口从那里往下压栈, 正好把用户寄存器存回上下文, 然后恢复内核寄存器, 从 run_user 返回. 内核态发生陷入时, 入口在当前栈上存一个 TrapFrame, 调用 trap_handler, 再恢复.
- **前提 (run_user)**：上下文 (38 个字) 和栈顶下方 96 字节归调用者, 互不重叠; 用户上下文的 spsr 满足 M[4:0] = 0 (AArch64 EL0), I = 0; 中断已关; 当前是 EL1h.
- **前提 (内核态陷入)**：从 EL1h 陷入, 栈下方至少有 304 字节可写; 陷入时硬件已屏蔽全部中断.
- **前提 (两者)**：VBAR_EL1 指向 __vectors; SCTLR_EL1.SA = 0, 或者 sp 和上下文都按 16 字节对齐. run_user 还要求分页已打开 (SCTLR_EL1.M = 1), 否则用户态能访问全部物理内存; 并要求 SCTLR_EL1.UMA = 0, 否则用户态能自己屏蔽中断.
- **保证 (用户态往返)**：run_user 返回时 sp, x19 到 x30, TPIDR_EL1, VBAR_EL1 和页表根与调用前相同; 上下文里是陷入时的全部用户寄存器, SP_EL0, TPIDR_EL0, elr, spsr 和陷入编号; 浮点寄存器仍是用户的; DAIF 全部屏蔽; PAN 的值由 SPAN 决定 (pan_at_entry); 上下文和 96 字节栈空间以外的内存不变.
- **保证 (用户态往返)**：进入用户态时的通用寄存器, sp, TPIDR_EL0, elr, spsr 就是上下文里的值, 浮点寄存器是调用 run_user 时的值 (user_entered).
- **保证 (用户态往返)**：前提在返回后仍然成立, 所以可以反复调用, 中间也可以保存和恢复浮点状态 (user_loop_composes).
- **保证 (内核态往返)**：只要 trap_handler 不改 TrapFrame, 并且返回时中断是关的, 执行 eret 之前 x0 到 x30, sp, elr, spsr, TPIDR_EL1 与刚陷入时相同. eret 之后 pc, 条件标志, 中断屏蔽位和 PAN 与被打断时相同 (kernel_trap_transparent). 处理程序若改了 TrapFrame 的 elr, 就从新地址继续, 异常表靠这一点工作.
- **注意**：用户态期间的假设写在 user_ran 里: 用户代码不能改动内核内存, SP_EL1 和特权寄存器, 只能经陷入离开. 它是关于硬件隔离和页表的公理, 没有证明.
- **注意**：M = 0, I = 0 这个前提在调用 run_user 处没有写成 Safety 注释. 目前靠 spsr 初值为 0 且 set_process_state 只放行 NZCV, SS, IL 来保证. M 若指定 EL1, eret 会以内核权限跳到用户给的地址; 若指定 AArch32, 下次陷入的来源是 3, 会走内核分支.
- **注意**：内核态陷入返回时, TPIDR_EL1 恢复为陷入前的值. 处理程序睡眠后若迁移到别的 CPU, 它就指向错误的 CPU (已知缺陷, 目前 ARM 只支持单核, 不会触发). 见 kernel_trap_stale_tpidr.
- **注意**：改动 TrapFrame 的 sp 字段不起作用, 返回时 sp 总是帧地址加 304. __reserved 字段没有写入, Rust 读到的是栈上的旧值.
- **注意**：陷入时硬件是否设置 PAN 取决于 SCTLR_EL1.SPAN, 入口代码不清除它. 见 pan_breaks_user_access.
- **注意**：RawUserContext 只有 8 字节对齐, run_user 却把 sp 指向它, 所以依赖启动代码写的 SA = 0. 打开 SA 后要给它加上 16 字节对齐.
- **注意**：启动代码把 SCTLR_EL1 的 EIS 和 EOS 也写成 0. 在实现了 FEAT_ExS 的 CPU 上, 陷入和 eret 因此不再同步上下文, 而代码在 msr 之后没有 isb. 规约没有考虑这种情况.
- **注意**：run_user 返回后 x18 是用户的值, 没有恢复. 内核的 softfloat 目标把它当作普通的调用者保存寄存器.
- **注意**：来源为 0 (EL1t) 的陷入也走内核分支, 但那时存下的 sp 不是被打断的 sp. run_user 切换 sp 之后若发生 SError 或 FIQ, 状态会被破坏, 这里没有建模.

```rust
pub open spec fn run_user_req(s: Pe, ctx: u64) -> bool {
    let sp = s.x[SP];
    &&& trap_legal(s)
    &&& s.sys[VBAR_EL1] == vectors_addr()
    &&& s.sys[SPSEL] == 1  // EL1h, so that x[SP] is SP_EL1
    &&& s.sys[SCTLR_EL1] & SCTLR_M != 0  // else user code reaches all of physical memory
    &&& s.sys[SCTLR_EL1] & SCTLR_UMA == 0
    &&& sp_ok(s, sp) && sp_ok(s, ctx)
    &&& s.sys[DAIF] & DAIF_I != 0
    &&& sp >= KSAVE
    &&& owns(s.mem, sp - KSAVE, KSAVE)
    &&& owns(s.mem, ctx as int, FRAME_SIZE)
    &&& ctx + FRAME_SIZE <= u64::MAX
    &&& apart(sp - KSAVE, KSAVE, ctx as int, FRAME_SIZE)
    &&& user_ctx_ok(s.mem, ctx as int)
}

pub open spec fn run_user_ens(s: Pe, ctx: u64, u: Pe, t: Pe, kind: u64, s2: Pe) -> bool {
    let k = s.x[SP] - KSAVE;
    &&& user_entered(s, ctx as int, u) && user_ran(u, t)
    &&& s2.x[SP] == s.x[SP]
    &&& forall|r: int| 19 <= r <= 30 ==> #[trigger] s2.x[r] == s.x[r]
    &&& s2.cpu == s.cpu && s2.sw == s.sw
    &&& s2.sys == t.sys
    &&& s2.sys.dom() == s.sys.dom()
    &&& forall|c: int| kept_sys(c) ==> #[trigger] s2.sys[c] == s.sys[c]
    &&& s2.sys[DAIF] == SPSR_DAIF
    &&& s2.sys[PAN] == pan_at_entry(s.sys[SCTLR_EL1], rd64(s.mem, ctx + 24))
    &&& s2.v == t.v  // still the user's, for FpuContext::save; FPSR and FPCR are in sys
    &&& fpu_wf(s) ==> fpu_wf(s2)
    &&& cache_wf(s) ==> cache_wf(s2)
    &&& holds_frame(
        s2.mem,
        ctx as int,
        t.x,
        trap_num(2, kind),
        t.sys[ELR_EL1],
        t.sys[SPSR_EL1],
        t.sys[SP_EL0],
        t.sys[TPIDR_EL0],
    )
    &&& user_ctx_ok(s2.mem, ctx as int)
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|i: int|
        !(k <= i < k + KSAVE) && !(ctx <= i < ctx + FRAME_SIZE) ==> #[trigger] s2.mem[i]
            == s.mem[i]
}

pub open spec fn kernel_trap_req(t: Pe) -> bool {
    &&& trap_legal(t)
    &&& t.sys[VBAR_EL1] == vectors_addr()
    &&& t.sys[DAIF] == SPSR_DAIF
    &&& sp_ok(t, t.x[SP])
    &&& t.x[SP] >= FRAME_SIZE
    &&& owns(t.mem, t.x[SP] - FRAME_SIZE, FRAME_SIZE)
}

pub open spec fn kernel_trap_ens(t: Pe, source: u64, kind: u64, ra: u64, h: Pe) -> bool {
    let f = t.x[SP] - FRAME_SIZE;
    &&& h.x[0] == f && h.x[SP] == f && h.x[LR] == ra
    &&& h.sys == t.sys && h.v == t.v
    &&& only_regs(t.x, h.x, iset![0int, 1, 2, LR, SP])
    &&& cache_wf(t) ==> cache_wf(h)
    &&& mem_frame(t.mem, h.mem, f, FRAME_SIZE)
    &&& holds_frame(
        h.mem,
        f,
        t.x,
        trap_num(source, kind),
        t.sys[ELR_EL1],
        t.sys[SPSR_EL1],
        t.x[SP],
        t.sys[TPIDR_EL1],
    )
}
```

已证明：`general_slots_ok`、`kstack_slots_ok`、`trap_return_ok`、`run_user_ok`、`trap_save_ok`、`trap_num_source`、`trap_ok`、`user_trap_exists`、`user_trap_branch`、`kernel_trap_exists`、`kernel_trap_ok`、`kernel_trap_roundtrip`、`kernel_trap_transparent`、`kernel_trap_stale_tpidr`、`pan_breaks_user_access`、`user_loop_step`。

## set_vbar

`src/arch/arm/trap/trap.rs:59`，`fn init_on_cpu`。[源码](../../routes/asm-verus/arm.rs#L3206)

```rust
asm!("msr vbar_el1, {}", in(reg) __vectors as *const () as usize)
```

- **作用**：把 VBAR_EL1 设为异常向量表 __vectors 的地址.
- **前提**：VBAR_EL1 可访问; 向量表按 2048 字节对齐 (trap.S 里有 .balign 2048). 本 CPU 上还没有设置过 (sw.vec 为假), 所以只调用一次. D, A, I, F 全部屏蔽, 所以之前和执行时都不会有中断或 SError 进来.
- **保证**：VBAR_EL1 等于向量表地址, 低 11 位为 0; 记下已经设置过 (sw.vec), 其他都不变.
- **注意**："在任何陷入之前"还包括同步异常, 例如缺页. 会不会有同步异常取决于之前执行的代码, 不是一个状态能说明的, 所以前提里只有屏蔽位. 屏蔽位来自启动协议 (bsp_boot 的前提), 启动代码自己没有设置.
- **注意**：后面没有 isb. 在下一次上下文同步之前发生的异常可能仍用旧的向量表. 所以不仅调用之前, 调用之后到下一条 isb 之前也不能有异常, 函数的安全说明只写了前一半.
- **注意**：之后的陷入都跳到向量表, 所以向量表的代码必须满足自己的规约, 并在每个活动页表中都有映射. 这一点在这里表达不了, 是高阶的.

```rust
pub open spec fn set_vbar_req(s: Pe, vectors: u64) -> bool {
    &&& legal(s, VBAR_EL1)
    &&& vectors % 2048 == 0
    &&& !s.sw.vec
    &&& s.sys[DAIF] & 0x3c0 == 0x3c0  // D, A, I, F
}

pub open spec fn set_vbar_ens(s: Pe, vectors: u64, s2: Pe) -> bool {
    &&& s2 == (Pe { sw: Sw { vec: true, ..s.sw }, ..setsys(s, VBAR_EL1, vectors) })
    &&& s2.sys[VBAR_EL1] & 0x7ff == 0
    &&& s2.ev == s.ev  // no isb
}
```

已证明：`set_vbar_ok`。
