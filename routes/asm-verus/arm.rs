// SPDX-License-Identifier: MPL-2.0
//! AArch64: asm! sites (32).
//!
//! An `_ens` says only that sp is unchanged, not that callee-saved registers
//! are: the compiler may pick x20, say, for an `out(reg)`, and then saves it.
use vstd::prelude::*;

use crate::common::*;
use crate::arm_state::*;

verus! {

pub spec const ICC_SRE_EL1: int = 200;
pub spec const ICC_PMR_EL1: int = 201;
pub spec const ICC_BPR1_EL1: int = 202;
pub spec const ICC_CTLR_EL1: int = 203;
pub spec const ICC_IGRPEN1_EL1: int = 204;
pub spec const ICC_IAR1_EL1: int = 205;
pub spec const ICC_EOIR1_EL1: int = 206;
pub spec const MPIDR_EL1: int = 207;
pub spec const CNTKCTL_EL1: int = 208;
pub spec const CNTV_CTL_EL0: int = 209;
pub spec const CNTV_CVAL_EL0: int = 210;
pub spec const CNTV_TVAL_EL0: int = 211;
pub spec const ICC_RPR_EL1: int = 212;
pub spec const ICC_HPPIR1_EL1: int = 213;
pub spec const ICC_AP1R0_EL1: int = 214;
pub spec const ISR_EL1: int = 215;

// ---- instructions ----

/// `mrs rd, c`, for a register that changes only when software writes it.
pub open spec fn mrs(s: Pe, rd: int, c: int) -> Pe {
    setx(s, rd, s.sys[c])
}

/// `msr c, rs`, for a register that keeps every bit written.
pub open spec fn msr(s: Pe, c: int, rs: int) -> Pe {
    setsys(s, c, s.x[rs])
}

/// What the CPU reads is the cached copy if there is one, else main memory.
/// A clean cached copy may differ from `dram`: a device can write behind it.
pub open spec fn cache_wf(s: Pe) -> bool {
    &&& s.dirty.subset_of(s.cache.dom())
    &&& s.cache.dom().subset_of(s.mem.dom())
    &&& s.dram.dom() == s.mem.dom()
    &&& forall|i: int| #[trigger]
        s.mem.dom().contains(i) ==> s.mem[i] == (if s.cache.dom().contains(i) {
            s.cache[i]
        } else {
            s.dram[i]
        })
}

/// Registers the hardware changes by itself, or as a side effect of another
/// access. For these `sys` only says that access is legal: no spec reads the
/// value, except the two control bits of CNTV_CTL_EL0.
pub open spec fn volatile_regs() -> ISet<int> {
    iset![
        CNTV_CTL_EL0, CNTV_TVAL_EL0, ICC_IAR1_EL1, ICC_EOIR1_EL1, ICC_RPR_EL1, ICC_HPPIR1_EL1,
        ICC_AP1R0_EL1, ISR_EL1
    ]
}

/// Registers lost when an exception is taken to EL1 and returned from: entry
/// writes some of them, the `eret` leaves ESR and FAR UNKNOWN, and the timer
/// interrupt's callback writes a new CNTV_CVAL_EL0.
pub open spec fn exc_regs() -> ISet<int> {
    iset![ESR_EL1, FAR_EL1, ELR_EL1, SPSR_EL1, CNTV_CVAL_EL0]
}

/// System registers after some time has passed. `exc`: an exception may have
/// been taken meanwhile. `sys[CNTVCT_EL0]` is a lower bound for the next read.
/// ENABLE and IMASK of the timer are ordinary bits; its ISTATUS bit is not.
pub open spec fn sys_moved(s: Pe, s2: Pe, exc: bool) -> bool {
    &&& s2.sys.dom() == s.sys.dom()
    &&& forall|c: int|
        !volatile_regs().contains(c) && !exc_regs().contains(c) && c != CNTVCT_EL0
            ==> #[trigger] s2.sys[c] == s.sys[c]
    &&& !exc ==> forall|c: int| #[trigger] exc_regs().contains(c) ==> s2.sys[c] == s.sys[c]
    &&& s2.sys[CNTVCT_EL0] >= s.sys[CNTVCT_EL0]
    &&& s2.sys[CNTV_CTL_EL0] & 3 == s.sys[CNTV_CTL_EL0] & 3
}

/// `s2` is `s` after some time with no other instruction of this CPU: volatile
/// registers have moved, and cache lines may have been filled or evicted.
///
/// `mem` is unchanged, so no device writes the caller's memory meanwhile. A
/// buffer lent to a device is not in `mem`: see `axiom_lend`. No byte becomes
/// dirty, for neither these instructions nor an interrupt handler store to the
/// caller's memory.
pub open spec fn moved(s: Pe, s2: Pe, exc: bool) -> bool {
    &&& s2 == (Pe { sys: s2.sys, cache: s2.cache, dirty: s2.dirty, dram: s2.dram, ..s })
    &&& sys_moved(s, s2, exc)
    &&& s2.dirty.subset_of(s.dirty)
    &&& cache_wf(s) ==> cache_wf(s2)
}

pub open spec fn settle(s: Pe, s2: Pe) -> bool {
    moved(s, s2, !irq_masked(s))
}

/// `s2` is `s` after a wait during which devices may write the bytes `dev` in
/// main memory. What the CPU then reads there is not known.
pub open spec fn waited(s: Pe, dev: ISet<int>, s2: Pe) -> bool {
    &&& s2 == (Pe {
        sys: s2.sys,
        cache: s2.cache,
        dirty: s2.dirty,
        dram: s2.dram,
        mem: s2.mem,
        ..s
    })
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|i: int| !dev.contains(i) ==> #[trigger] s2.mem[i] == s.mem[i]
    &&& sys_moved(s, s2, true)
    &&& s2.dirty.subset_of(s.dirty)
    &&& cache_wf(s) ==> cache_wf(s2)
}

/// Only an output register is different; sp never is.
pub open spec fn only_out(s: Pe, s2: Pe) -> bool {
    same_but_x(s, s2) && s2.x[SP] == s.x[SP]
}

/// `msr daifset, #imm`: imm bits 3..0 are D, A, I, F, which the DAIF register
/// shows as bits 9..6.
pub open spec fn daifset(s: Pe, imm: u64) -> Pe {
    setsys(s, DAIF, s.sys[DAIF] | (imm << 6))
}

pub open spec fn daifclr(s: Pe, imm: u64) -> Pe {
    setsys(s, DAIF, s.sys[DAIF] & !(imm << 6))
}

// ============================================================ trap syndrome
// @site src/arch/arm/cpu/context.rs:142 level=derived name=read_esr
// 作用: 读 ESR_EL1, 得到同步异常的原因.
// 前提: ESR_EL1 可访问.
// 保证: IRQ 已屏蔽时, 返回状态中 ESR_EL1 的值. 没有屏蔽时, 返回值是任意的. 除输出寄存器外什么都不变.
// 注意: 同步异常进入 EL1 时硬件写 ESR_EL1. IRQ 和 FIQ 不写它, 但从 EL1 的异常返回会让它变成不确定的值. 所以要在屏蔽 IRQ 时读, 并且从进入异常到这里不能有别的同步异常. 内核态和用户态两条陷入路径都在重新开中断之前读.
// 注意: 状态中的值就是这次异常的原因, 这一点要由陷入入口的规约给出.
// 注意: 后面的分类用 esr >> 26, 没有截到 6 位. 高 32 位为 0 时它等于 EC 字段 (esr_ec_ok). 位 55:32 是 ISS2, 非零时结果大于 63, 落入 match 的 _ 分支, 数据中止会被当作未知异常 (esr_ec_bad). 只有一些较新的扩展会让 ISS2 非零, 目前的配置下没有发现触发的办法, 所以是潜在缺陷. 应写成 (esr >> 26) & 0x3f.
pub open spec fn read_esr_asm(s: Pe, rd: int, v: u64, s2: Pe) -> bool {
    // mrs rd, esr_el1
    &&& irq_masked(s) ==> v == s.sys[ESR_EL1]
    &&& s2 == setx(s, rd, v)
}

pub open spec fn read_esr_req(s: Pe) -> bool {
    legal(s, ESR_EL1)
}

pub open spec fn read_esr_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& irq_masked(s) ==> ret == s.sys[ESR_EL1]
    &&& only_out(s, s2)
}

pub proof fn read_esr_ok(s: Pe, rd: int, v: u64, s2: Pe)
    requires
        read_esr_req(s),
        is_reg(rd),
        read_esr_asm(s, rd, v, s2),
    ensures
        read_esr_ens(s, s2.x[rd], s2),
        s2.x[rd] == v,
        only_regs(s.x, s2.x, iset![rd]),
{
}

/// The EC field, bits 31:26.
pub open spec fn esr_ec(esr: u64) -> u64 {
    (esr >> 26) & 0x3f
}

pub proof fn esr_ec_ok(esr: u64)
    requires
        esr >> 32 == 0,
    ensures
        esr >> 26 == esr_ec(esr),
{
    assert(esr >> 32 == 0 ==> esr >> 26 == (esr >> 26) & 0x3f) by (bit_vector);
}

/// A data abort (EC 0b100101) with bit 32 set gives 0x65, which the code's
/// `match` sends to `_ => Unknown`.
pub proof fn esr_ec_bad()
    ensures
        esr_ec(0x1_9600_0000) == 0b100101,
        0x1_9600_0000u64 >> 26 == 0x65,
{
    assert((0x1_9600_0000u64 >> 26) & 0x3f == 0b100101) by (bit_vector);
    assert(0x1_9600_0000u64 >> 26 == 0x65) by (bit_vector);
}

pub proof fn read_esr_sat() -> (s: Pe)
    ensures
        read_esr_req(s),
{
    pe0()
}

#[verifier::external_body]
pub fn read_esr(Tracked(h): Tracked<&mut PeTok>) -> (ret: usize)
    requires
        read_esr_req(old(h)@),
    ensures
        read_esr_ens(old(h)@, ret as u64, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/cpu/context.rs:147 level=derived name=read_far
// 作用: 指令中止或数据中止时读 FAR_EL1, 得到出错的地址.
// 前提: FAR_EL1 可访问.
// 保证: IRQ 已屏蔽时, 返回状态中 FAR_EL1 的值. 没有屏蔽时, 返回值是任意的. 除输出寄存器外什么都不变.
// 注意: 什么会让 FAR_EL1 失效, 同 read_esr.
// 注意: 代码从不看 ESR 的 DFSC/IFSC 字段 (位 5:0), 所以同步外部中止 (例如访问坏的物理地址) 也被当作缺页交给缺页处理. 这是缺陷. 其中 DFSC 为 0b010000 时还可能 FnV = 1 (位 10), 这时 FAR_EL1 的内容无效, 代码仍把它当作出错地址 (far_bad).
pub open spec fn read_far_asm(s: Pe, rd: int, v: u64, s2: Pe) -> bool {
    // mrs rd, far_el1
    &&& irq_masked(s) ==> v == s.sys[FAR_EL1]
    &&& s2 == setx(s, rd, v)
}

pub open spec fn read_far_req(s: Pe) -> bool {
    legal(s, FAR_EL1)
}

pub open spec fn read_far_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& irq_masked(s) ==> ret == s.sys[FAR_EL1]
    &&& only_out(s, s2)
}

pub proof fn read_far_ok(s: Pe, rd: int, v: u64, s2: Pe)
    requires
        read_far_req(s),
        is_reg(rd),
        read_far_asm(s, rd, v, s2),
    ensures
        read_far_ens(s, s2.x[rd], s2),
        s2.x[rd] == v,
        only_regs(s.x, s2.x, iset![rd]),
{
}

/// What an abort at `addr` leaves in ESR and FAR. FnV means something only for
/// fault status 0b010000, a synchronous external abort.
pub open spec fn abort_syndrome(esr: u64, far: u64, addr: u64) -> bool {
    esr & 0x3f == 0b010000 && esr & 0x400 != 0 || far == addr
}

/// A syndrome the architecture allows, for which the value read is not the address.
pub proof fn far_bad() -> (r: (u64, u64, u64))
    ensures
        abort_syndrome(r.0, r.1, r.2),
        esr_ec(r.0) == 0b100101,
        r.1 != r.2,
{
    assert(0x9600_0410u64 & 0x400 != 0 && 0x9600_0410u64 & 0x3f == 0b010000 && (0x9600_0410u64
        >> 26) & 0x3f == 0b100101) by (bit_vector);
    (0x9600_0410, 0, 0x1000)
}

pub proof fn read_far_sat() -> (s: Pe)
    ensures
        read_far_req(s),
{
    pe0()
}

#[verifier::external_body]
pub fn read_far(Tracked(h): Tracked<&mut PeTok>) -> (ret: usize)
    requires
        read_far_req(old(h)@),
    ensures
        read_far_ens(old(h)@, ret as u64, final(h)@),
{
    unimplemented!()
}

// ============================================================ CPU-local
// @site src/arch/arm/cpu/local.rs:11 level=derived name=get_base
// 作用: 读 TPIDR_EL1, 得到本 CPU 的 CPU-local 基址.
// 前提: TPIDR_EL1 可访问, 并且等于当前 CPU 的 CPU-local 基址 cpu_base(s.cpu).
// 保证: 返回当前 CPU 的基址, 即 TPIDR_EL1 的值; 除输出寄存器外什么都不变. 不改条件标志, 不动栈, 所以声明的 preserves_flags 和 nostack 属实.
// 注意: TPIDR_EL1 由启动代码设置 (bsp_boot 的保证给出这一条).
// 注意: 返回后任务若迁移到别的 CPU, 这个基址就过期. 使用期间要关中断或禁止抢占. 这是对返回之后的要求, 不是执行这条指令时的条件, 所以不在前提里.
// 注意: 内核态陷入返回时会恢复陷入前的 TPIDR_EL1. 任务若在缺页处理中迁移, 恢复的就是旧 CPU 的基址. Arm 目前只支持单 CPU, 所以还不会触发.
pub open spec fn get_base_asm(s: Pe, rd: int, s2: Pe) -> bool {
    s2 == mrs(s, rd, TPIDR_EL1)  // mrs rd, tpidr_el1
}

pub open spec fn get_base_req(s: Pe) -> bool {
    legal(s, TPIDR_EL1) && s.sys[TPIDR_EL1] == cpu_base(s.cpu)
}

pub open spec fn get_base_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[TPIDR_EL1]
    &&& ret == cpu_base(s2.cpu)
    &&& only_out(s, s2)
}

pub proof fn get_base_ok(s: Pe, rd: int, s2: Pe)
    requires
        get_base_req(s),
        is_reg(rd),
        get_base_asm(s, rd, s2),
    ensures
        get_base_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
        s2.nzcv == s.nzcv,  // preserves_flags
        s2.x[SP] == s.x[SP] && s2.mem == s.mem,  // nostack
{
}

pub proof fn get_base_sat() -> (s: Pe)
    ensures
        get_base_req(s),
{
    setsys(pe0(), TPIDR_EL1, cpu_base(0))
}

#[verifier::external_body]
pub fn get_base(Tracked(h): Tracked<&mut PeTok>) -> (ret: u64)
    requires
        get_base_req(old(h)@),
    ensures
        get_base_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ GICv3 CPU interface
/// The interrupts this CPU has acknowledged and not yet ended, innermost last.
pub ghost struct GicCpu {
    pub active: Seq<u64>,
}

pub type GicTok = Token<GicCpu>;

/// What a register holds after `v` is written to `c`: `keep(c, v)`. The GIC has
/// read-only and unimplemented bits, so this is up to the hardware.
pub type Keep = spec_fn(int, u64) -> u64;

pub open spec fn msr_keep(s: Pe, keep: Keep, c: int, rs: int) -> Pe {
    setsys(s, c, keep(c, s.x[rs]))
}

/// The bits the code relies on can be written.
pub open spec fn gic_writable(keep: Keep) -> bool {
    &&& forall|v: u64| v & 1 == 1 ==> #[trigger] keep(ICC_SRE_EL1, v) & 1 == 1
    &&& forall|v: u64| v & 2 == 0 ==> #[trigger] keep(ICC_CTLR_EL1, v) & 2 == 0
    &&& keep(ICC_IGRPEN1_EL1, 1) & 1 == 1
    &&& keep(ICC_PMR_EL1, 0xff) > 0x80
}

/// System-register access is on, and an EOI also deactivates.
pub open spec fn gic_ready(s: Pe) -> bool {
    &&& s.sys[ICC_SRE_EL1] & 1 == 1
    &&& s.sys[ICC_CTLR_EL1] & 2 == 0
}

// @site src/arch/arm/irq/chip/gicv3.rs:187 level=derived name=init_cpu_interfaces
// 作用: 配置本 CPU 的 GICv3 接口: 改用系统寄存器访问, 优先级门限设为最低, 不按优先级抢占, 写 EOI 时同时解除激活, 最后打开 Group 1 中断.
// 前提: DAIF 和 ICC_SRE_EL1 可访问. 后者要求更高特权级的固件允许, 代码没有检查. 代码用到的位确实可写, 并且优先级门限写 0xff 后大于 0x80 (驱动给每个中断设的优先级). IRQ 已屏蔽.
// 保证: SRE = 1, EOImode = 0, Group 1 已打开, 优先级门限大于 0x80. 其他 GIC 系统寄存器变为可访问. ICC_CTLR 写回的是读到的值 c 清掉位 1. 每组写入后有 isb, 共四条. 通用寄存器只改动 tmp, 内存不变.
// 注意: 要求 IRQ 已屏蔽, 是因为 from_fdt 先打开 Group 1, 之后才逐个禁用中断, 再之后才设置 IRQ_CHIP. 这时若来中断, 陷入处理会在 IRQ_CHIP.get().unwrap() 处 panic. 内核启动代码没有自己屏蔽 IRQ, 要靠引导程序. 源码没有写明.
// 注意: 其余四个寄存器在 SRE 写入并 isb 之后才可访问, 所以前提里只要求 ICC_SRE_EL1.
// 注意: 写入后寄存器里是什么取决于硬件, 用参数 keep 表示. 优先级门限可能只实现高几位, 所以读回不一定是 0xff.
// 注意: 打开 SRE 之前 ICC_CTLR 的内容看不到, 所以读到的 c 是任意值, 不与原状态联系.
// 注意: 写 SRE 后没有读回检查.
// 注意: 这段代码只在启动 CPU 上执行. 将来支持多核时, 每个 CPU 都要执行一遍.
/// The registers that need ICC_SRE_EL1.SRE = 1.
pub open spec fn icc_regs() -> ISet<int> {
    iset![
        ICC_PMR_EL1, ICC_BPR1_EL1, ICC_CTLR_EL1, ICC_IGRPEN1_EL1, ICC_IAR1_EL1, ICC_EOIR1_EL1,
        ICC_RPR_EL1, ICC_HPPIR1_EL1, ICC_AP1R0_EL1
    ]
}

/// After SRE is set and synchronized those registers can be accessed.
pub open spec fn icc_on(s: Pe) -> Pe {
    Pe {
        sys: IMap::new(|c: int| s.sys.dom().contains(c) || icc_regs().contains(c), |c: int| s.sys[c]),
        ..s
    }
}

pub open spec fn init_cpu_interfaces_asm(s: Pe, keep: Keep, rd: int, c: u64, s2: Pe) -> bool {
    let t = mrs(s, rd, ICC_SRE_EL1);  // mrs tmp, icc_sre_el1
    let t = setx(t, rd, t.x[rd] | 1);  // orr tmp, tmp, #1
    let t = msr_keep(t, keep, ICC_SRE_EL1, rd);  // msr icc_sre_el1, tmp
    let t = icc_on(emit(t, Ev::Isb));  // isb
    let t = setx(t, rd, 0xff);  // mov tmp, #0xff
    let t = msr_keep(t, keep, ICC_PMR_EL1, rd);  // msr icc_pmr_el1, tmp
    let t = setx(t, rd, 7);  // mov tmp, #7
    let t = msr_keep(t, keep, ICC_BPR1_EL1, rd);  // msr icc_bpr1_el1, tmp
    let t = emit(t, Ev::Isb);  // isb
    let t = setx(t, rd, c);  // mrs tmp, icc_ctlr_el1
    let t = setx(t, rd, t.x[rd] & !2);  // and tmp, tmp, #~2
    let t = msr_keep(t, keep, ICC_CTLR_EL1, rd);  // msr icc_ctlr_el1, tmp
    let t = emit(t, Ev::Isb);  // isb
    let t = setx(t, rd, 1);  // mov tmp, #1
    let t = msr_keep(t, keep, ICC_IGRPEN1_EL1, rd);  // msr icc_igrpen1_el1, tmp
    let t = emit(t, Ev::Isb);  // isb
    settle(t, s2)
}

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

pub proof fn init_cpu_interfaces_ok(s: Pe, keep: Keep, rd: int, c: u64, s2: Pe)
    requires
        init_cpu_interfaces_req(s, keep),
        is_reg(rd),
        init_cpu_interfaces_asm(s, keep, rd, c, s2),
    ensures
        init_cpu_interfaces_ens(s, keep, c, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    let a = s.sys[ICC_SRE_EL1];
    assert((a | 1) & 1 == 1) by (bit_vector);
    assert((c & !2) & 2 == 0) by (bit_vector);
    assert(keep(ICC_SRE_EL1, a | 1) & 1 == 1);
    let t1 = msr_keep(setx(mrs(s, rd, ICC_SRE_EL1), rd, a | 1), keep, ICC_SRE_EL1, rd);
    assert(icc_on(t1).sys =~= icc_on(s).sys.insert(ICC_SRE_EL1, keep(ICC_SRE_EL1, a | 1)));
    assert(keep(ICC_CTLR_EL1, c & !2) & 2 == 0);
    let sys = icc_on(s).sys.insert(ICC_SRE_EL1, keep(ICC_SRE_EL1, a | 1)).insert(
        ICC_PMR_EL1,
        keep(ICC_PMR_EL1, 0xff),
    ).insert(ICC_BPR1_EL1, keep(ICC_BPR1_EL1, 7)).insert(
        ICC_CTLR_EL1,
        keep(ICC_CTLR_EL1, c & !2),
    ).insert(ICC_IGRPEN1_EL1, keep(ICC_IGRPEN1_EL1, 1));
    let ev = s.ev.push(Ev::Isb).push(Ev::Isb).push(Ev::Isb).push(Ev::Isb);
    let t = Pe { x: s2.x, ev, sys, ..s };
    assert(sys[DAIF] == s.sys[DAIF]);
}

pub proof fn init_cpu_interfaces_sat() -> (r: (Pe, Keep))
    ensures
        init_cpu_interfaces_req(r.0, r.1),
{
    assert(1u64 & 1 == 1) by (bit_vector);
    let s = masked_state();
    (s, |c: int, v: u64| v)
}

/// Returns the value ICC_CTLR_EL1 was seen to hold.
#[verifier::external_body]
pub unsafe fn init_cpu_interfaces(keep: Ghost<Keep>, Tracked(h): Tracked<&mut PeTok>) -> (c: Ghost<
    u64,
>)
    requires
        init_cpu_interfaces_req(old(h)@, keep@),
    ensures
        init_cpu_interfaces_ens(old(h)@, keep@, c@, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/irq/chip/gicv3.rs:294 level=derived name=read_affinity
// 作用: 读 MPIDR_EL1, 得到本 CPU 的亲和性编号, 用来找到本 CPU 的 redistributor 和设置中断的目标 CPU.
// 前提: MPIDR_EL1 可访问.
// 保证: 返回 MPIDR_EL1 的值; 除输出寄存器外什么都不变.
// 注意: 返回值除了亲和性字段 (位 23:0 和位 39:32), 还含有其他位. 两个使用处都只取这两个字段.
// 注意: 结果指的是执行这条指令的 CPU. 一处调用在启动时, 另一处持有关中断的自旋锁, 所以期间不会迁移.
pub open spec fn read_affinity_asm(s: Pe, rd: int, s2: Pe) -> bool {
    s2 == mrs(s, rd, MPIDR_EL1)  // mrs rd, mpidr_el1
}

pub open spec fn read_affinity_req(s: Pe) -> bool {
    legal(s, MPIDR_EL1)
}

pub open spec fn read_affinity_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[MPIDR_EL1]
    &&& only_out(s, s2)
}

pub proof fn read_affinity_ok(s: Pe, rd: int, s2: Pe)
    requires
        read_affinity_req(s),
        is_reg(rd),
        read_affinity_asm(s, rd, s2),
    ensures
        read_affinity_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn read_affinity_sat() -> (s: Pe)
    ensures
        read_affinity_req(s),
{
    pe0()
}

#[verifier::external_body]
pub fn read_affinity(Tracked(h): Tracked<&mut PeTok>) -> (ret: u64)
    requires
        read_affinity_req(old(h)@),
    ensures
        read_affinity_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

/// INTIDs 1020..1023 mean that no interrupt was acknowledged.
pub open spec fn intid_special(i: u64) -> bool {
    1020 <= i < 1024
}

/// Reading IAR1 returned `i`.
pub open spec fn gic_ack(g: GicCpu, i: u64) -> GicCpu {
    if intid_special(i) { g } else { GicCpu { active: g.active.push(i) } }
}

/// Writing `v` to EOIR1. Only ending the innermost interrupt is described.
pub open spec fn gic_eoi(g: GicCpu, v: u64, g2: GicCpu) -> bool {
    g.active.len() > 0 && g.active.last() == v ==> g2 == (GicCpu { active: g.active.drop_last() })
}

// @site src/arch/arm/irq/chip/gicv3.rs:326 level=derived name=read_iar
// 作用: 读 ICC_IAR1_EL1, 确认一个待处理的 Group 1 中断, 得到它的编号.
// 前提: 本 CPU 的 GIC 接口已按 init_cpu_interfaces 配置好; IRQ 已屏蔽.
// 保证: 返回一个小于 2^24 的编号. 若是 1020 到 1023, 表示没有确认任何中断. 否则这个中断变为激活, 必须由本 CPU 恰好结束一次. 通用寄存器只改动输出的那个, 内存不变.
// 注意: 返回哪个编号由硬件决定, 两次读的结果没有关系. 这个读操作有副作用, 所以不能标 pure, 源码没有标, 是对的.
// 注意: 确认中断会改变运行优先级和待处理中断等 GIC 寄存器. 规约对它们不作保证.
// 注意: 读完后没有 dsb. 按 GICv3 规范 4.1.1, 读 IAR 的效果要等随后的 dsb 才保证对 GIC 的其他部分可见. Linux 在这里有 dsb sy. 所以缺少它是真正的遗漏. 规范的内容引自 Linux 加入这条 dsb 的补丁, 没有核对原文.
pub open spec fn read_iar_asm(s: Pe, g: GicCpu, rd: int, i: u64, s2: Pe, g2: GicCpu) -> bool {
    // mrs rd, icc_iar1_el1. `i` is chosen by the GIC.
    &&& i < 0x100_0000
    &&& settle(setx(s, rd, i), s2)
    &&& g2 == gic_ack(g, i)
}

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

pub proof fn read_iar_ok(s: Pe, g: GicCpu, rd: int, i: u64, s2: Pe, g2: GicCpu)
    requires
        read_iar_req(s),
        is_reg(rd),
        read_iar_asm(s, g, rd, i, s2, g2),
    ensures
        read_iar_ens(s, g, s2.x[rd], s2, g2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn read_iar_sat() -> (s: Pe)
    ensures
        read_iar_req(s),
{
    masked_state()
}

/// All registers legal, GIC ready, IRQs masked.
pub proof fn masked_state() -> (s: Pe)
    ensures
        gic_ready(s),
        irq_masked(s),
        s.sys.dom() == pe0().sys.dom(),
        s.sw == pe0().sw,
{
    let s = setsys(setsys(pe0(), ICC_SRE_EL1, 1), DAIF, 0x80);
    assert(1u64 & 1 == 1 && 0u64 & 2 == 0 && 0x80u64 & 0x80 != 0) by (bit_vector);
    assert(s.sys.dom() =~= pe0().sys.dom());
    s
}

#[verifier::external_body]
pub unsafe fn read_iar(Tracked(h): Tracked<&mut PeTok>, Tracked(g): Tracked<&mut GicTok>) -> (ret:
    usize)
    requires
        read_iar_req(old(h)@),
    ensures
        read_iar_ens(old(h)@, old(g)@, ret as u64, final(h)@, final(g)@),
{
    unimplemented!()
}

/// Both EOIR1 sites run the same instruction under the same contract.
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

// @site src/arch/arm/irq/chip/gicv3.rs:339 level=derived name=eoi_unmapped
// 作用: 刚确认的中断没有对应的 IRQ 号时, 写 ICC_EOIR1_EL1 立即结束它.
// 前提: iar 是本 CPU 最近一次确认, 尚未结束的中断, 编号不是 1020 到 1023. GIC 接口已配置好, EOImode = 0. IRQ 已屏蔽.
// 保证: 这个中断不再激活, 其他已确认的中断不受影响; 通用寄存器和内存都不变. 与前面的读 IAR 合起来, 已确认的中断与读之前相同 (claim_unmapped_ok), 所以循环可以继续确认下一个.
// 注意: 顺序不对或重复结束属于 UNPREDICTABLE, 规约对此不作任何保证.
// 注意: 运行优先级等 GIC 寄存器会随之改变, 规约对它们不作保证.
// 注意: 写完后没有 isb. 预计只会让运行优先级晚一点降下来, 不影响正确性.
// 注意: 这里没有禁用这个中断. 若它是电平触发且一直有效, 循环会反复确认它.
pub open spec fn eoi_unmapped_asm(s: Pe, g: GicCpu, rs: int, s2: Pe, g2: GicCpu) -> bool {
    settle(s, s2) && gic_eoi(g, s.x[rs], g2)  // msr icc_eoir1_el1, rs
}

pub open spec fn eoi_unmapped_req(s: Pe, g: GicCpu, iar: u64) -> bool {
    eoi_req(s, g, iar)
}

pub open spec fn eoi_unmapped_ens(s: Pe, g: GicCpu, s2: Pe, g2: GicCpu) -> bool {
    eoi_ens(s, g, s2, g2)
}

pub proof fn eoi_unmapped_ok(s: Pe, g: GicCpu, rs: int, s2: Pe, g2: GicCpu)
    requires
        eoi_unmapped_req(s, g, s.x[rs]),
        eoi_unmapped_asm(s, g, rs, s2, g2),
    ensures
        eoi_unmapped_ens(s, g, s2, g2),
        only_regs(s.x, s2.x, iset![]),
{
}

/// One round of the loop in `claim_interrupt` that finds no mapping.
pub proof fn claim_unmapped_ok(
    s: Pe,
    g: GicCpu,
    ret: u64,
    s1: Pe,
    g1: GicCpu,
    s2: Pe,
    g2: GicCpu,
)
    requires
        read_iar_req(s),
        legal(s, ICC_EOIR1_EL1),
        read_iar_ens(s, g, ret, s1, g1),
        !intid_special(ret),
        eoi_unmapped_ens(s1, g1, s2, g2),
    ensures
        eoi_unmapped_req(s1, g1, ret),
        g2 == g,
        read_iar_req(s2),
{
    assert(g.active.push(ret).drop_last() =~= g.active);
}

pub proof fn eoi_unmapped_sat() -> (r: (Pe, GicCpu))
    ensures
        eoi_unmapped_req(r.0, r.1, 30),
{
    (masked_state(), GicCpu { active: seq![30u64] })
}

#[verifier::external_body]
pub unsafe fn eoi_unmapped(
    iar: usize,
    Tracked(h): Tracked<&mut PeTok>,
    Tracked(g): Tracked<&mut GicTok>,
)
    requires
        eoi_unmapped_req(old(h)@, old(g)@, iar as u64),
    ensures
        eoi_unmapped_ens(old(h)@, old(g)@, final(h)@, final(g)@),
{
    unimplemented!()
}

// @site src/arch/arm/irq/chip/gicv3.rs:359 level=derived name=complete_interrupt
// 作用: 中断回调执行完后, 写 ICC_EOIR1_EL1 结束这个中断.
// 前提: intid 来自本 CPU 的 claim_interrupt, 是最近一次确认, 尚未结束的中断. GIC 接口已配置好, EOImode = 0. IRQ 已屏蔽.
// 保证: 这个中断不再激活, 其他已确认的中断不受影响; 通用寄存器和内存都不变. 从确认到结束, 已确认的中断恢复原样 (claim_complete_ok).
// 注意: 编号先存成 u32 再转回 u64. 编号小于 2^24, 所以不丢信息 (claim_complete_ok 用到这一点).
// 注意: InterruptSourceOnChip 是 Copy, 类型系统不能保证恰好结束一次, 要由调用者保证.
// 注意: 其余同 eoi_unmapped.
pub open spec fn complete_interrupt_asm(s: Pe, g: GicCpu, rs: int, s2: Pe, g2: GicCpu) -> bool {
    settle(s, s2) && gic_eoi(g, s.x[rs], g2)  // msr icc_eoir1_el1, rs
}

pub open spec fn complete_interrupt_req(s: Pe, g: GicCpu, intid: u32) -> bool {
    eoi_req(s, g, intid as u64)
}

pub open spec fn complete_interrupt_ens(s: Pe, g: GicCpu, s2: Pe, g2: GicCpu) -> bool {
    eoi_ens(s, g, s2, g2)
}

pub proof fn complete_interrupt_ok(s: Pe, g: GicCpu, intid: u32, rs: int, s2: Pe, g2: GicCpu)
    requires
        s.x[rs] == intid as u64,  // the operand
        complete_interrupt_req(s, g, intid),
        complete_interrupt_asm(s, g, rs, s2, g2),
    ensures
        complete_interrupt_ens(s, g, s2, g2),
        only_regs(s.x, s2.x, iset![]),
{
}

/// claim, then complete: `s2` is any later state of this CPU before the EOI,
/// with the same interrupts active as right after the claim.
pub proof fn claim_complete_ok(
    s: Pe,
    g: GicCpu,
    ret: u64,
    s1: Pe,
    g1: GicCpu,
    s2: Pe,
    s3: Pe,
    g3: GicCpu,
)
    requires
        read_iar_ens(s, g, ret, s1, g1),
        !intid_special(ret),
        legal(s2, ICC_EOIR1_EL1) && gic_ready(s2) && irq_masked(s2),
        complete_interrupt_ens(s2, g1, s3, g3),
    ensures
        complete_interrupt_req(s2, g1, ret as u32),
        g3 == g,
{
    assert(g.active.push(ret).drop_last() =~= g.active);
}

pub proof fn complete_interrupt_sat() -> (r: (Pe, GicCpu))
    ensures
        complete_interrupt_req(r.0, r.1, 30),
{
    (masked_state(), GicCpu { active: seq![30u64] })
}

#[verifier::external_body]
pub unsafe fn complete_interrupt(
    intid: u32,
    Tracked(h): Tracked<&mut PeTok>,
    Tracked(g): Tracked<&mut GicTok>,
)
    requires
        complete_interrupt_req(old(h)@, old(g)@, intid),
    ensures
        complete_interrupt_ens(old(h)@, old(g)@, final(h)@, final(g)@),
{
    unimplemented!()
}

// ============================================================ interrupt mask
pub proof fn daif_bits(v: u64)
    ensures
        2u64 << 6 == DAIF_I,
        (v & !DAIF_I) & DAIF_I == 0,
        (v | DAIF_I) & DAIF_I != 0,
{
    assert(2u64 << 6 == 0x80) by (bit_vector);
    assert((v & !0x80) & 0x80 == 0) by (bit_vector);
    assert((v | 0x80) & 0x80 != 0) by (bit_vector);
}

// @site src/arch/arm/irq/ops.rs:11 level=derived name=enable_local
// 作用: 清除 PSTATE.I, 打开本 CPU 的 IRQ.
// 前提: DAIF 可访问, 在 EL1 总是如此. 没有代码还依赖中断关闭 (sw.irq_off = 0), 例如没有存活的 DisabledLocalIrqGuard. 陷入向量已设好, 即 VBAR_EL1 是 __vectors 的地址.
// 保证: I 位为 0, D, A, F 三位不变; 通用寄存器和内存不变. ESR_EL1, FAR_EL1 等变为任意值, 因为随时可能有中断进入并返回; 时钟中断还会改写 CNTV_CVAL_EL0, 所以它也不作保证.
// 注意: sw.irq_off 是幽灵状态, 汇编看不到它. 依赖关中断的代码用 axiom_irq_off_begin 登记, 得到一个线性的 IrqOffUser, 交还之后 (axiom_irq_off_end) 才能调用这个函数. 没有登记的依赖检查不出来. DisabledLocalIrqGuard 析构时先交还, 再调用这个函数.
// 注意: 这条之后, 中断处理程序可以在任意两条指令之间插入. 规约只描述这条指令本身, 处理程序的影响要由使用者另外考虑.
// 注意: 没有标 nomem, 这是必要的: 编译器不会把临界区内的内存访问移到开中断之后.
// 注意: 函数没有标 unsafe, 源码的 FIXME 承认应当标.
pub open spec fn enable_local_asm(s: Pe, s2: Pe) -> bool {
    // msr daifclr, 0b0010. An interrupt may come at once; it returns only from the right vector.
    s.sys[VBAR_EL1] == vectors_addr() ==> moved(daifclr(s, 0b0010), s2, true)
}

pub open spec fn enable_local_req(s: Pe) -> bool {
    &&& legal(s, DAIF)
    &&& s.sw.irq_off == 0
    &&& s.sys[VBAR_EL1] == vectors_addr()
}

pub open spec fn enable_local_ens(s: Pe, s2: Pe) -> bool {
    &&& moved(setsys(s, DAIF, s.sys[DAIF] & !DAIF_I), s2, true)
    &&& !irq_masked(s2)
}

pub proof fn enable_local_ok(s: Pe, s2: Pe)
    requires
        enable_local_req(s),
        enable_local_asm(s, s2),
    ensures
        enable_local_ens(s, s2),
        only_regs(s.x, s2.x, iset![]),
{
    daif_bits(s.sys[DAIF]);
}

pub proof fn enable_local_sat() -> (s: Pe)
    ensures
        enable_local_req(s),
{
    setsys(pe0(), VBAR_EL1, vectors_addr())
}

#[verifier::external_body]
pub fn enable_local(Tracked(h): Tracked<&mut PeTok>)
    requires
        enable_local_req(old(h)@),
    ensures
        enable_local_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/irq/ops.rs:31 level=derived name=wfi_then_enable
// 作用: 在中断仍屏蔽时等待中断到来. 随后的 enable_local 才让中断被处理.
// 前提: IRQ 已屏蔽. 若没有屏蔽, 中断可能在检查 need_preempt 之后, wfi 之前就处理完, wfi 就会一直等下一个中断. 参数 dev 包括设备此时可能写的全部字节 (sw.lent).
// 保证: IRQ 仍屏蔽, 通用寄存器不变, dev 之外的内存不变. ESR_EL1, FAR_EL1 等变为任意值. 若 enable_local 的前提也成立, 接着执行它后 I 位为 0 (halt_ok).
// 注意: 等待期间设备可能写它借用的内存, 规约对 dev 的内容不作保证. sw.lent 是幽灵状态, 驱动用 axiom_lend 登记, 设备写完后用 axiom_take_back 收回. 登记期间这些字节不在 mem 中.
// 注意: 等待期间计数器, 待处理中断等会自己变化, 规约对它们不作保证.
// 注意: wfi 可以在没有中断时返回, 所以返回不表示有中断到来. 调用者 halt_cpu 也没有这样假设.
// 注意: "被屏蔽的 IRQ 也能唤醒 wfi" 是不丢失唤醒的依据, 来自源码注释引用的 Arm 手册. 规约没有时间和待处理中断, 表达不了这一点.
pub open spec fn wfi_then_enable_asm(s: Pe, s2: Pe) -> bool {
    waited(s, s.sw.lent, s2)  // wfi
}

pub open spec fn wfi_then_enable_req(s: Pe, dev: ISet<int>) -> bool {
    irq_masked(s) && s.sw.lent.subset_of(dev)
}

pub open spec fn wfi_then_enable_ens(s: Pe, dev: ISet<int>, s2: Pe) -> bool {
    waited(s, dev, s2) && irq_masked(s2)
}

pub proof fn wfi_then_enable_ok(s: Pe, dev: ISet<int>, s2: Pe)
    requires
        wfi_then_enable_req(s, dev),
        wfi_then_enable_asm(s, s2),
    ensures
        wfi_then_enable_ens(s, dev, s2),
        only_regs(s.x, s2.x, iset![]),
{
}

/// The whole of `enable_local_and_halt`.
pub proof fn halt_ok(s: Pe, dev: ISet<int>, s1: Pe, s2: Pe)
    requires
        wfi_then_enable_req(s, dev),
        enable_local_req(s),
        wfi_then_enable_ens(s, dev, s1),
        enable_local_ens(s1, s2),
    ensures
        enable_local_req(s1),
        !irq_masked(s2),
        s2.sys[DAIF] == s.sys[DAIF] & !DAIF_I,
        waited(setsys(s, DAIF, s.sys[DAIF] & !DAIF_I), dev, s2),
{
}

pub proof fn wfi_then_enable_sat() -> (s: Pe)
    ensures
        wfi_then_enable_req(s, ISet::empty()),
{
    masked_state()
}

#[verifier::external_body]
pub fn wfi_then_enable(dev: Ghost<ISet<int>>, Tracked(h): Tracked<&mut PeTok>)
    requires
        wfi_then_enable_req(old(h)@, dev@),
    ensures
        wfi_then_enable_ens(old(h)@, dev@, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/irq/ops.rs:38 level=derived name=disable_local
// 作用: 置位 PSTATE.I, 屏蔽本 CPU 的 IRQ.
// 前提: DAIF 可访问, 在 EL1 总是如此.
// 保证: I 位为 1, D, A, F 三位不变; 其他都不变.
// 注意: 只屏蔽 IRQ, 不屏蔽 FIQ, SError 和调试异常.
// 注意: 没有标 nomem, 这是必要的: 编译器不会把临界区内的内存访问移到关中断之前.
pub open spec fn disable_local_asm(s: Pe, s2: Pe) -> bool {
    s2 == daifset(s, 0b0010)  // msr daifset, 0b0010
}

pub open spec fn disable_local_req(s: Pe) -> bool {
    legal(s, DAIF)
}

pub open spec fn disable_local_ens(s: Pe, s2: Pe) -> bool {
    &&& s2 == setsys(s, DAIF, s.sys[DAIF] | DAIF_I)
    &&& irq_masked(s2)
}

pub proof fn disable_local_ok(s: Pe, s2: Pe)
    requires
        disable_local_req(s),
        disable_local_asm(s, s2),
    ensures
        disable_local_ens(s, s2),
        only_regs(s.x, s2.x, iset![]),
{
    daif_bits(s.sys[DAIF]);
}

pub proof fn disable_local_sat() -> (s: Pe)
    ensures
        disable_local_req(s),
{
    pe0()
}

#[verifier::external_body]
pub fn disable_local(Tracked(h): Tracked<&mut PeTok>)
    requires
        disable_local_req(old(h)@),
    ensures
        disable_local_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/irq/ops.rs:46 level=derived name=wfi_forever
// 作用: 关中断后在死循环里执行 wfi, 让本 CPU 永远停下.
// 前提: IRQ 已屏蔽, 由前面的 disable_local 保证. 参数 dev 包括设备此时可能写的全部字节 (sw.lent).
// 保证: 每次 wfi 返回后 IRQ 仍屏蔽, 通用寄存器不变, dev 之外的内存不变, 所以循环多少次都不会处理 IRQ (halt_forever_ok). 函数不返回, 这由 Rust 的 loop 保证, 不靠汇编.
// 注意: 参数 dev 同 wfi_then_enable.
// 注意: 有 IRQ 一直待处理时, wfi 会立即返回, 循环变成忙等, 只多耗电.
// 注意: 这里没有屏蔽 FIQ 和 SError, 它们到来时仍会进入陷入处理.
pub open spec fn wfi_forever_asm(s: Pe, s2: Pe) -> bool {
    waited(s, s.sw.lent, s2)  // wfi
}

pub open spec fn wfi_forever_req(s: Pe, dev: ISet<int>) -> bool {
    irq_masked(s) && s.sw.lent.subset_of(dev)
}

pub open spec fn wfi_forever_ens(s: Pe, dev: ISet<int>, s2: Pe) -> bool {
    waited(s, dev, s2) && irq_masked(s2)
}

pub proof fn wfi_forever_ok(s: Pe, dev: ISet<int>, s2: Pe)
    requires
        wfi_forever_req(s, dev),
        wfi_forever_asm(s, s2),
    ensures
        wfi_forever_ens(s, dev, s2),
        only_regs(s.x, s2.x, iset![]),
{
}

/// `t(k)` is the state after `k` rounds of the loop in `disable_local_and_halt`.
pub proof fn halt_forever_ok(s: Pe, dev: ISet<int>, t: spec_fn(nat) -> Pe, k: nat)
    requires
        disable_local_req(s),
        disable_local_ens(s, t(0)),
        s.sw.lent.subset_of(dev),
        forall|j: nat| #[trigger] wfi_forever_asm(t(j), t(j + 1)),
    ensures
        wfi_forever_req(t(k), dev),
        t(k).sw == s.sw,
        t(k).x == s.x,
        forall|i: int| !dev.contains(i) ==> #[trigger] t(k).mem[i] == s.mem[i],
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        halt_forever_ok(s, dev, t, j);
        assert(wfi_forever_asm(t(j), t(j + 1)));
    }
}

pub proof fn wfi_forever_sat() -> (s: Pe)
    ensures
        wfi_forever_req(s, ISet::empty()),
{
    masked_state()
}

#[verifier::external_body]
pub fn wfi_forever(dev: Ghost<ISet<int>>, Tracked(h): Tracked<&mut PeTok>)
    requires
        wfi_forever_req(old(h)@, dev@),
    ensures
        wfi_forever_ens(old(h)@, dev@, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/irq/ops.rs:56 level=derived name=read_daif
// 作用: 读 DAIF, 用来判断本 CPU 的 IRQ 是否打开.
// 前提: DAIF 可访问, 在 EL1 总是如此.
// 保证: 返回 DAIF 的值; 位 7 (PSTATE_I) 为 0 当且仅当 IRQ 没有屏蔽. 除输出寄存器外什么都不变.
// 注意: 读出的布局与 daifset, daifclr 的立即数不同: I 在前者是位 7, 在后者是位 1. 代码两边都用对了.
pub open spec fn read_daif_asm(s: Pe, rd: int, s2: Pe) -> bool {
    s2 == mrs(s, rd, DAIF)  // mrs rd, daif
}

pub open spec fn read_daif_req(s: Pe) -> bool {
    legal(s, DAIF)
}

pub open spec fn read_daif_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[DAIF]
    &&& ret & (1u64 << 7) == 0 <==> !irq_masked(s)
    &&& only_out(s, s2)
}

pub proof fn read_daif_ok(s: Pe, rd: int, s2: Pe)
    requires
        read_daif_req(s),
        is_reg(rd),
        read_daif_asm(s, rd, s2),
    ensures
        read_daif_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    assert(1u64 << 7 == 0x80) by (bit_vector);
}

pub proof fn read_daif_sat() -> (s: Pe)
    ensures
        read_daif_req(s),
{
    pe0()
}

#[verifier::external_body]
pub fn read_daif(Tracked(h): Tracked<&mut PeTok>) -> (ret: usize)
    requires
        read_daif_req(old(h)@),
    ensures
        read_daif_ens(old(h)@, ret as u64, final(h)@),
{
    unimplemented!()
}

// ============================================================ TLB maintenance
/// One cached translation. `asid` is `None` for a global entry.
///
/// `Pe::tlb` records only page numbers, so the specs below take the entries as
/// a ghost argument `e`, tied to the state by `tlb_view`.
pub ghost struct TlbEnt {
    /// VA bits 55:12.
    pub vpn: int,
    pub asid: Option<u64>,
}

pub open spec fn vpns(e: ISet<TlbEnt>) -> ISet<int> {
    ISet::new(|v: int| exists|t: TlbEnt| #[trigger] e.contains(t) && t.vpn == v)
}

pub open spec fn tlb_view(s: Pe, e: ISet<TlbEnt>) -> bool {
    vpns(e) == s.tlb
}

pub spec const VPN_MASK: u64 = 0xfff_ffff_ffff;  // 44 bits

/// The function `vaddr_to_vpn` in mm/mod.rs.
pub open spec fn vaddr_to_vpn(va: u64) -> u64 {
    (va >> 12) & VPN_MASK
}

/// A TLB invalidation issued as `ev` applies to entry `t`. For `vaae1` bits
/// 47:44 are a level hint; only a zero hint is taken to reach every level.
pub open spec fn covers(ev: Ev, t: TlbEnt) -> bool {
    match ev {
        Ev::TlbiVa(x) => t.vpn == (x & VPN_MASK) && (x >> 44) & 0xf == 0,
        Ev::TlbiAsid(x) => t.asid == Some(x >> 48),
        Ev::TlbiAll => true,
        _ => false,
    }
}

/// Barriers that wait for this CPU's TLB invalidations. `nshst` waits only
/// for stores.
pub open spec fn full_dsb(ev: Ev) -> bool {
    ev == Ev::Dsb("nsh"@) || ev == Ev::Dsb("ish"@) || ev == Ev::Dsb("sy"@)
}

/// Some invalidation of `t` was issued after the last full `dsb`.
pub open spec fn pending(ev: Seq<Ev>, t: TlbEnt) -> bool
    decreases ev.len(),
{
    ev.len() > 0 && !full_dsb(ev.last()) && (covers(ev.last(), t) || pending(ev.drop_last(), t))
}

pub open spec fn quiet(ev: Seq<Ev>) -> bool {
    forall|t: TlbEnt| !#[trigger] pending(ev, t)
}

/// Entries still possibly cached once the pending invalidations are complete.
pub open spec fn survivors(ev: Seq<Ev>, e: ISet<TlbEnt>) -> ISet<TlbEnt> {
    ISet::new(|t: TlbEnt| e.contains(t) && !pending(ev, t))
}

/// `dsb kind`. Until a full `dsb`, an issued `tlbi` promises nothing.
pub open spec fn dsb(s: Pe, e: ISet<TlbEnt>, kind: Seq<char>) -> Pe {
    let s1 = emit(s, Ev::Dsb(kind));
    if full_dsb(Ev::Dsb(kind)) { Pe { tlb: vpns(survivors(s.ev, e)), ..s1 } } else { s1 }
}

pub proof fn dsb_kinds()
    ensures
        full_dsb(Ev::Dsb("nsh"@)),
        !full_dsb(Ev::Dsb("nshst"@)),
{
    reveal_strlit("nsh");
    reveal_strlit("ish");
    reveal_strlit("sy");
    reveal_strlit("nshst");
}

/// What pushing one event does to the pending set.
pub proof fn pending_push(ev: Seq<Ev>, x: Ev)
    ensures
        forall|t: TlbEnt| #[trigger]
            pending(ev.push(x), t) == (!full_dsb(x) && (covers(x, t) || pending(ev, t))),
{
    assert(ev.push(x).drop_last() =~= ev);
    assert(ev.push(x).last() == x);
}

/// Two canonical 48-bit addresses have the same operand only if they are in
/// the same page.
pub proof fn vaddr_to_vpn_ok(a: u64, b: u64)
    ensures
        vaddr_to_vpn(a) <= VPN_MASK,
        (a >> 47 == 0 || a >> 47 == 0x1_ffff) && (b >> 47 == 0 || b >> 47 == 0x1_ffff)
            && vaddr_to_vpn(a) == vaddr_to_vpn(b) ==> a / 4096 == b / 4096,
{
    assert((a >> 12) & 0xfff_ffff_ffff <= 0xfff_ffff_ffff) by (bit_vector);
    assert((a >> 47 == 0 || a >> 47 == 0x1_ffff) && (b >> 47 == 0 || b >> 47 == 0x1_ffff) && (a
        >> 12) & 0xfff_ffff_ffff == (b >> 12) & 0xfff_ffff_ffff ==> a / 4096 == b / 4096)
        by (bit_vector);
}

pub proof fn vpn_operand(x: u64)
    requires
        x <= VPN_MASK,
    ensures
        x & VPN_MASK == x,
        (x >> 44) & 0xf == 0,
{
    assert(x <= 0xfff_ffff_ffff ==> x & 0xfff_ffff_ffff == x && (x >> 44) & 0xf == 0)
        by (bit_vector);
}

/// A state with an empty TLB, and its (empty) set of entries.
pub proof fn empty_tlb() -> (r: (Pe, ISet<TlbEnt>))
    ensures
        r.0 == pe0(),
        tlb_view(r.0, r.1),
{
    let e = ISet::<TlbEnt>::empty();
    assert(vpns(e) =~= ISet::empty());
    (pe0(), e)
}

// @site src/arch/arm/mm/mod.rs:79 level=derived name=tlb_flush_addr
// 作用: 清除本 CPU 上某一页的 TLB 项, 不分 ASID, 全局项也清除. 先用 dsb nshst 等前面的页表写入完成, 再 tlbi, 再用 dsb nsh 等清除完成, 最后 isb.
// 前提: 操作数是 vaddr_to_vpn 的结果, 即高 20 位为 0. e 列出当前可能缓存的 TLB 项. 调用期间不迁移 CPU: IRQ 已屏蔽, 或禁止了抢占 (pinned).
// 保证: 执行之前缓存的这一页的翻译不再留在本 CPU 上. 若之前没有未完成的 tlbi, tlb 就是原来的集合去掉这一页. 通用寄存器和内存不变.
// 注意: tlb 是"可能还缓存着"的页, 不是"一定缓存着"的页. 所以集合里其他页没有去掉, 不表示它们还在缓存中.
// 注意: tlb 只指执行之前缓存的翻译. 硬件随时会按当前页表重新填充 TLB, 没有建模. 所以调用者要先改好页表.
// 注意: 现有的调用者都关了中断, 或在启动时还没有任务. 没有固定在一个 CPU 上时, 几条指令可能在不同的 CPU 上执行, 转写对这种情况不说结果.
// 注意: 两条 dsb 对页表遍历和其他 CPU 的排序作用没有建模, 只记录了事件的先后.
// 注意: 这一页若属于大页, 整个大页的项都会清除. 规约只保证去掉这一页.
// 注意: 只作用于本 CPU. 别的 CPU 要各自执行.
pub open spec fn tlb_flush_addr_asm(s: Pe, e: ISet<TlbEnt>, rs: int, s2: Pe) -> bool {
    let t = dsb(s, e, "nshst"@);  // dsb nshst
    let t = emit(t, Ev::TlbiVa(t.x[rs]));  // tlbi vaae1, vpn
    let t = dsb(t, e, "nsh"@);  // dsb nsh
    pinned(s) ==> settle(emit(t, Ev::Isb), s2)  // isb
}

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

pub proof fn tlb_flush_addr_ok(s: Pe, e: ISet<TlbEnt>, rs: int, s2: Pe)
    requires
        tlb_flush_addr_req(s, e, s.x[rs]),
        tlb_flush_addr_asm(s, e, rs, s2),
    ensures
        tlb_flush_addr_ens(s, s.x[rs], s2),
        only_regs(s.x, s2.x, iset![]),
{
    let x = s.x[rs];
    let e1 = s.ev.push(Ev::Dsb("nshst"@));
    let e2 = e1.push(Ev::TlbiVa(x));
    let e3 = e2.push(Ev::Dsb("nsh"@));
    dsb_kinds();
    vpn_operand(x);
    pending_push(s.ev, Ev::Dsb("nshst"@));
    pending_push(e1, Ev::TlbiVa(x));
    pending_push(e2, Ev::Dsb("nsh"@));
    pending_push(e3, Ev::Isb);
    let left = survivors(e2, e);
    assert(s2.tlb == vpns(left));
    assert forall|v: int| #[trigger] s2.tlb.contains(v) implies s.tlb.contains(v) && v != x by {
        let t = choose|t: TlbEnt| #[trigger] left.contains(t) && t.vpn == v;
        assert(e.contains(t) && !pending(e2, t));
        assert(vpns(e).contains(v));
    }
    if quiet(s.ev) {
        assert forall|v: int| s.tlb.contains(v) && v != x implies #[trigger] s2.tlb.contains(v) by {
            assert(vpns(e).contains(v));
            let t = choose|t: TlbEnt| #[trigger] e.contains(t) && t.vpn == v;
            assert(!pending(s.ev, t));
            assert(left.contains(t));
        }
        assert(s2.tlb =~= s.tlb.remove(x as int));
    }
}

/// In terms of addresses: no page number of an address in the page of `va` is left.
pub proof fn tlb_flush_addr_va(s: Pe, va: u64, s2: Pe, a: u64)
    requires
        tlb_flush_addr_ens(s, vaddr_to_vpn(va), s2),
        a / 4096 == va / 4096,
    ensures
        !s2.tlb.contains(vaddr_to_vpn(a) as int),
{
    assert(a / 4096 == va / 4096 ==> a >> 12 == va >> 12) by (bit_vector);
}

pub proof fn tlb_flush_addr_sat() -> (r: (Pe, ISet<TlbEnt>))
    ensures
        tlb_flush_addr_req(r.0, r.1, 0),
{
    empty_tlb()
}

#[verifier::external_body]
pub fn tlb_flush_addr(vpn: usize, e: Ghost<ISet<TlbEnt>>, Tracked(h): Tracked<&mut PeTok>)
    requires
        tlb_flush_addr_req(old(h)@, e@, vpn as u64),
    ensures
        tlb_flush_addr_ens(old(h)@, vpn as u64, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/mm/mod.rs:92 level=derived name=flush_range_begin
// 作用: tlb_flush_addr_range 的开头. 等本 CPU 前面的写入 (包括页表写入) 完成, 然后才开始 tlbi.
// 前提: 从这里到 flush_range_end 不迁移 CPU: IRQ 已屏蔽, 或禁止了抢占 (pinned).
// 保证: 只多出一条 dsb nshst 的记录; TLB, 寄存器, 内存不变.
// 注意: 它只等写入, 不等 tlbi 完成, 所以不能代替最后的 dsb nsh. 它让页表遍历看到新的页表项, 这个作用没有建模.
pub open spec fn flush_range_begin_asm(s: Pe, e: ISet<TlbEnt>, s2: Pe) -> bool {
    settle(dsb(s, e, "nshst"@), s2)  // dsb nshst
}

pub open spec fn flush_range_begin_req(s: Pe) -> bool {
    pinned(s)
}

pub open spec fn flush_range_begin_ens(s: Pe, s2: Pe) -> bool {
    settle(emit(s, Ev::Dsb("nshst"@)), s2)
}

pub proof fn flush_range_begin_ok(s: Pe, e: ISet<TlbEnt>, s2: Pe)
    requires
        flush_range_begin_req(s),
        flush_range_begin_asm(s, e, s2),
    ensures
        flush_range_begin_ens(s, s2),
        only_regs(s.x, s2.x, iset![]),
{
    dsb_kinds();
}

pub proof fn flush_range_begin_sat() -> (s: Pe)
    ensures
        flush_range_begin_req(s),
{
    pe0()
}

#[verifier::external_body]
pub fn flush_range_begin(Tracked(h): Tracked<&mut PeTok>)
    requires
        flush_range_begin_req(old(h)@),
    ensures
        flush_range_begin_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/mm/mod.rs:94 level=derived name=flush_range_page
// 作用: tlb_flush_addr_range 的循环体. 对一页发出 tlbi vaae1.
// 前提: 操作数是 vaddr_to_vpn 的结果, 即高 20 位为 0. 不迁移 CPU, 同 flush_range_begin.
// 保证: 发出了对这一页的清除, 其他都不变. 这一页的 TLB 项要等到后面的 dsb nsh 才保证消失.
// 注意: 硬件可以提前清除. tlb 表示"可能还缓存着"的页, 所以在 dsb 之前让它保持不变是安全的.
pub open spec fn flush_range_page_asm(s: Pe, rs: int, s2: Pe) -> bool {
    s2 == emit(s, Ev::TlbiVa(s.x[rs]))  // tlbi vaae1, vpn
}

pub open spec fn flush_range_page_req(s: Pe, vpn: u64) -> bool {
    pinned(s) && vpn <= VPN_MASK
}

pub open spec fn flush_range_page_ens(s: Pe, vpn: u64, s2: Pe) -> bool {
    &&& s2 == emit(s, Ev::TlbiVa(vpn))
    &&& forall|t: TlbEnt| #[trigger] pending(s2.ev, t) == (t.vpn == vpn || pending(s.ev, t))
}

pub proof fn flush_range_page_ok(s: Pe, rs: int, s2: Pe)
    requires
        flush_range_page_req(s, s.x[rs]),
        flush_range_page_asm(s, rs, s2),
    ensures
        flush_range_page_ens(s, s.x[rs], s2),
        only_regs(s.x, s2.x, iset![]),
{
    dsb_kinds();
    vpn_operand(s.x[rs]);
    pending_push(s.ev, Ev::TlbiVa(s.x[rs]));
}

pub proof fn flush_range_page_sat() -> (s: Pe)
    ensures
        flush_range_page_req(s, 0),
{
    pe0()
}

#[verifier::external_body]
pub fn flush_range_page(vpn: usize, Tracked(h): Tracked<&mut PeTok>)
    requires
        flush_range_page_req(old(h)@, vpn as u64),
    ensures
        flush_range_page_ens(old(h)@, vpn as u64, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/mm/mod.rs:96 level=derived name=flush_range_end
// 作用: tlb_flush_addr_range 的结尾. dsb nsh 等本 CPU 已发出的 tlbi 全部完成, isb 让后面的指令按新翻译重新取指.
// 前提: e 列出当前可能缓存的 TLB 项. 不迁移 CPU, 同 flush_range_begin.
// 保证: 所有已发出的 tlbi 都已生效, 只剩下没有被它们覆盖的 TLB 项. 寄存器和内存不变.
// 注意: 三段合起来, 范围内每一页的旧翻译都清除 (flush_range_whole). 这要求范围的起点按页对齐. 起点不对齐时, 按 4096 步进可能漏掉最后一页 (flush_range_unaligned 给出反例). 函数没有写出这个要求. 现有的两处调用, 即 mm/tlb.rs 和内核栈, 给出的范围都按页对齐.
// 注意: 三段各自要求 pinned, 又都不改变它, 所以从第一段到第三段都在同一个 CPU 上 (flush_range_whole). 若中途迁移, dsb nsh 等的就不是前面发出的 tlbi, 转写对这种情况不说结果.
// 注意: 三段汇编之间有编译器生成的循环代码, 它可能访问栈. 栈的映射不能是正在修改的映射.
pub open spec fn flush_range_end_asm(s: Pe, e: ISet<TlbEnt>, s2: Pe) -> bool {
    let t = dsb(s, e, "nsh"@);  // dsb nsh
    pinned(s) ==> settle(emit(t, Ev::Isb), s2)  // isb
}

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

pub proof fn flush_range_end_ok(s: Pe, e: ISet<TlbEnt>, s2: Pe)
    requires
        flush_range_end_req(s, e),
        flush_range_end_asm(s, e, s2),
    ensures
        flush_range_end_ens(s, e, s2),
        only_regs(s.x, s2.x, iset![]),
{
    dsb_kinds();
    pending_push(s.ev, Ev::Dsb("nsh"@));
    pending_push(s.ev.push(Ev::Dsb("nsh"@)), Ev::Isb);
    assert forall|v: int| #[trigger] s2.tlb.contains(v) implies s.tlb.contains(v) by {
        let t = choose|t: TlbEnt| #[trigger] survivors(s.ev, e).contains(t) && t.vpn == v;
        assert(e.contains(t));
        assert(vpns(e).contains(v));
    }
}

/// The addresses visited by `range.step_by(PAGE_SIZE)`.
pub open spec fn step_va(start: u64, k: int) -> u64 {
    (start + k * 4096) as u64
}

/// How many values `start, start + step, ..` are below `end`.
pub open spec fn steps(start: int, end: int, step: int) -> nat {
    if start < end { ((end - start + step - 1) / step) as nat } else { 0 }
}

/// After `k` rounds of the loop.
pub open spec fn flush_range_iter(s: Pe, start: u64, k: nat) -> Pe
    decreases k,
{
    if k == 0 {
        s
    } else {
        emit(
            flush_range_iter(s, start, (k - 1) as nat),
            Ev::TlbiVa(vaddr_to_vpn(step_va(start, k - 1))),
        )
    }
}

/// `v` is the page number of one of the first `k` addresses.
pub open spec fn stepped(start: u64, k: nat, v: int) -> bool {
    exists|j: int| 0 <= j < k && v == vaddr_to_vpn(#[trigger] step_va(start, j))
}

pub proof fn flush_range_iter_ok(s: Pe, start: u64, k: nat)
    ensures
        ({
            let t = flush_range_iter(s, start, k);
            &&& t == (Pe { ev: t.ev, ..s })
            &&& forall|p: TlbEnt| #[trigger]
                pending(t.ev, p) == (pending(s.ev, p) || stepped(start, k, p.vpn))
        }),
    decreases k,
{
    if k > 0 {
        let j0 = (k - 1) as nat;
        flush_range_iter_ok(s, start, j0);
        let t0 = flush_range_iter(s, start, j0);
        let t = flush_range_iter(s, start, k);
        let x = vaddr_to_vpn(step_va(start, j0 as int));
        dsb_kinds();
        vaddr_to_vpn_ok(step_va(start, j0 as int), 0);
        vpn_operand(x);
        pending_push(t0.ev, Ev::TlbiVa(x));
        assert forall|p: TlbEnt| #[trigger]
            pending(t.ev, p) == (pending(s.ev, p) || stepped(start, k, p.vpn)) by {
            assert(pending(t.ev, p) == (p.vpn == x || pending(t0.ev, p)));
            if stepped(start, k, p.vpn) {
                let j = choose|j: int|
                    0 <= j < k && p.vpn == vaddr_to_vpn(#[trigger] step_va(start, j));
                if j < j0 {
                    assert(stepped(start, j0, p.vpn));
                }
            }
            if stepped(start, j0, p.vpn) {
                let j = choose|j: int|
                    0 <= j < j0 && p.vpn == vaddr_to_vpn(#[trigger] step_va(start, j));
                assert(0 <= j < k && p.vpn == vaddr_to_vpn(step_va(start, j)));
            }
            if p.vpn == x {
                assert(p.vpn == vaddr_to_vpn(step_va(start, j0 as int)));
            }
        }
    }
}

/// The whole of `tlb_flush_addr_range`: no page that meets the range is left.
pub proof fn flush_range_whole(s: Pe, e: ISet<TlbEnt>, start: u64, end: u64, s1: Pe, s2: Pe)
    requires
        flush_range_begin_req(s),
        tlb_view(s, e),
        start % 4096 == 0,
        flush_range_begin_ens(s, s1),
        flush_range_end_ens(
            flush_range_iter(s1, start, steps(start as int, end as int, 4096)),
            e,
            s2,
        ),
    ensures
        forall|a: u64| start <= a < end ==> !s2.tlb.contains(#[trigger] vaddr_to_vpn(a) as int),
        s2.tlb.subset_of(s.tlb),
        settle(Pe { tlb: s2.tlb, ev: s2.ev, ..s }, s2),
        quiet(s2.ev),
        // every step's precondition holds, so all of it ran on one CPU
        forall|k: nat| pinned(#[trigger] flush_range_iter(s1, start, k)),
        flush_range_end_req(flush_range_iter(s1, start, steps(start as int, end as int, 4096)), e),
{
    let n = steps(start as int, end as int, 4096);
    let t = flush_range_iter(s1, start, n);
    flush_range_iter_ok(s1, start, n);
    assert forall|k: nat| pinned(#[trigger] flush_range_iter(s1, start, k)) by {
        flush_range_iter_ok(s1, start, k);
    }
    assert forall|a: u64| start <= a < end implies !s2.tlb.contains(
        #[trigger] vaddr_to_vpn(a) as int,
    ) by {
        let j = (a - start) / 4096;
        let b = step_va(start, j);
        assert(0 <= j < n && b == start + j * 4096 && b <= a < b + 4096);
        assert(b % 4096 == 0);
        assert(b % 4096 == 0 && b <= a && sub(a, b) < 4096 ==> a >> 12 == b >> 12) by (bit_vector);
        assert(stepped(start, n, vaddr_to_vpn(a) as int));
        if s2.tlb.contains(vaddr_to_vpn(a) as int) {
            let p = choose|p: TlbEnt| #[trigger]
                survivors(t.ev, e).contains(p) && p.vpn == vaddr_to_vpn(a);
            assert(pending(t.ev, p));
        }
    }
}

/// With an unaligned start, `0x1800..0x2800` issues one `tlbi` and page 2 stays.
pub proof fn flush_range_unaligned() -> (r: (Pe, ISet<TlbEnt>, Pe, Pe))
    ensures
        ({
            let (s, e, s1, s2) = r;
            &&& tlb_view(s, e)
            &&& flush_range_begin_ens(s, s1)
            &&& flush_range_end_asm(flush_range_iter(s1, 0x1800, steps(0x1800, 0x2800, 4096)), e, s2)
            &&& s2.tlb.contains(vaddr_to_vpn(0x2000) as int)
        }),
{
    let p = TlbEnt { vpn: 2, asid: None };
    let e = iset![p];
    let s = Pe { tlb: vpns(e), ..pe0() };
    let s1 = emit(s, Ev::Dsb("nshst"@));
    let n = steps(0x1800, 0x2800, 4096);
    assert(n == 1);
    let t = flush_range_iter(s1, 0x1800, n);
    let s2 = emit(dsb(t, e, "nsh"@), Ev::Isb);
    dsb_kinds();
    pending_push(s.ev, Ev::Dsb("nshst"@));
    flush_range_iter_ok(s1, 0x1800, n);
    assert((0x1800u64 >> 12) & 0xfff_ffff_ffff == 1) by (bit_vector);
    assert((0x2000u64 >> 12) & 0xfff_ffff_ffff == 2) by (bit_vector);
    assert(step_va(0x1800, 0) == 0x1800);
    assert(!pending(s.ev, p));
    assert(!stepped(0x1800, n, 2));
    assert(e.contains(p));
    assert(survivors(t.ev, e).contains(p));
    (s, e, s1, s2)
}

pub proof fn flush_range_end_sat() -> (r: (Pe, ISet<TlbEnt>))
    ensures
        flush_range_end_req(r.0, r.1),
{
    empty_tlb()
}

#[verifier::external_body]
pub fn flush_range_end(e: Ghost<ISet<TlbEnt>>, Tracked(h): Tracked<&mut PeTok>)
    requires
        flush_range_end_req(old(h)@, e@),
    ensures
        flush_range_end_ens(old(h)@, e@, final(h)@),
{
    unimplemented!()
}

/// The entries that `tlbi aside1` with ASID 0 leaves alone.
pub open spec fn not_asid0(e: ISet<TlbEnt>) -> ISet<TlbEnt> {
    ISet::new(|t: TlbEnt| e.contains(t) && t.asid != Some(0u64))
}

// @site src/arch/arm/mm/mod.rs:110 level=derived name=tlb_flush_nonglobal
// 作用: 清除本 CPU 上 ASID 为 0 的全部非全局 TLB 项. 内核一直只用 ASID 0, 所以这就是全部非全局映射.
// 前提: 操作数的 ASID 字段 (位 63:48) 是要清除的 ASID, 这里整个操作数为 0. e 列出当前可能缓存的 TLB 项. 调用期间不迁移 CPU: IRQ 已屏蔽, 或禁止了抢占 (pinned).
// 保证: 剩下的 TLB 项都是全局的, 或属于别的 ASID. 寄存器和内存不变.
// 注意: 全局项会留下. 改了全局映射后不能靠它刷新.
// 注意: 不迁移 CPU 这一条, 以及屏障的排序作用, 重新填充 TLB 和别的 CPU, 都同 tlb_flush_addr.
pub open spec fn tlb_flush_nonglobal_asm(s: Pe, e: ISet<TlbEnt>, rs: int, s2: Pe) -> bool {
    let t = dsb(s, e, "nshst"@);  // dsb nshst
    let t = emit(t, Ev::TlbiAsid(t.x[rs]));  // tlbi aside1, asid
    let t = dsb(t, e, "nsh"@);  // dsb nsh
    pinned(s) ==> settle(emit(t, Ev::Isb), s2)  // isb
}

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

pub proof fn tlb_flush_nonglobal_ok(s: Pe, e: ISet<TlbEnt>, rs: int, s2: Pe)
    requires
        tlb_flush_nonglobal_req(s, e, s.x[rs]),
        tlb_flush_nonglobal_asm(s, e, rs, s2),
    ensures
        tlb_flush_nonglobal_ens(s, e, s2),
        only_regs(s.x, s2.x, iset![]),
{
    assert(0u64 << 48 == 0 && 0u64 >> 48 == 0) by (bit_vector);
    let e1 = s.ev.push(Ev::Dsb("nshst"@));
    let e2 = e1.push(Ev::TlbiAsid(0));
    let e3 = e2.push(Ev::Dsb("nsh"@));
    dsb_kinds();
    pending_push(s.ev, Ev::Dsb("nshst"@));
    pending_push(e1, Ev::TlbiAsid(0));
    pending_push(e2, Ev::Dsb("nsh"@));
    pending_push(e3, Ev::Isb);
    let left = survivors(e2, e);
    let keep = not_asid0(e);
    assert(s2.tlb == vpns(left));
    assert forall|v: int| #[trigger] s2.tlb.contains(v) implies vpns(keep).contains(v) by {
        let t = choose|t: TlbEnt| #[trigger] left.contains(t) && t.vpn == v;
        assert(!pending(e2, t));
        assert(keep.contains(t));
    }
    if quiet(s.ev) {
        assert forall|v: int| #[trigger] vpns(keep).contains(v) implies s2.tlb.contains(v) by {
            let t = choose|t: TlbEnt| #[trigger] keep.contains(t) && t.vpn == v;
            assert(!pending(s.ev, t));
            assert(left.contains(t));
        }
        assert(s2.tlb =~= vpns(keep));
    }
}

pub proof fn tlb_flush_nonglobal_sat() -> (r: (Pe, ISet<TlbEnt>))
    ensures
        tlb_flush_nonglobal_req(r.0, r.1, 0),
{
    assert(0u64 << 48 == 0) by (bit_vector);
    empty_tlb()
}

#[verifier::external_body]
pub fn tlb_flush_nonglobal(asid: usize, e: Ghost<ISet<TlbEnt>>, Tracked(h): Tracked<&mut PeTok>)
    requires
        tlb_flush_nonglobal_req(old(h)@, e@, asid as u64),
    ensures
        tlb_flush_nonglobal_ens(old(h)@, e@, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/mm/mod.rs:116 level=derived name=tlb_flush_all
// 作用: 清除本 CPU 上内核和用户的全部 TLB 项, 包括全局项.
// 前提: e 列出当前可能缓存的 TLB 项. 调用期间不迁移 CPU: IRQ 已屏蔽, 或禁止了抢占 (pinned).
// 保证: 执行之前缓存的翻译一条不剩. 寄存器和内存不变.
// 注意: 不迁移 CPU 这一条, 以及屏障的排序作用, 重新填充 TLB 和别的 CPU, 都同 tlb_flush_addr.
pub open spec fn tlb_flush_all_asm(s: Pe, e: ISet<TlbEnt>, s2: Pe) -> bool {
    let t = dsb(s, e, "nshst"@);  // dsb nshst
    let t = emit(t, Ev::TlbiAll);  // tlbi vmalle1
    let t = dsb(t, e, "nsh"@);  // dsb nsh
    pinned(s) ==> settle(emit(t, Ev::Isb), s2)  // isb
}

pub open spec fn tlb_flush_all_req(s: Pe, e: ISet<TlbEnt>) -> bool {
    pinned(s) && tlb_view(s, e)
}

pub open spec fn tlb_flush_all_ens(s: Pe, s2: Pe) -> bool {
    &&& settle(Pe { tlb: ISet::empty(), ev: s2.ev, ..s }, s2)
    &&& s2.ev == s.ev.push(Ev::Dsb("nshst"@)).push(Ev::TlbiAll).push(Ev::Dsb("nsh"@)).push(Ev::Isb)
    &&& quiet(s2.ev)
}

pub proof fn tlb_flush_all_ok(s: Pe, e: ISet<TlbEnt>, s2: Pe)
    requires
        tlb_flush_all_req(s, e),
        tlb_flush_all_asm(s, e, s2),
    ensures
        tlb_flush_all_ens(s, s2),
        only_regs(s.x, s2.x, iset![]),
{
    let e1 = s.ev.push(Ev::Dsb("nshst"@));
    let e2 = e1.push(Ev::TlbiAll);
    let e3 = e2.push(Ev::Dsb("nsh"@));
    dsb_kinds();
    pending_push(e1, Ev::TlbiAll);
    pending_push(e2, Ev::Dsb("nsh"@));
    pending_push(e3, Ev::Isb);
    assert forall|t: TlbEnt| !#[trigger] survivors(e2, e).contains(t) by {
        assert(pending(e2, t));
    }
    assert(s2.tlb =~= ISet::empty());
}

pub proof fn tlb_flush_all_sat() -> (r: (Pe, ISet<TlbEnt>))
    ensures
        tlb_flush_all_req(r.0, r.1),
{
    empty_tlb()
}

#[verifier::external_body]
pub fn tlb_flush_all(e: Ghost<ISet<TlbEnt>>, Tracked(h): Tracked<&mut PeTok>)
    requires
        tlb_flush_all_req(old(h)@, e@),
    ensures
        tlb_flush_all_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// ============================================================ DMA cache maintenance
// @site src/arch/arm/mm/mod.rs:139 level=derived name=read_ctr
// 作用: 读 CTR_EL0, 从中取出最小数据缓存行的大小.
// 前提: CTR_EL0 可访问.
// 保证: 返回 CTR_EL0 的值; 除输出寄存器外什么都不变. 由它算出的行大小是 4 << DminLine 字节, 在 4 到 131072 之间, 是 2 的幂 (dmin_line_ok).
// 注意: 行大小超过 4096 时后面的 assert 会 panic.
// 注意: 只在第一次执行时读, 结果供所有 CPU 使用. 若各 CPU 的最小行大小不同, 用较大的值会漏掉一些行. Arm 目前只支持单 CPU.
pub open spec fn read_ctr_asm(s: Pe, rd: int, s2: Pe) -> bool {
    s2 == mrs(s, rd, CTR_EL0)  // mrs rd, ctr_el0
}

pub open spec fn read_ctr_req(s: Pe) -> bool {
    legal(s, CTR_EL0)
}

pub open spec fn read_ctr_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[CTR_EL0]
    &&& only_out(s, s2)
}

pub proof fn read_ctr_ok(s: Pe, rd: int, s2: Pe)
    requires
        read_ctr_req(s),
        is_reg(rd),
        read_ctr_asm(s, rd, s2),
    ensures
        read_ctr_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

/// `4 << DminLine`, the smallest data cache line in bytes.
pub open spec fn dmin_line(ctr: u64) -> u64 {
    4u64 << ((ctr >> 16) & 0xf)
}

pub proof fn dmin_line_ok(ctr: u64)
    ensures
        4 <= dmin_line(ctr) <= 131072,
        dmin_line(ctr) & (dmin_line(ctr) - 1) as u64 == 0,
{
    let d = (ctr >> 16) & 0xf;
    let b = 4u64 << d;
    assert(d == (ctr >> 16) & 0xf ==> d <= 15) by (bit_vector);
    assert(d <= 15 && b == 4u64 << d ==> 4 <= b && b <= 131072 && b & sub(b, 1) == 0)
        by (bit_vector);
}

pub proof fn read_ctr_sat() -> (s: Pe)
    ensures
        read_ctr_req(s),
{
    pe0()
}

#[verifier::external_body]
pub fn read_ctr(Tracked(h): Tracked<&mut PeTok>) -> (ret: usize)
    requires
        read_ctr_req(old(h)@),
    ensures
        read_ctr_ens(old(h)@, ret as u64, final(h)@),
{
    unimplemented!()
}

/// Byte `i` is in the same cache line, of size `b`, as address `a`.
pub open spec fn in_line(b: int, a: int, i: int) -> bool {
    (a / b) * b <= i < (a / b) * b + b
}

pub open spec fn line_clean(s: Pe, b: int, a: int) -> bool {
    forall|i: int| in_line(b, a, i) ==> !#[trigger] s.dirty.contains(i)
}

/// The line size the hardware reports, and so the one `dc` works on.
pub open spec fn line_size(s: Pe) -> int {
    dmin_line(s.sys[CTR_EL0]) as int
}

/// No device may be writing a byte of the line of `a`.
pub open spec fn not_lent(s: Pe, b: int, a: int) -> bool {
    forall|i: int| in_line(b, a, i) ==> !#[trigger] s.sw.lent.contains(i)
}

/// Owning a byte in `mem` includes the right to write it.
pub open spec fn dc_req(s: Pe, b: int, addr: u64) -> bool {
    &&& b == line_size(s)
    &&& cache_wf(s)
    &&& forall|i: int| in_line(b, addr as int, i) ==> #[trigger] s.mem.dom().contains(i)
    &&& not_lent(s, b, addr as int)
}

/// Lending and taking back keep the cache consistent; other bytes are untouched.
pub proof fn lent_cache_wf(s: Pe, b: ISet<int>, s1: Pe, dirty: ISet<int>, s2: Pe)
    ensures
        cache_wf(s) ==> cache_wf(lent_out(s, b)),
        cache_wf(s1) && taken_back(s1, b, dirty, s2) ==> cache_wf(s2),
        taken_back(s1, b, dirty, s2) ==> forall|i: int| !b.contains(i) ==> #[trigger] s2.mem[i] == s1.mem[i]
            || !s1.mem.dom().contains(i),
{
    if cache_wf(s1) && taken_back(s1, b, dirty, s2) {
        let r = lent_out(s2, b);
        assert(s2.dram.dom() =~= s2.mem.dom());
        assert forall|i: int| #[trigger] s2.mem.dom().contains(i) implies s2.mem[i] == (
        if s2.cache.dom().contains(i) { s2.cache[i] } else { s2.dram[i] }) by {
            if !b.contains(i) {
                assert(r.mem.dom().contains(i) && r.mem[i] == s2.mem[i]);
                assert(r.cache.dom().contains(i) == s2.cache.dom().contains(i));
                assert(r.dram[i] == s2.dram[i]);
            }
        }
    }
    if taken_back(s1, b, dirty, s2) {
        let r = lent_out(s2, b);
        assert forall|i: int| !b.contains(i) implies #[trigger] s2.mem[i] == s1.mem[i]
            || !s1.mem.dom().contains(i) by {
            if s1.mem.dom().contains(i) {
                assert(r.mem.dom().contains(i) && r.mem[i] == s2.mem[i]);
            }
        }
    }
}

/// `wb` is what a clean of the line writes back. Hardware may keep one dirty
/// flag for a whole line, so clean bytes may go along with dirty ones; a line
/// with no dirty byte is not written.
pub open spec fn wb_ok(s: Pe, b: int, a: int, wb: ISet<int>) -> bool {
    &&& forall|i: int| #[trigger] wb.contains(i) ==> in_line(b, a, i) && s.cache.dom().contains(i)
    &&& forall|i: int| #[trigger] s.dirty.contains(i) && in_line(b, a, i) ==> wb.contains(i)
    &&& line_clean(s, b, a) ==> wb == ISet::<int>::empty()
}

/// The line is cleaned, writing back `wb`.
pub open spec fn clean_line(s: Pe, b: int, a: int, wb: ISet<int>) -> Pe {
    Pe {
        dram: IMap::new(
            |i: int| s.dram.dom().contains(i),
            |i: int| if wb.contains(i) { s.cache[i] } else { s.dram[i] },
        ),
        dirty: s.dirty.difference(ISet::new(|i: int| in_line(b, a, i))),
        ..s
    }
}

/// The line is discarded from the cache without being written back.
pub open spec fn drop_line(s: Pe, b: int, a: int) -> Pe {
    Pe {
        cache: IMap::new(
            |i: int| s.cache.dom().contains(i) && !in_line(b, a, i),
            |i: int| s.cache[i],
        ),
        dirty: s.dirty.difference(ISet::new(|i: int| in_line(b, a, i))),
        mem: IMap::new(
            |i: int| s.mem.dom().contains(i),
            |i: int| if in_line(b, a, i) { s.dram[i] } else { s.mem[i] },
        ),
        ..s
    }
}

/// What the cache may do to byte `i` by itself: write back its line if some
/// byte of it is dirty, and drop or refill a clean copy.
pub open spec fn drift_byte(b: int, s: Pe, t: Pe, i: int) -> bool {
    &&& t.dram[i] == s.dram[i] || t.dram[i] == s.mem[i]
    &&& s.dirty.contains(i) ==> t.mem[i] == s.mem[i] && (t.dirty.contains(i) || t.dram[i]
        == s.mem[i])
    &&& !s.dirty.contains(i) ==> t.mem[i] == s.mem[i] || t.mem[i] == s.dram[i]
    &&& line_clean(s, b, i) ==> t.dram[i] == s.dram[i]
}

/// `t` is `s` after the cache wrote back or dropped any lines it liked: every
/// byte is "old or new". No CPU store happens meanwhile; nothing is said about
/// the bytes a device may be writing.
/// `ev` is left to the user of this relation.
pub open spec fn drift(b: int, s: Pe, t: Pe) -> bool {
    &&& t == (Pe { mem: t.mem, cache: t.cache, dirty: t.dirty, dram: t.dram, ev: t.ev, ..s })
    &&& cache_wf(t)
    &&& t.mem.dom() == s.mem.dom()
    &&& t.dirty.subset_of(s.dirty)
    &&& forall|i: int| #[trigger]
        s.mem.dom().contains(i) && !s.sw.lent.contains(i) ==> drift_byte(b, s, t, i)
}

pub proof fn drift_trans(b: int, s: Pe, t: Pe, u: Pe)
    requires
        drift(b, s, t),
        drift(b, t, u),
    ensures
        drift(b, s, u),
{
    assert forall|i: int| #[trigger] s.mem.dom().contains(i) && !s.sw.lent.contains(i) implies drift_byte(b, s, u, i) by {
        assert(t.mem.dom().contains(i));
        assert(drift_byte(b, s, t, i) && drift_byte(b, t, u, i));
        if line_clean(s, b, i) {
            assert(line_clean(t, b, i));
        }
    }
}

/// Being in one line is symmetric.
pub proof fn same_line(b: int, a: int, i: int)
    requires
        b > 0,
        in_line(b, a, i),
    ensures
        i / b == a / b,
{
    let q = a / b;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i, b, q, i - q * b);
}

pub proof fn clean_drift(b: int, s: Pe, a: int, wb: ISet<int>)
    requires
        b > 0,
        cache_wf(s),
        wb_ok(s, b, a, wb),
    ensures
        drift(b, s, clean_line(s, b, a, wb)),
{
    let t = clean_line(s, b, a, wb);
    assert(t.dram.dom() =~= s.dram.dom());
    assert forall|i: int| #[trigger] s.mem.dom().contains(i) && !s.sw.lent.contains(i) implies drift_byte(b, s, t, i) by {
        if line_clean(s, b, i) && wb.contains(i) {
            same_line(b, a, i);
            assert(line_clean(s, b, a));
        }
    }
}

pub proof fn drop_drift(b: int, s: Pe, a: int)
    requires
        cache_wf(s),
        line_clean(s, b, a),
    ensures
        drift(b, s, drop_line(s, b, a)),
        drop_line(s, b, a).dirty == s.dirty,
{
    let t = drop_line(s, b, a);
    assert(t.mem.dom() =~= s.mem.dom());
    assert(t.dirty =~= s.dirty);
}

/// `x` was issued after the last `dsb sy`.
pub open spec fn dc_pending(ev: Seq<Ev>, x: Ev) -> bool
    decreases ev.len(),
{
    ev.len() > 0 && ev.last() != Ev::Dsb("sy"@) && (ev.last() == x || dc_pending(ev.drop_last(), x))
}

pub proof fn dc_pending_push(ev: Seq<Ev>, y: Ev, x: Ev)
    ensures
        dc_pending(ev.push(y), x) == (y != Ev::Dsb("sy"@) && (y == x || dc_pending(ev, x))),
{
    assert(ev.push(y).drop_last() =~= ev);
}

/// `dsb sy`: every pending `dc` is complete. OSTD has no such instruction
/// here; this is what a caller would have to add. `touched` are the bytes the
/// CPU stored to since the last `dsb sy`; nothing is promised for their lines.
pub open spec fn dsb_sy(s: Pe, b: int, touched: ISet<int>, s2: Pe) -> bool {
    &&& s2.ev == s.ev.push(Ev::Dsb("sy"@))
    &&& drift(b, s, s2)
    &&& forall|a: u64|
        #![trigger dc_pending(s.ev, Ev::DcCvac(a))]
        dc_pending(s.ev, Ev::DcCvac(a)) && untouched(b, a, touched) ==> line_clean(
            s2,
            b,
            a as int,
        )
    &&& forall|a: u64|
        #![trigger dc_pending(s.ev, Ev::DcIvac(a))]
        dc_pending(s.ev, Ev::DcIvac(a)) && untouched(b, a, touched) && line_clean(s, b, a as int)
            ==> reads_dram(s2, b, a as int)
}

pub open spec fn untouched(b: int, a: u64, touched: ISet<int>) -> bool {
    forall|i: int| in_line(b, a as int, i) ==> !#[trigger] touched.contains(i)
}

/// The CPU sees main memory in the line of `a`.
pub open spec fn reads_dram(s: Pe, b: int, a: int) -> bool {
    forall|i: int| in_line(b, a, i) && #[trigger] s.mem.dom().contains(i) ==> s.mem[i] == s.dram[i]
}

// @site src/arch/arm/mm/mod.rs:160 level=derived name=dc_ivac
// 作用: 让地址所在的缓存行失效, 使 CPU 之后读到设备写入内存的数据.
// 前提: 整行都归调用者, 可读可写 (dc ivac 要求地址有写权限). 设备已写完, 即行内没有字节在 sw.lent 中. 行大小 b 等于 CTR_EL0 报告的最小行. 行内没有脏字节, 否则结果取决于平台.
// 保证: 发出了对这一行的失效 (记录 DcIvac). 在后面的 dsb sy 之前, 行内每个字节 CPU 读到的是旧值或主存中的值, 不确定是哪个. 主存中的这一行不变. 其他行里设备正在写的字节 (sw.lent) 不作保证. 不改条件标志, 不动栈, 所以声明的 nostack 和 preserves_flags 属实.
// 注意: 可写这一条没有单独的条件: mem 的定义域就是调用者可读可写的字节. sw.lent 是幽灵状态, 由 axiom_lend 和 axiom_take_back 改变. 没有登记的设备写入检查不出来.
// 注意: DminLine 是各级数据缓存中最小的行. 若某一级的行更大, 一次 dc 会影响更多字节, 没有建模.
// 注意: 缓存维护操作要等随后的 dsb 才保证完成, 而循环后面没有 dsb. 所以函数返回时 CPU 仍可能读到旧数据 (dc_ivac_not_done 给出反例). 这是缺陷. 循环后若有 dsb sy, 范围内每个字节都读到主存的值 (dc_ivac_range).
// 注意: 平台可以把它做成先写回再失效, 参数 flush 表示这种情况. 有脏字节时, 写回会盖掉设备写的数据, 直接丢弃会丢失 CPU 写的数据.
// 注意: 源码没有写出"行内没有脏字节"的要求, 也没有对首尾作特殊处理. 起点向下对齐, 最后一行超出终点, 所以范围不按行对齐时, 首尾两行里范围之外 CPU 刚写的字节会丢失 (dc_ivac_loses). 空范围的起点若不对齐, 也会处理一行 (dc_empty_range).
// 注意: DmaStream 由整页组成, 行不超过一页, 所以丢失的字节属于同一个 DmaStream. 但 DmaPool 把一个 DmaStream 切成小段分给不同的使用者, 段最小 64 字节. 行比段长时, 会丢失别的使用者的数据. 现有的 DmaPool 都用 4096 字节的段, 还不会触发.
// 注意: DmaStream 的 map 和 alloc_uninit 没有先清理缓存, 所以交给设备时行内可能还有脏字节. 它们若在传输期间被写回, 也会盖掉设备写的数据.
// 注意: 缓存随时可能自己写回或丢弃一些行, 用 drift 表示, 参数 t 是执行时的状态.
pub open spec fn dc_ivac_asm(
    s: Pe,
    rs: int,
    t: Pe,
    done: bool,
    flush: bool,
    wb: ISet<int>,
    s2: Pe,
) -> bool {
    let (a, b) = (s.x[rs] as int, line_size(s));
    &&& drift(b, s, t) && t.ev == s.ev
    // dc ivac, rs
    &&& flush ==> wb_ok(t, b, a, wb)
    &&& s2 == emit(
        if done { drop_line(if flush { clean_line(t, b, a, wb) } else { t }, b, a) } else { t },
        Ev::DcIvac(s.x[rs]),
    )
}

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

pub proof fn dc_ivac_ok(
    s: Pe,
    b: int,
    rs: int,
    t: Pe,
    done: bool,
    flush: bool,
    wb: ISet<int>,
    s2: Pe,
)
    requires
        dc_ivac_req(s, b, s.x[rs]),
        dc_ivac_asm(s, rs, t, done, flush, wb, s2),
    ensures
        dc_ivac_ens(s, b, s.x[rs], s2),
        only_regs(s.x, s2.x, iset![]),
        s2.nzcv == s.nzcv,  // preserves_flags
        s2.x[SP] == s.x[SP],  // nostack
{
    let a = s.x[rs] as int;
    dmin_line_ok(s.sys[CTR_EL0]);
    assert(line_clean(t, b, a));
    if done {
        if flush {
            let c = clean_line(t, b, a, wb);
            assert(c.dram =~= t.dram);
            assert(c.dirty =~= t.dirty);
            assert(c == t);
        }
        drop_drift(b, t, a);
        drift_trans(b, s, t, drop_line(t, b, a));
        let d = drop_line(t, b, a);
        assert(drift(b, s, d));
        assert forall|i: int| #[trigger] s.mem.dom().contains(i) && !s.sw.lent.contains(i) implies drift_byte(b, s, s2, i) by {
            assert(drift_byte(b, s, d, i));
        }
    } else {
        assert forall|i: int| #[trigger] s.mem.dom().contains(i) && !s.sw.lent.contains(i) implies drift_byte(b, s, s2, i) by {
            assert(drift_byte(b, s, t, i));
        }
    }
    assert forall|i: int| in_line(b, a, i) implies #[trigger] s2.dram[i] == s.dram[i] && (s2.mem[i]
        == s.mem[i] || s2.mem[i] == s.dram[i]) by {
        assert(s.mem.dom().contains(i) && !s.sw.lent.contains(i));
        assert(drift_byte(b, s, s2, i));
        same_line(b, a, i);
        assert(line_clean(s, b, i));
    }
}

/// Two cached bytes, 0 and 1. The CPU sees `c0` and 5; main memory holds `d0`
/// and `d1`. Byte 0 is dirty if `dirty`, byte 1 is clean. Lines have 64 bytes.
pub open spec fn two_bytes(c0: u8, d0: u8, d1: u8, dirty: bool) -> Pe {
    Pe {
        mem: pe0().mem.insert(0, c0).insert(1, 5),
        cache: IMap::<int, u8>::empty().insert(0, c0).insert(1, 5),
        dram: pe0().dram.insert(0, d0).insert(1, d1),
        dirty: if dirty { iset![0int] } else { ISet::empty() },
        ..setsys(pe0(), CTR_EL0, 0x4_0000)
    }
}

/// DminLine = 4 means lines of 64 bytes.
pub proof fn line_64()
    ensures
        dmin_line(0x4_0000) == 64,
{
    assert(4u64 << ((0x4_0000u64 >> 16) & 0xf) == 64) by (bit_vector);
}

pub proof fn two_bytes_wf(b: int, c0: u8, d0: u8, d1: u8, dirty: bool)
    ensures
        line_size(two_bytes(c0, d0, d1, dirty)) == 64,
        cache_wf(two_bytes(c0, d0, d1, dirty)),
        forall|i: int| #[trigger] two_bytes(c0, d0, d1, dirty).mem.dom().contains(i),
        drift(b, two_bytes(c0, d0, d1, dirty), two_bytes(c0, d0, d1, dirty)),
{
    let s = two_bytes(c0, d0, d1, dirty);
    line_64();
    assert(s.dram.dom() =~= s.mem.dom());
}

/// Without a `dsb` the CPU may still read stale data (7) after the device wrote 9.
pub proof fn dc_ivac_not_done() -> (r: (Pe, Pe))
    ensures
        dc_ivac_req(r.0, 64, 0),
        dc_ivac_asm(r.0, 0, r.0, false, false, ISet::empty(), r.1),
        r.0.dram[0] == 9 && r.1.mem[0] == 7,
{
    two_bytes_wf(64, 7, 9, 5, false);
    let s = two_bytes(7, 9, 5, false);
    (s, emit(s, Ev::DcIvac(0)))
}

/// A range that starts at 32: rounding down to the line discards byte 0, which
/// the CPU had written.
pub proof fn dc_ivac_loses() -> (r: (Pe, Pe))
    ensures
        dc_req(r.0, 64, 32),
        r.0.x[0] == 32,
        dc_ivac_asm(r.0, 0, r.0, true, false, ISet::empty(), r.1),
        r.0.mem[0] == 7 && r.1.mem[0] == 0,
{
    two_bytes_wf(64, 7, 0, 5, true);
    let s = setx(two_bytes(7, 0, 5, true), 0, 32);
    assert(drift(64, s, s));
    (s, emit(drop_line(s, 64, 32), Ev::DcIvac(32)))
}

pub proof fn dc_ivac_sat() -> (s: Pe)
    ensures
        dc_ivac_req(s, 64, 0),
{
    line_64();
    setsys(pe0(), CTR_EL0, 0x4_0000)
}

#[verifier::external_body]
pub unsafe fn dc_ivac(addr: usize, b: Ghost<int>, Tracked(h): Tracked<&mut PeTok>)
    requires
        dc_ivac_req(old(h)@, b@, addr as u64),
    ensures
        dc_ivac_ens(old(h)@, b@, addr as u64, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/mm/mod.rs:162 level=derived name=dc_cvac
// 作用: 把地址所在缓存行的脏数据写回内存, 使不参与缓存一致性的设备能读到 CPU 写的数据.
// 前提: 整行都归调用者. 行大小 b 等于 CTR_EL0 报告的最小行. 行内没有字节正被设备写 (sw.lent).
// 保证: 发出了对这一行的写回 (记录 DcCvac). 在后面的 dsb sy 之前, 行内脏字节在主存中的值是旧值或 CPU 看到的值, 不确定是哪个. CPU 看到的脏字节不变. 没有脏字节的行在主存中不变. 其他行里设备正在写的字节不作保证. 不改条件标志, 不动栈, 所以声明的 nostack 和 preserves_flags 属实.
// 注意: 设备读完之前 CPU 不能再写这段内存. 这是对返回之后的要求, 不是执行这条指令时的条件, 所以不能写成前提. dc_cvac_range 把它写成引理的条件: 到 dsb sy 为止没有写过 (touched 为空).
// 注意: 行内只要有一个脏字节, 硬件就可能写回整行, 干净的字节也一起写回. 设备若改过同一行的其他字节, 设备写的值会被旧值盖掉 (dc_cvac_overwrites 给出反例). 参数 wb 是实际写回的字节. 首尾两行会多写回范围之外的字节.
// 注意: 循环后面没有 dsb, 所以函数返回时不保证已写回, 设备可能读到旧数据 (dc_cvac_not_done 给出反例). 这是缺陷. virtio 和 NVMe 驱动随后有 fence(SeqCst), 它编译成 dmb ish, 不是 dsb. 对不参与缓存一致性的设备, 看来不能靠它保证写回已完成.
// 注意: 循环后若有 dsb sy, 范围内每个脏字节都已写回 (dc_cvac_range).
// 注意: 缓存随时可能自己写回或丢弃一些行, 用 drift 表示, 参数 t 是执行时的状态.
pub open spec fn dc_cvac_asm(
    s: Pe,
    rs: int,
    t: Pe,
    done: bool,
    wb: ISet<int>,
    s2: Pe,
) -> bool {
    let (a, b) = (s.x[rs] as int, line_size(s));
    &&& drift(b, s, t) && t.ev == s.ev
    // dc cvac, rs
    &&& wb_ok(t, b, a, wb)
    &&& s2 == emit(if done { clean_line(t, b, a, wb) } else { t }, Ev::DcCvac(s.x[rs]))
}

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

pub proof fn dc_cvac_ok(s: Pe, b: int, rs: int, t: Pe, done: bool, wb: ISet<int>, s2: Pe)
    requires
        dc_cvac_req(s, b, s.x[rs]),
        dc_cvac_asm(s, rs, t, done, wb, s2),
    ensures
        dc_cvac_ens(s, b, s.x[rs], s2),
        only_regs(s.x, s2.x, iset![]),
        s2.nzcv == s.nzcv,  // preserves_flags
        s2.x[SP] == s.x[SP],  // nostack
{
    let a = s.x[rs] as int;
    let d = if done { clean_line(t, b, a, wb) } else { t };
    if done {
        dmin_line_ok(s.sys[CTR_EL0]);
        clean_drift(b, t, a, wb);
        drift_trans(b, s, t, d);
    }
    assert forall|i: int| #[trigger] s.mem.dom().contains(i) && !s.sw.lent.contains(i) implies drift_byte(b, s, s2, i) by {
        assert(drift_byte(b, s, d, i));
    }
    assert forall|i: int| in_line(b, a, i) implies #[trigger] s2.dram[i] == s.dram[i] || s2.dram[i]
        == s.mem[i] by {
        assert(s.mem.dom().contains(i) && !s.sw.lent.contains(i));
        assert(drift_byte(b, s, s2, i));
    }
}

/// Without a `dsb` the device may still read 0 after the CPU wrote 7.
pub proof fn dc_cvac_not_done() -> (r: (Pe, Pe))
    ensures
        dc_cvac_req(r.0, 64, 0),
        dc_cvac_asm(r.0, 0, r.0, false, iset![0int], r.1),
        r.1.mem[0] == 7 && r.1.dram[0] == 0,
{
    two_bytes_wf(64, 7, 0, 5, true);
    let s = two_bytes(7, 0, 5, true);
    assert(s.dirty.contains(0) && in_line(64, 0, 0));
    (s, emit(s, Ev::DcCvac(0)))
}

/// Byte 0 is dirty and byte 1 is a clean stale copy (5) of what the device
/// wrote (9). Writing back the line destroys the device's byte.
pub proof fn dc_cvac_overwrites() -> (r: (Pe, Pe))
    ensures
        dc_cvac_req(r.0, 64, 0),
        dc_cvac_asm(r.0, 0, r.0, true, iset![0int, 1int], r.1),
        !r.0.dirty.contains(1),
        r.0.dram[1] == 9 && r.1.dram[1] == 5,
{
    two_bytes_wf(64, 7, 0, 9, true);
    let s = two_bytes(7, 0, 9, true);
    assert(s.dirty.contains(0) && in_line(64, 0, 0));
    (s, emit(clean_line(s, 64, 0, iset![0int, 1int]), Ev::DcCvac(0)))
}

/// The line at an aligned address `a + k * b` starts there.
pub proof fn line_at(b: int, a: int, k: int, n: int)
    requires
        b > 0,
        a >= 0,
        a % b == 0,
        0 <= k < n,
        a + n * b <= u64::MAX,
    ensures
        a + k * b + b <= a + n * b,
        k * b >= 0,
        forall|i: int| #[trigger] in_line(b, a + k * b, i) <==> a + k * b <= i < a + k * b + b,
{
    assert(k * b + b <= n * b && k * b >= 0) by (nonlinear_arith)
        requires
            0 <= k < n,
            b > 0,
    ;
    let v = a + k * b;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, b);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(a / b + k, b);
    assert(v == b * (a / b + k)) by (nonlinear_arith)
        requires
            v == a + k * b,
            a == b * (a / b),
    ;
    assert((v / b) * b == v) by (nonlinear_arith)
        requires
            v == b * (a / b + k),
            v / b == a / b + k,
    ;
}

/// The k-th address the loop visits.
pub open spec fn line_va(a: int, b: int, k: int) -> u64 {
    (a + k * b) as u64
}

/// Byte `i` of `n` lines from `a` is in one of them.
pub proof fn line_of(b: int, a: int, n: nat, i: int) -> (k: int)
    requires
        b > 0,
        a >= 0,
        a % b == 0,
        a + n * b <= u64::MAX,
        a <= i < a + n * b,
    ensures
        0 <= k < n,
        in_line(b, line_va(a, b, k) as int, i),
{
    let k = (i - a) / b;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i - a, b);
    vstd::arithmetic::div_mod::lemma_mod_bound(i - a, b);
    assert(k * b <= i - a < k * b + b) by (nonlinear_arith)
        requires
            i - a == b * k + (i - a) % b,
            0 <= (i - a) % b < b,
    ;
    assert(0 <= k < n) by (nonlinear_arith)
        requires
            k * b <= i - a < k * b + b,
            0 <= i - a < n * b,
            b > 0,
    ;
    line_at(b, a, k, n as int);
    k
}

/// `n` rounds of a `dc` loop: `t(k)` is the state before round `k`, and the
/// k-th operation is `op(line_va(a, b, k))`.
pub proof fn dc_loop(b: int, a: int, n: nat, t: spec_fn(int) -> Pe, op: spec_fn(u64) -> Ev)
    requires
        cache_wf(t(0)),
        forall|v: u64| #[trigger] op(v) != Ev::Dsb("sy"@),
        forall|k: int|
            0 <= k < n ==> drift(b, #[trigger] t(k), t(k + 1)) && t(k + 1).ev == t(k).ev.push(
                op(line_va(a, b, k)),
            ),
    ensures
        drift(b, t(0), t(n as int)),
        forall|k: int| 0 <= k < n ==> dc_pending(t(n as int).ev, op(#[trigger] line_va(a, b, k))),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        dc_loop(b, a, m, t, op);
        drift_trans(b, t(0), t(m as int), t(n as int));
        assert forall|k: int| 0 <= k < n implies dc_pending(
            t(n as int).ev,
            op(#[trigger] line_va(a, b, k)),
        ) by {
            dc_pending_push(t(m as int).ev, op(line_va(a, b, m as int)), op(line_va(a, b, k)));
        }
    }
}

/// The to-device loop followed by the missing `dsb sy`: main memory holds what
/// the CPU wrote. With `n == 1` this is a single `dc cvac`.
pub proof fn dc_cvac_range(b: int, a: int, n: nat, t: spec_fn(int) -> Pe, s2: Pe)
    requires
        b > 0,
        a >= 0,
        a % b == 0,
        a + n * b <= u64::MAX,
        cache_wf(t(0)),
        forall|i: int| a <= i < a + n * b ==> !#[trigger] t(0).sw.lent.contains(i),
        forall|k: int|
            0 <= k < n ==> dc_cvac_ens(#[trigger] t(k), b, line_va(a, b, k), t(k + 1)),
        dsb_sy(t(n as int), b, ISet::empty(), s2),
    ensures
        drift(b, t(0), s2),
        forall|i: int| a <= i < a + n * b ==> !#[trigger] s2.dirty.contains(i),
        forall|i: int|
            a <= i < a + n * b && t(0).mem.dom().contains(i) && #[trigger] t(0).dirty.contains(i)
                ==> s2.dram[i] == t(0).mem[i],
{
    let op = |v: u64| Ev::DcCvac(v);
    dc_loop(b, a, n, t, op);
    drift_trans(b, t(0), t(n as int), s2);
    assert forall|i: int| a <= i < a + n * b implies !#[trigger] s2.dirty.contains(i) by {
        let k = line_of(b, a, n, i);
        assert(dc_pending(t(n as int).ev, op(line_va(a, b, k))));
        assert(untouched(b, line_va(a, b, k), ISet::empty()));
        assert(line_clean(s2, b, line_va(a, b, k) as int));
    }
    assert forall|i: int|
        a <= i < a + n * b && t(0).mem.dom().contains(i) && #[trigger] t(0).dirty.contains(
            i,
        ) implies s2.dram[i] == t(0).mem[i] by {
        assert(drift_byte(b, t(0), s2, i));
        assert(!s2.dirty.contains(i));
    }
}

/// The from-device loop followed by the missing `dsb sy`: the CPU reads what
/// the device had written, if no byte of the lines was dirty.
pub proof fn dc_ivac_range(b: int, a: int, n: nat, t: spec_fn(int) -> Pe, s2: Pe)
    requires
        b > 0,
        a >= 0,
        a % b == 0,
        a + n * b <= u64::MAX,
        cache_wf(t(0)),
        forall|i: int| a <= i < a + n * b ==> !#[trigger] t(0).dirty.contains(i),
        forall|i: int| a <= i < a + n * b ==> !#[trigger] t(0).sw.lent.contains(i),
        forall|k: int|
            0 <= k < n ==> dc_ivac_ens(#[trigger] t(k), b, line_va(a, b, k), t(k + 1)),
        dsb_sy(t(n as int), b, ISet::empty(), s2),
    ensures
        drift(b, t(0), s2),
        forall|i: int|
            a <= i < a + n * b && #[trigger] t(0).mem.dom().contains(i) ==> s2.mem[i]
                == t(0).dram[i],
{
    let op = |v: u64| Ev::DcIvac(v);
    dc_loop(b, a, n, t, op);
    drift_trans(b, t(0), t(n as int), s2);
    assert forall|i: int| a <= i < a + n * b && #[trigger] t(0).mem.dom().contains(i) implies s2.mem[i]
        == t(0).dram[i] by {
        let k = line_of(b, a, n, i);
        let v = line_va(a, b, k) as int;
        line_at(b, a, k, n as int);
        assert(line_clean(t(0), b, v));
        assert(line_clean(t(n as int), b, v));
        assert(dc_pending(t(n as int).ev, op(line_va(a, b, k))));
        assert(untouched(b, line_va(a, b, k), ISet::empty()));
        assert(reads_dram(s2, b, v));
        assert(s2.mem.dom().contains(i));
        same_line(b, v, i);
        assert(line_clean(t(0), b, i));
        assert(drift_byte(b, t(0), s2, i));
    }
}

/// The two lemmas above are not vacuous: a `dc` that was not complete, and a
/// `dsb sy` that completes it.
pub proof fn dsb_sy_sat() -> (r: (Pe, Pe, Pe, Pe))
    ensures
        dsb_sy(r.0, 64, ISet::empty(), r.1),
        r.0.ev == seq![Ev::DcCvac(0)] && r.0.dram[0] == 0 && r.1.dram[0] == 7,
        dsb_sy(r.2, 64, ISet::empty(), r.3),
        r.2.ev == seq![Ev::DcIvac(0)] && r.2.mem[0] == 7 && r.3.mem[0] == 9,
{
    reveal_with_fuel(dc_pending, 3);
    two_bytes_wf(64, 7, 0, 5, true);
    let p = two_bytes(7, 0, 5, true);
    let s = emit(p, Ev::DcCvac(0));
    assert(s.ev =~= seq![Ev::DcCvac(0)]);
    assert(s.dirty.contains(0) && in_line(64, 0, 0));
    clean_drift(64, s, 0, iset![0int]);
    let c = clean_line(s, 64, 0, iset![0int]);
    let s2 = emit(c, Ev::Dsb("sy"@));
    assert forall|i: int| #[trigger] s.mem.dom().contains(i) && !s.sw.lent.contains(i) implies drift_byte(64, s, s2, i) by {
        assert(drift_byte(64, s, c, i));
    }
    assert forall|a: u64| #[trigger] dc_pending(s.ev, Ev::DcCvac(a)) implies a == 0 by {}
    two_bytes_wf(64, 7, 9, 5, false);
    let q = two_bytes(7, 9, 5, false);
    let u = emit(q, Ev::DcIvac(0));
    assert(u.ev =~= seq![Ev::DcIvac(0)]);
    drop_drift(64, u, 0);
    let d = drop_line(u, 64, 0);
    let u2 = emit(d, Ev::Dsb("sy"@));
    assert forall|i: int| #[trigger] u.mem.dom().contains(i) && !u.sw.lent.contains(i) implies drift_byte(64, u, u2, i) by {
        assert(drift_byte(64, u, d, i));
    }
    (s, s2, u, u2)
}

/// The loop's lines, from the start rounded down, cover `start..end`.
pub proof fn dc_lines_cover(start: u64, end: u64, d: u64)
    requires
        d <= 10,  // the code asserts that a line is at most 4096 bytes
        start < end,
    ensures
        ({
            let b = 4u64 << d;
            let a = start & !((b - 1) as u64);
            &&& a % b == 0
            &&& a <= start
            &&& end <= a + steps(a as int, end as int, b as int) * b
        }),
{
    let b = 4u64 << d;
    assert(d <= 10 && b == 4u64 << d ==> 4 <= b && b <= 4096) by (bit_vector);
    let a = start & !((b - 1) as u64);
    assert(d <= 10 && b == 4u64 << d && a == start & !sub(b, 1) ==> a % b == 0 && a <= start)
        by (bit_vector);
    let n = steps(a as int, end as int, b as int);
    let m = end - a + b - 1;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m, b as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(m, b as int);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(m, b as int);
    assert(n * b == b * (m / b as int)) by (nonlinear_arith)
        requires
            n == m / b as int,
    ;
}

/// The empty range `32..32` with lines of 64 bytes still visits line 0.
pub proof fn dc_empty_range()
    ensures
        32u64 & !63 == 0,
        steps(0, 32, 64) == 1,
{
    assert(32u64 & !63 == 0) by (bit_vector);
}

pub proof fn dc_cvac_sat() -> (s: Pe)
    ensures
        dc_cvac_req(s, 64, 0),
{
    line_64();
    setsys(pe0(), CTR_EL0, 0x4_0000)
}

#[verifier::external_body]
pub unsafe fn dc_cvac(addr: usize, b: Ghost<int>, Tracked(h): Tracked<&mut PeTok>)
    requires
        dc_cvac_req(old(h)@, b@, addr as u64),
    ensures
        dc_cvac_ens(old(h)@, b@, addr as u64, final(h)@),
{
    unimplemented!()
}

// ============================================================ page table root
// @site src/arch/arm/mm/mod.rs:180 level=derived name=set_ttbr
// 作用: 把根页表地址同时写入 TTBR0_EL1 和 TTBR1_EL1, 然后 isb.
// 前提: ttbr 是根页表的物理地址, 按 4096 对齐, 小于 2^48 (所以 ASID 为 0, CnP 位为 0). 新页表已写好, 本 CPU 的页表遍历能看到 (在 sw.pt 中). 正在使用的内核代码, 数据, 栈的页 (sw.live) 在新旧页表中指向相同的物理页, 否则下一条指令就取不到.
// 保证: 两个寄存器都等于 ttbr, 随后有一条 isb; 其他都不变, 内核正在用的页仍指向原来的物理页. 旧的 TLB 项还在.
// 注意: 调用者 activate_page_table 接着调用 tlb_flush_all_excluding_global. 两步合起来后, ASID 0 的非全局项都清除, 读回的根页表就是新的 (activate_whole). 两步之间不能访问用户地址.
// 注意: 写寄存器之前没有 dsb. 新页表的写入是否已对页表遍历可见, 这里没有保证, 源码也没有说明. 所以它是调用者的前提, 现有的调用者没有给出理由.
// 注意: sw.pt 和 sw.live 是幽灵状态, 由调用者用 axiom_set_sw 声明, 不是从 mem 中的页表项算出来的. 映射的权限和内存属性没有比较.
// 注意: 第一次激活内核页表时, 旧页表是启动页表, 它用 1 GiB 的全局块映射内核代码, 新页表用较小的页或块映射同一段地址. 从写 TTBR 到后面的 tlbi vmalle1 之间, 新旧两种大小的翻译可能同时在 TLB 中. 架构要求改变块大小时先断开映射并刷新 (break-before-make), 否则可能发生 TLB 冲突异常, 或得到不确定的翻译. 这里没有先断开. Linux 换 TTBR1 时特意避开这种冲突 (cpu_replace_ttbr1 的注释). 这是读代码得出的, 没有运行验证, 规约没有建模.
// 注意: 用户和内核共用一张根页表. "用户用低半部分表项, 内核用高半部分表项"只是软件的约定. 启动代码把两边的地址宽度都设为 48 位, 所以用户页除了自己的地址, 还能从高位全为 1 的别名地址 (0xffff_0000_0000_0000 加上用户地址) 访问到. 页表项的用户权限位对别名同样有效, 启动代码也没有关闭用户态对这一半地址的访问.
// 注意: 按用户地址执行的 tlbi vaae1 不覆盖别名的 TLB 项 (user_alias 给出反例). 用户态若先访问别名, 解除映射后只刷新用户地址, 旧翻译可能还在. 按 ASID 的全部刷新可以清掉它. 这是读代码得出的, 没有运行验证.
pub open spec fn set_ttbr_asm(s: Pe, rs: int, s2: Pe) -> bool {
    let t = msr(s, TTBR0_EL1, rs);  // msr ttbr0_el1, ttbr
    let t = msr(t, TTBR1_EL1, rs);  // msr ttbr1_el1, ttbr
    // isb. If the kernel is not mapped as before, nothing is known from here on.
    kernel_kept(s, s.sys[TTBR1_EL1], s.x[rs]) ==> settle(emit(t, Ev::Isb), s2)
}

/// The walker sees both tables, and they send every page of the kernel's code,
/// data and stacks to the same frame.
pub open spec fn kernel_kept(s: Pe, old: u64, new: u64) -> bool {
    &&& s.sw.pt.dom().contains(old) && s.sw.pt.dom().contains(new)
    &&& forall|p: int| #[trigger]
        s.sw.live.contains(p) ==> s.sw.pt[old].dom().contains(p) && s.sw.pt[new].dom().contains(p)
            && s.sw.pt[new][p] == s.sw.pt[old][p]
}

/// A root page table address with ASID 0 and CnP clear.
pub open spec fn root_ok(ttbr: u64) -> bool {
    ttbr >> 48 == 0 && ttbr % 4096 == 0
}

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

pub proof fn set_ttbr_ok(s: Pe, rs: int, s2: Pe)
    requires
        set_ttbr_req(s, s.x[rs]),
        set_ttbr_asm(s, rs, s2),
    ensures
        set_ttbr_ens(s, s.x[rs], s2),
        only_regs(s.x, s2.x, iset![]),
{
}

/// The 9-bit table index at `shift` (39, 30, 21 or 12).
pub open spec fn pt_index(va: u64, shift: u64) -> u64 {
    (va >> shift) & 0x1ff
}

/// With one root in both TTBRs and 48-bit addresses on both sides, a user
/// address and its high alias walk through the same table entries, but a flush
/// of the user address leaves the alias in the TLB.
pub proof fn user_alias() -> (r: (Pe, ISet<TlbEnt>, Pe))
    ensures
        ({
            let (va, alias) = (0x1000u64, 0xffff_0000_0000_1000u64);
            &&& pt_index(va, 39) == pt_index(alias, 39)
            &&& pt_index(va, 30) == pt_index(alias, 30)
            &&& pt_index(va, 21) == pt_index(alias, 21)
            &&& pt_index(va, 12) == pt_index(alias, 12)
            &&& tlb_flush_addr_req(r.0, r.1, vaddr_to_vpn(va))
            &&& tlb_flush_addr_ens(r.0, vaddr_to_vpn(va), r.2)
            &&& r.2.tlb.contains(vaddr_to_vpn(alias) as int)
        }),
{
    let (va, alias) = (0x1000u64, 0xffff_0000_0000_1000u64);
    assert((va >> 39) & 0x1ff == (alias >> 39) & 0x1ff && (va >> 30) & 0x1ff == (alias >> 30) & 0x1ff
        && (va >> 21) & 0x1ff == (alias >> 21) & 0x1ff && (va >> 12) & 0x1ff == (alias >> 12)
        & 0x1ff) by (bit_vector)
        requires
            va == 0x1000u64,
            alias == 0xffff_0000_0000_1000u64,
    ;
    assert((0x1000u64 >> 12) & 0xfff_ffff_ffff == 1) by (bit_vector);
    assert((0xffff_0000_0000_1000u64 >> 12) & 0xfff_ffff_ffff == 0xff0_0000_0001) by (bit_vector);
    let x = vaddr_to_vpn(va);
    let p = TlbEnt { vpn: vaddr_to_vpn(alias) as int, asid: Some(0) };
    let e = iset![TlbEnt { vpn: x as int, asid: Some(0) }, p];
    let s = setx(Pe { tlb: vpns(e), ..pe0() }, 0, x);
    let t = dsb(s, e, "nshst"@);
    let t = emit(t, Ev::TlbiVa(t.x[0]));
    let t = dsb(t, e, "nsh"@);
    let s2 = emit(t, Ev::Isb);
    tlb_flush_addr_ok(s, e, 0, s2);
    assert(quiet(s.ev));
    assert(e.contains(p));
    assert(s.tlb.contains(p.vpn));
    (s, e, s2)
}

/// The whole of `activate_page_table`.
pub proof fn activate_whole(s: Pe, e: ISet<TlbEnt>, root: u64, s1: Pe, s2: Pe)
    requires
        pinned(s),  // DisabledLocalIrqGuard, or boot
        tlb_view(s, e),
        set_ttbr_req(s, root),
        set_ttbr_ens(s, root, s1),
        tlb_flush_nonglobal_ens(s1, e, s2),
    ensures
        tlb_flush_nonglobal_req(s1, e, 0),
        s2.sys[TTBR0_EL1] == root && s2.sys[TTBR1_EL1] == root,
        read_ttbr_req(s2),
        // a page cached only for ASID 0 is gone
        s2.tlb.subset_of(vpns(not_asid0(e))),
        s2.x == s.x && s2.mem == s.mem,
{
    assert(0u64 << 48 == 0) by (bit_vector);
}

pub proof fn set_ttbr_sat() -> (s: Pe)
    ensures
        set_ttbr_req(s, 0x1000),
{
    assert(0x1000u64 >> 48 == 0) by (bit_vector);
    pe0()
}

#[verifier::external_body]
pub unsafe fn set_ttbr(ttbr: usize, Tracked(h): Tracked<&mut PeTok>)
    requires
        set_ttbr_req(old(h)@, ttbr as u64),
    ensures
        set_ttbr_ens(old(h)@, ttbr as u64, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/mm/mod.rs:196 level=derived name=read_ttbr
// 作用: 读 TTBR0_EL1, 得到当前根页表的物理地址.
// 前提: TTBR0_EL1 是 set_ttbr 写入的形式: ASID 为 0, CnP 为 0, 按 4096 对齐. 启动代码写入的值也要满足.
// 保证: 返回 TTBR0_EL1 的值, 它就是根页表的物理地址; 除输出寄存器外什么都不变.
// 注意: 代码只用 debug_assert 检查 ASID. 发布版里若格式不对, 会直接返回错误的地址.
pub open spec fn read_ttbr_asm(s: Pe, rd: int, s2: Pe) -> bool {
    s2 == mrs(s, rd, TTBR0_EL1)  // mrs rd, ttbr0_el1
}

pub open spec fn read_ttbr_req(s: Pe) -> bool {
    legal(s, TTBR0_EL1) && root_ok(s.sys[TTBR0_EL1])
}

pub open spec fn read_ttbr_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[TTBR0_EL1]
    &&& root_ok(ret)
    &&& only_out(s, s2)
}

pub proof fn read_ttbr_ok(s: Pe, rd: int, s2: Pe)
    requires
        read_ttbr_req(s),
        is_reg(rd),
        read_ttbr_asm(s, rd, s2),
    ensures
        read_ttbr_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn read_ttbr_sat() -> (s: Pe)
    ensures
        read_ttbr_req(s),
{
    assert(0u64 >> 48 == 0) by (bit_vector);
    pe0()
}

#[verifier::external_body]
pub fn read_ttbr(Tracked(h): Tracked<&mut PeTok>) -> (ret: usize)
    requires
        read_ttbr_req(old(h)@),
    ensures
        read_ttbr_ens(old(h)@, ret as u64, final(h)@),
{
    unimplemented!()
}

// ============================================================ counters and features
// @site src/arch/arm/mod.rs:76 level=derived name=read_cntfrq
// 作用: 读 CNTFRQ_EL0, 得到计数器的频率 (Hz).
// 前提: CNTFRQ_EL0 可访问, 固件已把计数器的实际频率 counter_hz() 写进去.
// 保证: 返回计数器的实际频率, 即 CNTFRQ_EL0 的值; 除输出寄存器外什么都不变.
// 注意: CNTFRQ_EL0 只是固件写入的一个数, 硬件不检查它, 代码也没有检查. 若小于 TIMER_FREQ, 时钟步长算出来是 0, 时钟中断会不停触发; 若是其他错误的值, 时钟周期就不对.
pub open spec fn read_cntfrq_asm(s: Pe, rd: int, s2: Pe) -> bool {
    s2 == mrs(s, rd, CNTFRQ_EL0)  // mrs rd, cntfrq_el0
}

pub open spec fn read_cntfrq_req(s: Pe) -> bool {
    legal(s, CNTFRQ_EL0) && s.sys[CNTFRQ_EL0] == counter_hz()
}

pub open spec fn read_cntfrq_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret == s.sys[CNTFRQ_EL0]
    &&& ret == counter_hz()
    &&& only_out(s, s2)
}

pub proof fn read_cntfrq_ok(s: Pe, rd: int, s2: Pe)
    requires
        read_cntfrq_req(s),
        is_reg(rd),
        read_cntfrq_asm(s, rd, s2),
    ensures
        read_cntfrq_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn read_cntfrq_sat() -> (s: Pe)
    ensures
        read_cntfrq_req(s),
{
    setsys(pe0(), CNTFRQ_EL0, counter_hz())
}

#[verifier::external_body]
pub fn read_cntfrq(Tracked(h): Tracked<&mut PeTok>) -> (ret: u64)
    requires
        read_cntfrq_req(old(h)@),
    ensures
        read_cntfrq_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/mod.rs:86 level=derived name=read_cntvct
// 作用: 读虚拟计数器 CNTVCT_EL0, 当作时间戳.
// 前提: CNTVCT_EL0 可访问.
// 保证: 返回值不小于本 CPU 上一次读到的值. 除输出寄存器外, 通用寄存器和内存都不变.
// 注意: 寄存器说明规定, 对 CNTVCT_EL0 的各次读取按程序顺序执行. 这里还假设虚拟偏移不变, 计数没有回绕.
// 注意: 状态中的 CNTVCT_EL0 是下一次读取的下界, 不是当前值.
// 注意: 前面没有 isb, 硬件可能提前执行这次读取, 所以规约不说它与其他指令的先后. 这不影响内存安全, 但用它给一段代码计时可能不准.
pub open spec fn read_cntvct_asm(s: Pe, rd: int, now: u64, s2: Pe) -> bool {
    // mrs rd, cntvct_el0
    &&& now >= s.sys[CNTVCT_EL0]
    &&& settle(setsys(setx(s, rd, now), CNTVCT_EL0, now), s2)
}

pub open spec fn read_cntvct_req(s: Pe) -> bool {
    legal(s, CNTVCT_EL0)
}

pub open spec fn read_cntvct_ens(s: Pe, ret: u64, s2: Pe) -> bool {
    &&& ret >= s.sys[CNTVCT_EL0]
    &&& settle(Pe { x: s2.x, ..setsys(s, CNTVCT_EL0, ret) }, s2)
    &&& s2.x[SP] == s.x[SP]
}

pub proof fn read_cntvct_ok(s: Pe, rd: int, now: u64, s2: Pe)
    requires
        read_cntvct_req(s),
        is_reg(rd),
        read_cntvct_asm(s, rd, now, s2),
    ensures
        read_cntvct_ens(s, s2.x[rd], s2),
        s2.x[rd] == now,
        only_regs(s.x, s2.x, iset![rd]),
{
}

/// Two reads in a row do not go backwards.
pub proof fn read_cntvct_twice(s: Pe, r1: u64, s1: Pe, r2: u64, s2: Pe)
    requires
        read_cntvct_ens(s, r1, s1),
        read_cntvct_ens(s1, r2, s2),
    ensures
        r1 <= r2,
{
}

pub proof fn read_cntvct_sat() -> (s: Pe)
    ensures
        read_cntvct_req(s),
{
    pe0()
}

#[verifier::external_body]
pub fn read_cntvct(Tracked(h): Tracked<&mut PeTok>) -> (ret: u64)
    requires
        read_cntvct_req(old(h)@),
    ensures
        read_cntvct_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/mod.rs:107 level=derived name=enable_fpu
// 作用: 把 CPACR_EL1 设为 3 << 20, 使 EL0 和 EL1 的浮点与 SIMD 指令不再陷入.
// 前提: CPACR_EL1 可访问.
// 保证: CPACR_EL1 = 0x300000, 即 FPEN 为 0b11, 其他位都写成 0; 随后有一条 isb. 只改动 tmp.
// 注意: 是整体写入, 不保留旧值. 其他功能 (例如 SVE) 的访问位也写成 0, 源码没有说明.
pub open spec fn enable_fpu_asm(s: Pe, rd: int, s2: Pe) -> bool {
    let t = setx(s, rd, 3u64 << 20);  // mov tmp, #(3 << 20)
    let t = msr(t, CPACR_EL1, rd);  // msr cpacr_el1, tmp
    settle(emit(t, Ev::Isb), s2)  // isb
}

pub open spec fn enable_fpu_req(s: Pe) -> bool {
    legal(s, CPACR_EL1)
}

pub open spec fn enable_fpu_ens(s: Pe, s2: Pe) -> bool {
    &&& settle(Pe { x: s2.x, ..emit(setsys(s, CPACR_EL1, 0x30_0000), Ev::Isb) }, s2)
    &&& s2.x[SP] == s.x[SP]
    &&& (s2.sys[CPACR_EL1] >> 20) & 3 == 3  // FPEN
}

pub proof fn enable_fpu_ok(s: Pe, rd: int, s2: Pe)
    requires
        enable_fpu_req(s),
        is_reg(rd),
        enable_fpu_asm(s, rd, s2),
    ensures
        enable_fpu_ens(s, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    assert(3u64 << 20 == 0x30_0000 && (0x30_0000u64 >> 20) & 3 == 3) by (bit_vector);
}

pub proof fn enable_fpu_sat() -> (s: Pe)
    ensures
        enable_fpu_req(s),
{
    pe0()
}

#[verifier::external_body]
pub fn enable_fpu(Tracked(h): Tracked<&mut PeTok>)
    requires
        enable_fpu_req(old(h)@),
    ensures
        enable_fpu_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/mod.rs:121 level=derived name=enable_el0_counter
// 作用: 把 CNTKCTL_EL1 设为 2, 允许用户态读虚拟计数器和频率寄存器.
// 前提: CNTKCTL_EL1 可访问.
// 保证: CNTKCTL_EL1 = 2, 即 EL0VCTEN 为 1, 其他位都写成 0; 随后有一条 isb. 只改动 tmp.
// 注意: 其他位为 0, 所以没有允许用户态读物理计数器或访问定时器的控制寄存器.
pub open spec fn enable_el0_counter_asm(s: Pe, rd: int, s2: Pe) -> bool {
    let t = setx(s, rd, 1u64 << 1);  // mov tmp, #(1 << 1)
    let t = msr(t, CNTKCTL_EL1, rd);  // msr cntkctl_el1, tmp
    settle(emit(t, Ev::Isb), s2)  // isb
}

pub open spec fn enable_el0_counter_req(s: Pe) -> bool {
    legal(s, CNTKCTL_EL1)
}

pub open spec fn enable_el0_counter_ens(s: Pe, s2: Pe) -> bool {
    &&& settle(Pe { x: s2.x, ..emit(setsys(s, CNTKCTL_EL1, 2), Ev::Isb) }, s2)
    &&& s2.x[SP] == s.x[SP]
}

pub proof fn enable_el0_counter_ok(s: Pe, rd: int, s2: Pe)
    requires
        enable_el0_counter_req(s),
        is_reg(rd),
        enable_el0_counter_asm(s, rd, s2),
    ensures
        enable_el0_counter_ens(s, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    assert(1u64 << 1 == 2) by (bit_vector);
}

pub proof fn enable_el0_counter_sat() -> (s: Pe)
    ensures
        enable_el0_counter_req(s),
{
    pe0()
}

#[verifier::external_body]
pub fn enable_el0_counter(Tracked(h): Tracked<&mut PeTok>)
    requires
        enable_el0_counter_req(old(h)@),
    ensures
        enable_el0_counter_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// ============================================================ PSCI
/// The firmware behind `smc`/`hvc`: which of the two it answers, whether it can
/// be trusted to follow the standards, and the PSCI functions requested so far.
pub ghost struct Firmware {
    pub smc: bool,
    /// It implements PSCI and follows the SMC calling convention v1.0.
    pub psci: bool,
    pub calls: Seq<u32>,
}

pub type FwTok = Token<Firmware>;

pub spec const SYSTEM_OFF: u32 = 0x8400_0008;
pub spec const SYSTEM_RESET: u32 = 0x8400_0009;

/// x0..x17, which the SMC calling convention v1.0 lets the callee change.
pub open spec fn smccc_regs() -> ISet<int> {
    ISet::new(|r: int| 0 <= r <= 17)
}

// @site src/arch/arm/power.rs:68 level=derived name=psci_call
// 作用: 用 smc 或 hvc 请求固件关机 (SYSTEM_OFF) 或重启 (SYSTEM_RESET).
// 前提: 固件响应的指令就是 smc 参数指明的那条 (smc 或 hvc). 功能号是这两个之一. 固件实现了 PSCI, 并遵守 SMC 调用约定 v1.0.
// 保证: 成功时不返回. 若返回, 说明请求没有成功: 固件收到了这个功能号, x0 到 x17 和条件标志可能改变, x18 到 x30, 栈指针, 内存不变. 会改变的寄存器都声明了.
// 注意: 返回后 x0 中的错误码被丢弃. poweroff 和 restart 在返回后打印错误, 再停下 CPU, 不会继续运行.
// 注意: "成功时不返回"和"固件不改其他状态"都是对固件的信任, 无法从汇编证明. 它们是前提中"遵守约定" (Firmware 的 psci) 的含义: 固件不遵守约定时, 转写对调用后的状态什么也不说.
// 注意: 汇编没有声明浮点寄存器被改动. 这是对的: SMC 调用约定 (DEN0028B 2.8 节) 规定 smc 和 hvc 保留全部 SIMD 和浮点寄存器.
// 注意: 在 power::init 之前, 或设备树中没有合适的 PSCI 节点时, 函数什么都不做就返回.
/// Holds only for a call that returns. `x0` is the full register: `in("w0")`
/// fixes only its low half. x0..x17 and `nz` are whatever the firmware leaves.
pub open spec fn psci_call_asm(
    s: Pe,
    f: Firmware,
    smc: bool,
    func: u32,
    x0: u64,
    nz: u64,
    s2: Pe,
    f2: Firmware,
) -> bool {
    &&& x0 as u32 == func  // in("w0") func
    // smc #0 / hvc #0
    &&& smc == f.smc && f.psci ==> {
        &&& f2 == (Firmware { calls: f.calls.push(x0 as u32), ..f })
        &&& settle(Pe { x: s2.x, nzcv: nz, ..s }, s2)
        &&& forall|r: int| !(0 <= r <= 17) ==> #[trigger] s2.x[r] == s.x[r]
    }
}

pub open spec fn psci_call_req(f: Firmware, smc: bool, func: u32) -> bool {
    &&& f.smc == smc && f.psci
    &&& func == SYSTEM_OFF || func == SYSTEM_RESET
}

pub open spec fn psci_call_ens(s: Pe, f: Firmware, func: u32, s2: Pe, f2: Firmware) -> bool {
    &&& f2 == (Firmware { calls: f.calls.push(func), ..f })
    &&& settle(Pe { x: s2.x, nzcv: s2.nzcv, ..s }, s2)
    &&& forall|r: int| 18 <= r <= 31 ==> #[trigger] s2.x[r] == s.x[r]
}

pub proof fn psci_call_ok(
    s: Pe,
    f: Firmware,
    smc: bool,
    func: u32,
    x0: u64,
    nz: u64,
    s2: Pe,
    f2: Firmware,
)
    requires
        psci_call_req(f, smc, func),
        psci_call_asm(s, f, smc, func, x0, nz, s2, f2),
    ensures
        psci_call_ens(s, f, func, s2, f2),
        only_regs(s.x, s2.x, smccc_regs()),
{
}

pub proof fn psci_call_sat() -> (f: Firmware)
    ensures
        psci_call_req(f, true, SYSTEM_OFF),
{
    Firmware { smc: true, psci: true, calls: Seq::empty() }
}

#[verifier::external_body]
pub unsafe fn psci_call(
    smc: bool,
    func: u32,
    Tracked(h): Tracked<&mut PeTok>,
    Tracked(f): Tracked<&mut FwTok>,
)
    requires
        psci_call_req(old(f)@, smc, func),
    ensures
        psci_call_ens(old(h)@, old(f)@, func, final(h)@, final(f)@),
{
    unimplemented!()
}

// ============================================================ timer
/// The virtual timer asserts its interrupt when the counter reads `now`.
pub open spec fn timer_fires(s: Pe, now: u64) -> bool {
    &&& s.sys[CNTV_CTL_EL0] & 1 != 0  // ENABLE
    &&& s.sys[CNTV_CTL_EL0] & 2 == 0  // IMASK
    &&& now >= s.sys[CNTV_CVAL_EL0]
}

/// ENABLE and IMASK are among the bits that `settle` preserves.
pub proof fn ctl_bits(a: u64, b: u64)
    requires
        a & 3 == b & 3,
    ensures
        a & 1 == b & 1,
        a & 2 == b & 2,
{
    assert(a & 3 == b & 3 ==> a & 1 == b & 1 && a & 2 == b & 2) by (bit_vector);
}

// @site src/arch/arm/timer/mod.rs:106 level=derived name=enable_timer
// 作用: 把 CNTV_CTL_EL0 设为 1: 打开虚拟定时器, 不屏蔽它的中断.
// 前提: CNTV_CTL_EL0 可访问. 定时器的中断线已映射, 回调已注册 (sw.timer_irq).
// 保证: ENABLE 为 1, IMASK 为 0. 若 IRQ 已屏蔽, CNTV_CVAL_EL0 不变, 所以计数到达它时就产生中断. 通用寄存器只改动 tmp, 内存不变.
// 注意: sw.timer_irq 是幽灵状态, 由调用者用 axiom_set_sw 声明. init_impl 在这条指令之前先映射中断线, 再注册回调. 若没有映射, 中断到来时 claim_interrupt 会直接结束它, 时钟不走.
// 注意: CNTV_CTL_EL0 的 ISTATUS 位由硬件给出, 规约不说它是什么.
// 注意: 这时 CNTV_CVAL_EL0 还没有设置, 里面是什么都可能, 所以中断可能立即挂起 (enable_timer_early). 随后的 set_next_timer 写入未来的时刻会撤销它. timer::init 在内核第一次开中断之前调用, 所以这个中断会先挂起. 引导程序若没有屏蔽 IRQ, 只是提前进一次回调, 因为回调和 COUNTER_VAL 都已设好.
// 注意: 后面没有 isb, 生效的时刻没有保证.
pub open spec fn enable_timer_asm(s: Pe, rd: int, s2: Pe) -> bool {
    let t = setx(s, rd, 1);  // mov tmp, #1
    let t = msr(t, CNTV_CTL_EL0, rd);  // msr cntv_ctl_el0, tmp
    settle(t, s2)
}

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

pub proof fn enable_timer_ok(s: Pe, rd: int, s2: Pe)
    requires
        enable_timer_req(s),
        is_reg(rd),
        enable_timer_asm(s, rd, s2),
    ensures
        enable_timer_ens(s, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    assert(1u64 & 1 != 0 && 1u64 & 2 == 0) by (bit_vector);
    ctl_bits(s2.sys[CNTV_CTL_EL0], 1);
}

/// With a compare value left at 0 the interrupt is raised at once.
pub proof fn enable_timer_early() -> (r: (Pe, Pe))
    ensures
        enable_timer_req(r.0),
        enable_timer_asm(r.0, 0, r.1),
        forall|now: u64| #[trigger] timer_fires(r.1, now),
{
    let m = masked_state();
    let s = setsys(m, CNTV_CVAL_EL0, 0);
    let s2 = msr(setx(s, 0, 1), CNTV_CTL_EL0, 0);
    assert(1u64 & 1 != 0 && 1u64 & 2 == 0) by (bit_vector);
    (s, s2)
}

pub proof fn enable_timer_sat() -> (s: Pe)
    ensures
        enable_timer_req(s),
{
    masked_state()
}

#[verifier::external_body]
pub unsafe fn enable_timer(Tracked(h): Tracked<&mut PeTok>)
    requires
        enable_timer_req(old(h)@),
    ensures
        enable_timer_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @site src/arch/arm/timer/mod.rs:137 level=derived name=set_timer_cval
// 作用: 把下一次时钟中断的时刻写入 CNTV_CVAL_EL0.
// 前提: CNTV_CVAL_EL0 可访问.
// 保证: 若 IRQ 已屏蔽, CNTV_CVAL_EL0 等于写入的值, 计数到达这个时刻之前不会产生中断, 所以写入未来的时刻会撤销当前的中断. 若没有屏蔽, 时钟中断可能紧接着又改写它, 这两点都不保证. 现有的两处调用都屏蔽了 IRQ. 定时器的开关和屏蔽位, 通用寄存器, 内存都不变.
// 注意: CNTV_TVAL_EL0 和 ISTATUS 位会随之改变, 规约对它们不作保证.
// 注意: 前面对 COUNTER_VAL 先读后写, 屏蔽 IRQ 时才不会被另一次时钟中断打断. 这是外层函数的要求, 不是这条指令的.
// 注意: 新时刻是旧时刻加固定步长, 不看当前计数. 处理迟了一个步长以上时, 新时刻已经过去, 中断会立即再次触发, 直到追上.
// 注意: 后面没有 isb, 生效的时刻没有保证.
pub open spec fn set_timer_cval_asm(s: Pe, rs: int, s2: Pe) -> bool {
    settle(msr(s, CNTV_CVAL_EL0, rs), s2)  // msr cntv_cval_el0, rs
}

pub open spec fn set_timer_cval_req(s: Pe) -> bool {
    legal(s, CNTV_CVAL_EL0)
}

pub open spec fn set_timer_cval_ens(s: Pe, when: u64, s2: Pe) -> bool {
    &&& settle(setsys(s, CNTV_CVAL_EL0, when), s2)
    &&& irq_masked(s) ==> s2.sys[CNTV_CVAL_EL0] == when && forall|now: u64|
        now < when ==> !#[trigger] timer_fires(s2, now)
}

pub proof fn set_timer_cval_ok(s: Pe, rs: int, s2: Pe)
    requires
        set_timer_cval_req(s),
        set_timer_cval_asm(s, rs, s2),
    ensures
        set_timer_cval_ens(s, s.x[rs], s2),
        only_regs(s.x, s2.x, iset![]),
{
}

/// The end of `init_impl`: enabled, and armed for exactly `when`.
pub proof fn timer_start_ok(s: Pe, s1: Pe, when: u64, s2: Pe)
    requires
        enable_timer_req(s),
        irq_masked(s),  // from the boot protocol; IRQs are first enabled later
        enable_timer_ens(s, s1),
        legal(s, CNTV_CVAL_EL0),
        set_timer_cval_ens(s1, when, s2),
    ensures
        set_timer_cval_req(s1),
        forall|now: u64| #[trigger] timer_fires(s2, now) <==> now >= when,
{
    assert(1u64 & 1 != 0 && 1u64 & 2 == 0) by (bit_vector);
    ctl_bits(s1.sys[CNTV_CTL_EL0], 1);
    ctl_bits(s2.sys[CNTV_CTL_EL0], s1.sys[CNTV_CTL_EL0]);
}

pub proof fn set_timer_cval_sat() -> (s: Pe)
    ensures
        set_timer_cval_req(s),
{
    masked_state()
}

#[verifier::external_body]
pub unsafe fn set_timer_cval(when: usize, Tracked(h): Tracked<&mut PeTok>)
    requires
        set_timer_cval_req(old(h)@),
    ensures
        set_timer_cval_ens(old(h)@, when as u64, final(h)@),
{
    unimplemented!()
}

// ============================================================ trap setup
// @site src/arch/arm/trap/trap.rs:59 level=derived name=set_vbar
// 作用: 把 VBAR_EL1 设为异常向量表 __vectors 的地址.
// 前提: VBAR_EL1 可访问; 向量表按 2048 字节对齐 (trap.S 里有 .balign 2048). 本 CPU 上还没有设置过 (sw.vec 为假), 所以只调用一次. D, A, I, F 全部屏蔽, 所以之前和执行时都不会有中断或 SError 进来.
// 保证: VBAR_EL1 等于向量表地址, 低 11 位为 0; 记下已经设置过 (sw.vec), 其他都不变.
// 注意: "在任何陷入之前"还包括同步异常, 例如缺页. 会不会有同步异常取决于之前执行的代码, 不是一个状态能说明的, 所以前提里只有屏蔽位. 屏蔽位来自启动协议 (bsp_boot 的前提), 启动代码自己没有设置.
// 注意: 后面没有 isb. 在下一次上下文同步之前发生的异常可能仍用旧的向量表. 所以不仅调用之前, 调用之后到下一条 isb 之前也不能有异常, 函数的安全说明只写了前一半.
// 注意: 之后的陷入都跳到向量表, 所以向量表的代码必须满足自己的规约, 并在每个活动页表中都有映射. 这一点在这里表达不了, 是高阶的.
pub open spec fn set_vbar_asm(s: Pe, rs: int, s2: Pe) -> bool {
    s2 == (Pe { sw: Sw { vec: true, ..s.sw }, ..msr(s, VBAR_EL1, rs) })  // msr vbar_el1, rs
}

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

pub proof fn set_vbar_ok(s: Pe, rs: int, s2: Pe)
    requires
        set_vbar_req(s, s.x[rs]),
        set_vbar_asm(s, rs, s2),
    ensures
        set_vbar_ens(s, s.x[rs], s2),
        only_regs(s.x, s2.x, iset![]),
{
    let v = s.x[rs];
    assert(v % 2048 == 0 ==> v & 0x7ff == 0) by (bit_vector);
}

pub proof fn set_vbar_sat() -> (s: Pe)
    ensures
        set_vbar_req(s, 0),
{
    assert(0x3c0u64 & 0x3c0 == 0x3c0) by (bit_vector);
    setsys(pe0(), DAIF, 0x3c0)
}

#[verifier::external_body]
pub unsafe fn set_vbar(vectors: usize, Tracked(h): Tracked<&mut PeTok>)
    requires
        set_vbar_req(old(h)@, vectors as u64),
    ensures
        set_vbar_ens(old(h)@, vectors as u64, final(h)@),
{
    unimplemented!()
}

} // verus!
