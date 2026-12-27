// SPDX-License-Identifier: MPL-2.0
//! RISC-V (RV64, S-mode): 19 sites.
use vstd::prelude::*;

use crate::common::*;

verus! {

/// One hart as the kernel's assembly sees it.
///
/// `csr` holds only the CSRs that are legal to access here: an instruction
/// naming a CSR outside the domain would trap. For CSRs that change by
/// themselves (sip, hip, hvip, hgeip, vsip, seed) the domain is all that counts:
/// their value here is a placeholder, and no contract relates a read to it.
/// With interrupts on, a handler may run between any two instructions and
/// overwrite sepc, scause, stval, htval and htinst. "Unchanged" says what the
/// asm itself does, so rely on those five only while interrupts are off.
pub ghost struct Hart {
    /// x1..x31. x0 is hard-wired to zero, see `gx`.
    pub x: IMap<int, u64>,
    /// f0..f31 as raw bits, and fcsr.
    pub f: IMap<int, nat>,
    pub fcsr: u64,
    pub csr: IMap<int, u64>,
    pub mem: Mem,
    /// Bytes held in this hart's cache, and which of them are dirty.
    pub cache: IMap<int, u8>,
    pub dirty: ISet<int>,
    /// Main memory as a non-coherent device sees it.
    pub dram: Mem,
    /// Facts from outside the asm, see `Env`.
    pub k: Env,
}

/// What the asm takes for granted about this hart and the rest of the kernel.
/// Only a task switch changes it: `resumable` (see `switched`), and `base` and
/// `hartid` if the task comes back on another hart. The other fields are the same
/// on every hart. The sets and flags stand for properties that one machine
/// state cannot express (what some code will do); whoever owns the token has to
/// justify them, and nothing here proves them.
pub ghost struct Env {
    /// Base address of this hart's CPU-local area.
    pub base: u64,
    /// Width in bytes of the floating-point registers: 4, 8, 16, or 0 if none.
    pub flen: nat,
    /// The hart is in S-mode. In M-mode satp has no effect on fetches.
    pub smode: bool,
    /// Hart id and device tree address, as SBI passes them at boot.
    pub hartid: u64,
    pub dtb: u64,
    /// The satp mode the boot code ends up with on this hart: 9 (Sv48) or 8 (Sv39).
    pub mode: u64,
    /// Block size of cbo.clean and cbo.inval, and whether firmware allows them
    /// (menvcfg.CBCFE, menvcfg.CBIE).
    pub cbom: int,
    pub cbo_clean: bool,
    pub cbo_inval: bool,
    /// When trap_handler cannot resolve a page fault at an instruction listed in
    /// .ex_table, it resumes at the listed fixup, all else as in the frame.
    pub ex_table: bool,
    /// Addresses of code that meets the contract of trap_entry and is mapped in
    /// every page table in use.
    pub entries: ISet<u64>,
    /// (root, mode): a page table in the format of that mode which maps the
    /// running boot code at its physical and at its virtual address.
    pub roots: ISet<(u64, u64)>,
    /// Saved contexts, the registers in the order of `ctx_slots`: loading them
    /// and jumping to ra is safe, now and here.
    pub resumable: ISet<Seq<u64>>,
    /// (CSR, value): this write keeps the kernel's invariants.
    pub csr_ok: ISet<(int, u64)>,
}

pub type HartTok = Token<Hart>;

pub spec const RA: int = 1;
pub spec const SP: int = 2;
pub spec const GP: int = 3;
pub spec const T0: int = 5;
pub spec const T1: int = 6;
pub spec const T2: int = 7;
pub spec const A0: int = 10;
pub spec const A1: int = 11;
pub spec const A2: int = 12;

pub spec const SSTATUS: int = 0x100;
pub spec const STVEC: int = 0x105;
pub spec const SSCRATCH: int = 0x140;
pub spec const SEPC: int = 0x141;
pub spec const SIP: int = 0x144;
pub spec const SATP: int = 0x180;
pub spec const STIMECMP: int = 0x14D;
pub spec const SEED: int = 0x015;
pub spec const HSTATUS: int = 0x600;

pub spec const SUM: u64 = 0x4_0000;  // 1 << 18
pub spec const FS: u64 = 0x6000;  // 0b11 << 13
pub spec const SPP: u64 = 0x100;  // 1 << 8
pub spec const SIE: u64 = 0x2;  // 1 << 1
pub spec const SPV: u64 = 0x80;  // hstatus, 1 << 7
pub spec const SD: u64 = 0x8000_0000_0000_0000;  // 1 << 63, read-only summary of FS, VS, XS

// ---- instructions ----

pub open spec fn gx(s: Hart, r: int) -> u64 {
    if r == 0 { 0 } else { s.x[r] }
}

pub open spec fn setx(s: Hart, r: int, v: u64) -> Hart {
    if r == 0 { s } else { Hart { x: s.x.insert(r, v), ..s } }
}

pub open spec fn csrw(s: Hart, c: int, v: u64) -> Hart {
    Hart { csr: s.csr.insert(c, v), ..s }
}

/// Bits of sstatus that S-mode can write: SIE, SPIE, SPP, FS, SUM, MXR. UXL is WARL
/// (see `uxl_legal`). The rest are read-only (XS, and VS without the V extension),
/// WPRI, or the summary bit SD.
pub spec const SSTATUS_W: u64 = 0xc6122;
pub spec const UXL: u64 = 0x3_0000_0000;  // 0b11 << 32

/// Whether the hart supports user XLEN code `u` (1 = 32, 2 = 64). Implementation-defined:
/// most hardware has only 2; QEMU also accepts 1.
pub uninterp spec fn uxl_legal(u: u64) -> bool;

pub open spec fn sstatus_wmask(v: u64) -> u64 {
    if uxl_legal((v >> 32) & 3) { SSTATUS_W | UXL } else { SSTATUS_W }
}
pub spec const VS: u64 = 0x600;  // 0b11 << 9
pub spec const XS: u64 = 0x1_8000;  // 0b11 << 15

/// SD is set exactly when FS, VS or XS is Dirty (0b11).
#[verifier::opaque]
pub open spec fn with_sd(v: u64) -> u64 {
    if v & FS == FS || v & VS == VS || v & XS == XS { v | SD } else { v & !SD }
}

/// `csrw sstatus, v` when sstatus was `old`: only the writable bits take `v`.
#[verifier::opaque]
pub open spec fn sstatus_wr(old: u64, v: u64) -> u64 {
    let w = sstatus_wmask(v);
    with_sd((v & w) | (old & !w & !SD))
}

/// The writable bits take the written value. If the other bits already agree and
/// SD in `v` is consistent, the whole register becomes `v`.
pub proof fn sstatus_wr_ok(old: u64, v: u64)
    ensures
        sstatus_wr(old, v) & SSTATUS_W == v & SSTATUS_W,
        old & !SSTATUS_W & !SD == v & !SSTATUS_W & !SD && with_sd(v) == v ==> sstatus_wr(old, v) == v,
{
    reveal(sstatus_wr);
    reveal(with_sd);
    let w = sstatus_wmask(v);
    let x = (v & w) | (old & !w & !SD);
    assert(0xc6122u64 | 0x3_0000_0000u64 == 0x3_000c_6122u64) by (bit_vector);
    assert(w == 0xc6122u64 || w == 0x3_000c_6122u64);
    assert(x & 0xc6122u64 == v & 0xc6122u64) by (bit_vector)
        requires
            w == 0xc6122u64 || w == 0x3_000c_6122u64,
            x == (v & w) | (old & !w & !0x8000_0000_0000_0000u64);
    assert((x | 0x8000_0000_0000_0000u64) & 0xc6122u64 == x & 0xc6122u64) by (bit_vector);
    assert((x & !0x8000_0000_0000_0000u64) & 0xc6122u64 == x & 0xc6122u64) by (bit_vector);
    if old & !SSTATUS_W & !SD == v & !SSTATUS_W & !SD && with_sd(v) == v {
        assert(x == v & !0x8000_0000_0000_0000u64) by (bit_vector)
            requires
                w == 0xc6122u64 || w == 0x3_000c_6122u64,
                x == (v & w) | (old & !w & !0x8000_0000_0000_0000u64),
                old & !0xc6122u64 & !0x8000_0000_0000_0000u64 == v & !0xc6122u64 & !0x8000_0000_0000_0000u64;
        assert(x & 0x6000 == v & 0x6000 && x & 0x600 == v & 0x600 && x & 0x1_8000 == v & 0x1_8000) by (bit_vector)
            requires x == v & !0x8000_0000_0000_0000u64;
        assert(v | 0x8000_0000_0000_0000u64 == v ==> (v & !0x8000_0000_0000_0000u64) | 0x8000_0000_0000_0000u64 == v) by (bit_vector);
        assert(v & !0x8000_0000_0000_0000u64 == v ==> (v & !0x8000_0000_0000_0000u64) & !0x8000_0000_0000_0000u64 == v) by (bit_vector);
    }
}

/// `csrrw rd, c, rs`: `v` is the value of `rs` read before `rd` is written.
pub open spec fn csrrw(s: Hart, rd: int, c: int, v: u64) -> Hart {
    setx(csrw(s, c, v), rd, s.csr[c])
}

pub open spec fn csrs(s: Hart, c: int, m: u64) -> Hart {
    csrw(s, c, s.csr[c] | m)
}

pub open spec fn csrc(s: Hart, c: int, m: u64) -> Hart {
    csrw(s, c, s.csr[c] & !m)
}

pub open spec fn legal(s: Hart, c: int) -> bool {
    s.csr.dom().contains(c)
}

/// Everything but the general registers is unchanged.
pub open spec fn same_but_x(s: Hart, s2: Hart) -> bool {
    s2 == (Hart { x: s2.x, ..s }) && keeps_sp(s, s2)
}

/// A register the compiler may pick for an `asm!` operand: not sp, gp, tp, s0, s1.
pub open spec fn is_reg(r: int) -> bool {
    r == 1 || 5 <= r <= 7 || 10 <= r < 32
}

pub open spec fn keeps_sp(s: Hart, s2: Hart) -> bool {
    s2.x[SP] == s.x[SP] && s2.x[GP] == s.x[GP]
}

/// sp, gp, tp and s0..s11: what a C function leaves as it was.
pub open spec fn callee_saved(r: int) -> bool {
    2 <= r <= 4 || r == 8 || r == 9 || 18 <= r <= 27
}

pub open spec fn keeps_abi(s: Hart, s2: Hart) -> bool {
    forall|r: int| callee_saved(r) ==> #[trigger] s2.x[r] == s.x[r]
}

/// The address of `trap_entry` (trap.S).
pub uninterp spec fn trap_entry_addr() -> u64;

/// A trap taken now would be handled as one from the kernel.
pub open spec fn traps_ready(s: Hart) -> bool {
    &&& s.csr[STVEC] == trap_entry_addr() && s.k.entries.contains(trap_entry_addr())
    &&& s.csr[SSCRATCH] == 0
}

/// Supervisor interrupts are off.
pub open spec fn irq_off(s: Hart) -> bool {
    s.csr[SSTATUS] & SIE == 0
}

/// hstatus.SPV = 0, if there is an hstatus: sret does not enter a guest.
pub open spec fn spv_off(s: Hart) -> bool {
    legal(s, HSTATUS) ==> s.csr[HSTATUS] & SPV == 0
}

pub open spec fn env0() -> Env {
    Env {
        base: 0,
        flen: 8,
        smode: true,
        hartid: 0,
        dtb: 0,
        mode: 9,
        cbom: 64,
        cbo_clean: true,
        cbo_inval: true,
        ex_table: true,
        entries: iset![trap_entry_addr()],
        roots: iset![],
        resumable: iset![],
        csr_ok: iset![],
    }
}

pub open spec fn hart0() -> Hart {
    Hart {
        x: IMap::total(|r: int| 0u64),
        f: IMap::total(|r: int| 0nat),
        fcsr: 0,
        csr: IMap::total(|c: int| if c == STVEC { trap_entry_addr() } else { 0u64 }),
        mem: IMap::total(|a: int| 0u8),
        cache: IMap::empty(),
        dirty: ISet::empty(),
        dram: IMap::total(|a: int| 0u8),
        k: env0(),
    }
}

/// What the CPU reads is the cached copy if there is one, else main memory.
/// A clean cached copy may differ from `dram`: a device can write behind it.
pub open spec fn cache_wf(s: Hart) -> bool {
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

/// `s2` is `e` except that lines may have been filled or evicted meanwhile:
/// after any store nothing is known about the cache beyond its consistency.
pub open spec fn settled(s: Hart, e: Hart, s2: Hart) -> bool {
    &&& s2 == (Hart { cache: s2.cache, dirty: s2.dirty, dram: s2.dram, ..e })
    &&& cache_wf(s) ==> cache_wf(s2)
}

/// `s2` is the result `e` of a function that accessed memory. With only
/// kernel addresses (`quiet`) no fault was taken. Otherwise any number of page
/// faults may have been handled on the way: sepc, scause, stval, sip and so on
/// are arbitrary, and the handler may have slept, so another task may have
/// used the FPU, and this one may be on another hart now, with the old gp.
/// What the kernel keeps across a trap is unchanged.
/// With interrupts off the handler cannot sleep (`might_sleep` panics).
pub open spec fn finish(s: Hart, e: Hart, s2: Hart, quiet: bool) -> bool {
    if quiet {
        settled(s, e, s2)
    } else {
        &&& s2 == (Hart {
            f: s2.f,
            fcsr: s2.fcsr,
            csr: s2.csr,
            cache: s2.cache,
            dirty: s2.dirty,
            dram: s2.dram,
            k: s2.k,
            ..e
        })
        &&& s2.k == (Env { base: s2.k.base, hartid: s2.k.hartid, resumable: s2.k.resumable, ..e.k })
        &&& irq_off(e) ==> s2.k == e.k
        &&& s2.csr.dom() == e.csr.dom()
        &&& s2.csr[SSTATUS] & !SD == e.csr[SSTATUS] & !SD
        &&& forall|c: int| kept_csr(c) ==> #[trigger] s2.csr[c] == e.csr[c]
        &&& spv_off(e) ==> spv_off(s2)
        &&& cache_wf(s) ==> cache_wf(s2)
        &&& fpu_wf(s) ==> fpu_wf(s2)
    }
}

/// One way for the cache to settle: everything written back.
pub proof fn settle(s: Hart, e: Hart) -> (s2: Hart)
    ensures
        settled(s, e, s2),
        e.f == s.f && e.fcsr == s.fcsr && e.k == s.k ==> finish(s, e, s2, false),
{
    Hart { cache: IMap::empty(), dirty: ISet::empty(), dram: e.mem, ..e }
}

// ============================================================ CPU-local
// @site src/arch/riscv/cpu/local.rs:9 level=derived name=get_base
// 作用: 把 gp 复制到编译器选的寄存器, 得到本 hart 的 CPU-local 基址.
// 前提: 输出寄存器不是 x0; gp 不变量成立 (gp 等于当前 hart 的基址 s.k.base).
// 保证: 返回 gp 的值, 即本 hart 的基址; 除输出寄存器外什么都不变.
// 注意: 指令本身没有前提. gp 不变量是把结果当作基址用时才需要的, 源码没有写出它.
// 注意: 返回后任务若迁移到别的 hart, 这个基址就过期. 使用期间要关中断或禁止抢占, 这条由调用者保证.
// 注意: 陷入返回时恢复旧的 gp, 任务在缺页处理中迁移后 gp 不变量会被破坏 (已知缺陷, 见 trap 一节的 gp_after_migration).
pub open spec fn get_base_asm(s: Hart, rd: int, s2: Hart) -> bool {
    s2 == setx(s, rd, gx(s, GP))  // mv rd, gp
}

pub open spec fn get_base_req(s: Hart) -> bool {
    s.x[GP] == s.k.base
}

pub open spec fn get_base_ens(s: Hart, ret: u64, s2: Hart) -> bool {
    &&& ret == s.x[GP] && ret == s.k.base
    &&& same_but_x(s, s2)
}

pub proof fn get_base_ok(s: Hart, rd: int, s2: Hart)
    requires
        get_base_req(s),
        is_reg(rd),
        get_base_asm(s, rd, s2),
    ensures
        get_base_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn get_base_sat() -> (s: Hart)
    ensures
        get_base_req(s),
{
    hart0()
}

#[verifier::external_body]
pub fn get_base(Tracked(h): Tracked<&mut HartTok>) -> (ret: u64)
    requires
        get_base_req(old(h)@),
    ensures
        get_base_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ entropy
// @site src/arch/riscv/mod.rs:143 level=derived name=read_seed
// 作用: 用 csrrw 读一次 Zkr 的 seed CSR. 写入 zero 是规范要求的, 表示取走这次的熵.
// 前提: seed 可访问. 这要求硬件有 Zkr, 并且 M 态固件设了 mseccfg.SSEED; 代码只检查了前者.
// 保证: 返回某个 64 位值, 高 32 位为 0, 第 30, 31 位是状态. 状态为 ES16 时低 16 位是新的熵. 其他状态都不变.
// 注意: 值由硬件决定, 规约不说它是随机的. 熵的质量不在规约之内.
/// What the entropy source may return on a poll (Zkr, `seed` CSR layout).
pub open spec fn seed_value(v: u64) -> bool {
    v <= 0xffff_ffff
}

pub open spec fn read_seed_asm(s: Hart, rd: int, v: u64, s2: Hart) -> bool {
    // csrrw rd, seed, zero. The CSR is volatile: the value read is `v`, not s.csr[SEED].
    seed_value(v) && s2 == setx(s, rd, v)
}

pub open spec fn read_seed_req(s: Hart) -> bool {
    legal(s, SEED)
}

pub open spec fn read_seed_ens(s: Hart, ret: u64, s2: Hart) -> bool {
    &&& seed_value(ret)
    &&& same_but_x(s, s2)
}

pub proof fn read_seed_ok(s: Hart, rd: int, v: u64, s2: Hart)
    requires
        read_seed_req(s),
        is_reg(rd),
        read_seed_asm(s, rd, v, s2),
    ensures
        read_seed_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn read_seed_sat() -> (s: Hart)
    ensures
        read_seed_req(s),
{
    hart0()
}

#[verifier::external_body]
pub unsafe fn read_seed(Tracked(h): Tracked<&mut HartTok>) -> (ret: u64)
    requires
        read_seed_req(old(h)@),
    ensures
        read_seed_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ timer
// @site src/arch/riscv/timer/mod.rs:121 level=derived name=set_stimecmp
// 作用: 把下一次时钟中断的时刻写入 stimecmp.
// 前提: stimecmp 可访问. 这要求硬件有 Sstc, 并且 M 态固件设了 menvcfg.STCE 和 mcounteren.TM; 代码只检查了硬件.
// 保证: stimecmp 等于写入的值; 旧值被丢弃; 除 sip 外其他 CSR 不变, 内存不变. 当 time >= stimecmp 时时钟中断挂起, 所以写入未来的时刻会撤销当前的中断.
pub open spec fn set_stimecmp_asm(s: Hart, rd: int, rs: int, s2: Hart) -> bool {
    // csrrw rd, stimecmp, rs; sip.STIP follows the comparison
    s2 == csrw(csrrw(s, rd, STIMECMP, gx(s, rs)), SIP, s2.csr[SIP])
}

pub open spec fn set_stimecmp_req(s: Hart) -> bool {
    legal(s, STIMECMP)
}

pub open spec fn set_stimecmp_ens(s: Hart, when: u64, s2: Hart) -> bool {
    &&& s2.csr[STIMECMP] == when
    &&& same_but_x(csrw(csrw(s, STIMECMP, when), SIP, s2.csr[SIP]), s2)
}

/// The timer interrupt is pending exactly when this holds (Sstc).
pub open spec fn stip(s: Hart, time: u64) -> bool {
    time >= s.csr[STIMECMP]
}

pub proof fn set_stimecmp_ok(s: Hart, rd: int, rs: int, s2: Hart)
    requires
        set_stimecmp_req(s),
        is_reg(rd),
        set_stimecmp_asm(s, rd, rs, s2),
    ensures
        set_stimecmp_ens(s, gx(s, rs), s2),
        only_regs(s.x, s2.x, iset![rd]),
        forall|time: u64| time < gx(s, rs) ==> !stip(s2, time),
{
}

pub proof fn set_stimecmp_sat() -> (s: Hart)
    ensures
        set_stimecmp_req(s),
{
    hart0()
}

#[verifier::external_body]
pub unsafe fn set_stimecmp(when: u64, Tracked(h): Tracked<&mut HartTok>)
    requires
        set_stimecmp_req(old(h)@),
    ensures
        set_stimecmp_ens(old(h)@, when, final(h)@),
{
    unimplemented!()
}

// ============================================================ trap setup
// @site src/arch/riscv/trap/trap.rs:60 level=derived name=clear_sscratch
// 作用: 把 sscratch 置 0. 陷入入口用它判断来源: 0 表示来自内核.
// 前提: sscratch 可访问; 中断已关. 必须先于写 stvec, 且在任何陷入之前执行.
// 保证: sscratch = 0; 其他都不变.
// 注意: "在任何陷入之前" 中能写成状态的只有关中断. 到写完 stvec 为止也不能发生同步异常 (如缺页), 这一条是关于后面的代码的, 不是这条指令的前提, 所以没有写进 clear_sscratch_req. "先于写 stvec" 由 set_stvec 的前提 sscratch = 0 表达.
pub open spec fn clear_sscratch_asm(s: Hart, s2: Hart) -> bool {
    s2 == csrw(s, SSCRATCH, gx(s, 0))  // csrw sscratch, zero
}

pub open spec fn clear_sscratch_req(s: Hart) -> bool {
    legal(s, SSCRATCH) && irq_off(s)
}

pub open spec fn clear_sscratch_ens(s: Hart, s2: Hart) -> bool {
    s2 == csrw(s, SSCRATCH, 0)
}

pub proof fn clear_sscratch_ok(s: Hart, s2: Hart)
    requires
        clear_sscratch_req(s),
        clear_sscratch_asm(s, s2),
    ensures
        clear_sscratch_ens(s, s2),
        only_regs(s.x, s2.x, iset![]),
{
}

pub proof fn clear_sscratch_sat() -> (s: Hart)
    ensures
        clear_sscratch_req(s),
{
    assert(0u64 & 0x2 == 0) by (bit_vector);
    hart0()
}

#[verifier::external_body]
pub unsafe fn clear_sscratch(Tracked(h): Tracked<&mut HartTok>)
    requires
        clear_sscratch_req(old(h)@),
    ensures
        clear_sscratch_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @site src/arch/riscv/trap/trap.rs:62 level=derived name=set_stvec
// 作用: 把 stvec 设为陷入入口 trap_entry.
// 前提: stvec 可访问; sscratch 已为 0; 入口地址按 4 字节对齐 (低两位是模式位, 0 表示所有陷入都进同一入口); 入口处的代码满足 trap 一节的规约, 并在每个使用中的页表里都有映射 (s.k.entries).
// 保证: stvec 等于入口地址, 模式为 Direct; 其他都不变. 入口是 trap_entry 时, 之后的陷入都能被当作内核陷入处理 (traps_ready).
// 注意: "入口代码满足规约" 是高阶的, 一个机器状态表达不了, 所以用幽灵集合 s.k.entries 表示. 谁持有令牌谁负责说明它成立, 这里没有证明.
pub open spec fn set_stvec_asm(s: Hart, rs: int, s2: Hart) -> bool {
    s2 == csrw(s, STVEC, gx(s, rs))  // csrw stvec, rs
}

pub open spec fn set_stvec_req(s: Hart, entry: u64) -> bool {
    &&& legal(s, STVEC)
    &&& s.csr[SSCRATCH] == 0
    &&& entry % 4 == 0
    &&& s.k.entries.contains(entry)
}

pub open spec fn set_stvec_ens(s: Hart, entry: u64, s2: Hart) -> bool {
    &&& s2 == csrw(s, STVEC, entry)
    &&& s2.csr[STVEC] & 3 == 0  // Direct mode
    &&& entry == trap_entry_addr() ==> traps_ready(s2)
}

pub proof fn set_stvec_ok(s: Hart, rs: int, s2: Hart)
    requires
        set_stvec_req(s, gx(s, rs)),
        set_stvec_asm(s, rs, s2),
    ensures
        set_stvec_ens(s, gx(s, rs), s2),
        only_regs(s.x, s2.x, iset![]),
{
    let e = gx(s, rs);
    assert(e % 4 == 0 ==> e & 3 == 0) by (bit_vector);
}

pub proof fn set_stvec_sat() -> (s: Hart)
    ensures
        set_stvec_req(s, 0xffff_ffff_8030_0000),
{
    Hart { k: Env { entries: iset![0xffff_ffff_8030_0000u64], ..env0() }, ..hart0() }
}

#[verifier::external_body]
pub unsafe fn set_stvec(entry: u64, Tracked(h): Tracked<&mut HartTok>)
    requires
        set_stvec_req(old(h)@, entry),
    ensures
        set_stvec_ens(old(h)@, entry, final(h)@),
{
    unimplemented!()
}

// ============================================================ hypervisor CSRs
// @site src/arch/riscv/vm/csr.rs:33 level=derived name=hcsr_read
// 作用: 读一个 H 扩展的 CSR (宏为 27 个 CSR 各生成一份).
// 前提: 这个 CSR 可访问, 并且不是只在 RV32 存在的三个之一. ArchGuestMode 令牌只证明硬件有 H 扩展.
// 保证: 返回 CSR 的值; 除输出寄存器外什么都不变. hip, hvip, hgeip, vsip 四个反映中断状态, 可能随时变化, 只保证返回某个值 (hvip 只会因写入而变, 这里保守地同等对待).
// 注意: 名字带 h 后缀的三个 (vstimecmph, htimedeltah, henvcfgh) 只在 RV32 存在, 在 RV64 上访问会触发非法指令异常, 所以前提排除了它们. 宏仍然为它们生成了安全的 read.
/// Interrupt-pending CSRs change without the hart writing them.
pub open spec fn volatile_csr(c: int) -> bool {
    c == 0x644 || c == 0x645 || c == 0xe12 || c == 0x244  // hip, hvip, hgeip, vsip
}

/// `v` is what the hardware returned.
pub open spec fn hcsr_read_asm(s: Hart, c: int, rd: int, v: u64, s2: Hart) -> bool {
    &&& volatile_csr(c) || v == s.csr[c]
    &&& s2 == setx(s, rd, v)  // csrr rd, c
}

/// CSRs named by `unsafe_define_hypervisor_csrs!`.
pub open spec fn is_hcsr(c: int) -> bool {
    iset![
        0x200int, 0x204, 0x205, 0x240, 0x241, 0x242, 0x243, 0x244, 0x280, 0x24D, 0x25D,
        0x600, 0x602, 0x603, 0x604, 0x605, 0x606, 0x607, 0x60a, 0x615, 0x61a, 0x643,
        0x644, 0x645, 0x64a, 0x680, 0xe12
    ].contains(c)
}

/// vstimecmph, htimedeltah, henvcfgh: the upper halves on RV32.
pub open spec fn rv32_only(c: int) -> bool {
    c == 0x25D || c == 0x615 || c == 0x61a
}

pub open spec fn hcsr_read_req(s: Hart, c: int) -> bool {
    is_hcsr(c) && !rv32_only(c) && legal(s, c)
}

pub open spec fn hcsr_read_ens(s: Hart, c: int, ret: u64, s2: Hart) -> bool {
    (volatile_csr(c) || ret == s.csr[c]) && same_but_x(s, s2)
}

pub proof fn hcsr_read_ok(s: Hart, c: int, rd: int, v: u64, s2: Hart)
    requires
        hcsr_read_req(s, c),
        is_reg(rd),
        hcsr_read_asm(s, c, rd, v, s2),
    ensures
        hcsr_read_ens(s, c, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn hcsr_read_sat() -> (s: Hart)
    ensures
        hcsr_read_req(s, 0x600),
{
    hart0()
}

#[verifier::external_body]
pub fn hcsr_read(c: Ghost<int>, Tracked(h): Tracked<&mut HartTok>) -> (ret: u64)
    requires
        hcsr_read_req(old(h)@, c@),
    ensures
        hcsr_read_ens(old(h)@, c@, ret, final(h)@),
{
    unimplemented!()
}

// @site src/arch/riscv/vm/csr.rs:49 level=derived name=hcsr_write
// 作用: 写一个 H 扩展的 CSR.
// 前提: 这个 CSR 在 RV64 上存在, 可访问且可写 (hgeip 是只读的); 写入的值不破坏内核的不变量 (s.k.csr_ok), 例如 hgatp 必须指向有效的客户机页表.
// 保证: CSR 变为写入值经硬件规整 (WARL) 之后的结果; 寄存器和内存不变. 写与中断有关的 CSR 时, 其他中断 CSR 可能跟着变; 写 henvcfg 时 vsstatus 可能跟着变; 其余 CSR 不变.
// 注意: 哪些值保持内核不变量, 取决于内核怎样使用每个 CSR, 这里不展开, 用幽灵集合 s.k.csr_ok 表示, 由调用者说明.
// 注意: 不保证读回等于写入. 规整函数 warl 没有给出定义, 因为它取决于具体硬件. 结果可以依赖别的 CSR, 例如能写 vsip 的哪些位取决于 hideleg, 所以它的参数是写入前的全部 CSR.
/// What the hardware keeps in `c` when `v` is written while the CSRs are `csr`
/// (WARL fields, and fields that another CSR makes read-only).
pub uninterp spec fn warl(csr: IMap<int, u64>, c: int, v: u64) -> u64;

/// CSRs that share or derive bits from each other: vsie, vsip, vstimecmp, hideleg,
/// hie, htimedelta, hgeie, henvcfg, hip, hvip, hgeip.
pub open spec fn irq_csr(c: int) -> bool {
    iset![0x204int, 0x244, 0x24D, 0x603, 0x604, 0x605, 0x607, 0x60a, 0x644, 0x645, 0xe12].contains(c)
}

/// `csr2` is `csr` after `v` is written to `c`. Writing one interrupt CSR may
/// change the others.
pub open spec fn hcsr_written(csr: IMap<int, u64>, c: int, v: u64, csr2: IMap<int, u64>) -> bool {
    &&& csr2.dom() == csr.dom()
    &&& csr2[c] == warl(csr, c, v)
    // henvcfg.DTE = 0 also clears vsstatus.SDT (Ssdbltrp)
    &&& forall|k: int|
        k != c && !(irq_csr(c) && irq_csr(k)) && !(c == 0x60a && k == 0x200)
            ==> #[trigger] csr2[k] == csr[k]
}

/// CSR addresses with bits 11:10 == 0b11 are read-only.
pub open spec fn read_only(c: int) -> bool {
    c >= 0xC00
}

pub open spec fn hcsr_write_asm(s: Hart, c: int, rs: int, s2: Hart) -> bool {
    // csrw c, rs
    hcsr_written(s.csr, c, gx(s, rs), s2.csr) && s2 == (Hart { csr: s2.csr, ..s })
}

pub open spec fn hcsr_write_req(s: Hart, c: int, v: u64) -> bool {
    &&& is_hcsr(c) && !rv32_only(c) && legal(s, c)
    &&& !read_only(c)
    &&& s.k.csr_ok.contains((c, v))
}

pub open spec fn hcsr_write_ens(s: Hart, c: int, v: u64, s2: Hart) -> bool {
    hcsr_written(s.csr, c, v, s2.csr) && s2 == (Hart { csr: s2.csr, ..s })
}

pub proof fn hcsr_write_ok(s: Hart, c: int, rs: int, s2: Hart)
    requires
        hcsr_write_req(s, c, gx(s, rs)),
        hcsr_write_asm(s, c, rs, s2),
    ensures
        hcsr_write_ens(s, c, gx(s, rs), s2),
        only_regs(s.x, s2.x, iset![]),
{
}

pub proof fn hcsr_write_sat() -> (s: Hart)
    ensures
        hcsr_write_req(s, 0x600, 0),
{
    Hart { k: Env { csr_ok: iset![(0x600int, 0u64)], ..env0() }, ..hart0() }
}

#[verifier::external_body]
pub unsafe fn hcsr_write(c: Ghost<int>, v: u64, Tracked(h): Tracked<&mut HartTok>)
    requires
        hcsr_write_req(old(h)@, c@, v),
    ensures
        hcsr_write_ens(old(h)@, c@, v, final(h)@),
{
    unimplemented!()
}

// @site src/arch/riscv/vm/csr.rs:66 level=derived name=hcsr_swap
// 作用: 一条指令内交换 CSR 与寄存器, 返回旧值.
// 前提: 同 hcsr_write.
// 保证: 返回旧值 (hip, hvip, vsip 除外, 只保证返回某个值); CSR 变为写入值规整后的结果; 读和写之间不会插入本 hart 的中断. 其余同 hcsr_write.
pub open spec fn hcsr_swap_asm(s: Hart, c: int, rd: int, rs: int, old: u64, s2: Hart) -> bool {
    // csrrw rd, c, rs; `old` is what the hardware returned
    &&& volatile_csr(c) || old == s.csr[c]
    &&& hcsr_written(s.csr, c, gx(s, rs), s2.csr)
    &&& s2 == setx(Hart { csr: s2.csr, ..s }, rd, old)
}

pub open spec fn hcsr_swap_req(s: Hart, c: int, v: u64) -> bool {
    hcsr_write_req(s, c, v)
}

pub open spec fn hcsr_swap_ens(s: Hart, c: int, v: u64, ret: u64, s2: Hart) -> bool {
    &&& volatile_csr(c) || ret == s.csr[c]
    &&& hcsr_written(s.csr, c, v, s2.csr)
    &&& s2 == (Hart { x: s2.x, csr: s2.csr, ..s }) && keeps_sp(s, s2)
}

pub proof fn hcsr_swap_ok(s: Hart, c: int, rd: int, rs: int, old: u64, s2: Hart)
    requires
        hcsr_swap_req(s, c, gx(s, rs)),
        is_reg(rd),
        hcsr_swap_asm(s, c, rd, rs, old, s2),
    ensures
        hcsr_swap_ens(s, c, gx(s, rs), s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn hcsr_swap_sat() -> (s: Hart)
    ensures
        hcsr_swap_req(s, 0x600, 0),
{
    hcsr_write_sat()
}

#[verifier::external_body]
pub unsafe fn hcsr_swap(c: Ghost<int>, v: u64, Tracked(h): Tracked<&mut HartTok>) -> (ret: u64)
    requires
        hcsr_swap_req(old(h)@, c@, v),
    ensures
        hcsr_swap_ens(old(h)@, c@, v, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ DMA cache maintenance
/// Byte `i` is in the cache block of size `b` that contains `addr`.
pub open spec fn in_block(b: int, addr: u64, i: int) -> bool {
    (addr as int / b) * b <= i < (addr as int / b) * b + b
}

pub open spec fn cbo_req(s: Hart, b: int, addr: u64) -> bool {
    &&& b > 0 && b == s.k.cbom
    &&& cache_wf(s)
    &&& forall|i: int| in_block(b, addr, i) ==> #[trigger] s.mem.dom().contains(i)
}

/// Which bytes a write-back of the block may store: none if the block is
/// clean; otherwise all dirty bytes and possibly any other cached ones,
/// because hardware writes back whole blocks.
pub open spec fn wb_ok(s: Hart, b: int, addr: u64, wb: ISet<int>) -> bool {
    &&& forall|i: int| #[trigger] wb.contains(i) ==> in_block(b, addr, i) && s.cache.dom().contains(i)
    &&& forall|i: int| in_block(b, addr, i) && #[trigger] s.dirty.contains(i) ==> wb.contains(i)
    &&& (forall|i: int| in_block(b, addr, i) ==> !#[trigger] s.dirty.contains(i)) ==> wb == ISet::<
        int,
    >::empty()
}

/// `cbo.clean`: the bytes `wb` reach main memory; the block becomes clean.
pub open spec fn cbo_clean_i(s: Hart, b: int, addr: u64, wb: ISet<int>) -> Hart {
    Hart {
        dram: IMap::new(
            |i: int| s.dram.dom().contains(i),
            |i: int| if wb.contains(i) { s.cache[i] } else { s.dram[i] },
        ),
        dirty: s.dirty.difference(ISet::new(|i: int| in_block(b, addr, i))),
        ..s
    }
}

/// Discards the block from the cache without writing it back.
pub open spec fn drop_block(s: Hart, b: int, addr: u64) -> Hart {
    Hart {
        cache: IMap::new(
            |i: int| s.cache.dom().contains(i) && !in_block(b, addr, i),
            |i: int| s.cache[i],
        ),
        dirty: s.dirty.difference(ISet::new(|i: int| in_block(b, addr, i))),
        mem: IMap::new(
            |i: int| s.mem.dom().contains(i),
            |i: int| if in_block(b, addr, i) { s.dram[i] } else { s.mem[i] },
        ),
        ..s
    }
}

// @site src/arch/riscv/mm/mod.rs:154 level=derived name=cbo_clean
// 作用: 把地址所在缓存块的脏数据写回内存, 使不参与缓存一致性的设备能读到 CPU 写的数据.
// 前提: cbo.clean 可用: 硬件有 Zicbom, 固件设了 menvcfg.CBCFE (s.k.cbo_clean; 代码只检查前者). 块大小 b 与硬件一致 (s.k.cbom; 代码从设备树读). 整个块都归调用者.
// 保证: 块内每个脏字节在主存中的值变为 CPU 看到的值; CPU 看到的内存不变; 块外不变. 块里没有脏字节时主存不变.
// 注意: 硬件按整块写回. 块里只要有一个脏字节, 同一块里设备刚写的数据就可能被旧的缓存内容盖掉, 所以 CPU 和设备不能同时写同一块.
// 注意: 后面没有 fence, 写回与随后的门铃写入之间的顺序不在保证之内, 要由驱动自己加屏障.
pub open spec fn cbo_clean_asm(s: Hart, b: int, addr: u64, wb: ISet<int>, s2: Hart) -> bool {
    wb_ok(s, b, addr, wb) && s2 == cbo_clean_i(s, b, addr, wb)  // cbo.clean (addr)
}

pub open spec fn cbo_clean_req(s: Hart, b: int, addr: u64) -> bool {
    s.k.cbo_clean && cbo_req(s, b, addr)
}

pub open spec fn cbo_clean_ens(s: Hart, b: int, addr: u64, s2: Hart) -> bool {
    &&& s2 == (Hart { dram: s2.dram, dirty: s2.dirty, ..s })
    &&& cache_wf(s2)
    &&& forall|i: int| in_block(b, addr, i) && #[trigger] s.dirty.contains(i) ==> s2.dram[i] == s.mem[i]
    &&& forall|i: int|
        in_block(b, addr, i) ==> !s2.dirty.contains(i) && (#[trigger] s2.dram[i] == s.mem[i]
            || s2.dram[i] == s.dram[i])
    &&& forall|i: int| !in_block(b, addr, i) && s.mem.dom().contains(i) ==> #[trigger] s2.dram[i] == s.dram[i]
    &&& (forall|i: int| in_block(b, addr, i) ==> !#[trigger] s.dirty.contains(i)) ==> s2.dram == s.dram
    &&& s2.dirty.subset_of(s.dirty)  // nothing becomes dirty
}

pub proof fn cbo_clean_ok(s: Hart, b: int, addr: u64, wb: ISet<int>, s2: Hart)
    requires
        cbo_clean_req(s, b, addr),
        cbo_clean_asm(s, b, addr, wb, s2),
    ensures
        cbo_clean_ens(s, b, addr, s2),
        only_regs(s.x, s2.x, iset![]),
{
    assert(s2.dram.dom() =~= s.dram.dom());
    assert forall|i: int| in_block(b, addr, i) implies !s2.dirty.contains(i) && (
    #[trigger] s2.dram[i] == s.mem[i] || s2.dram[i] == s.dram[i]) by {
        assert(s.mem.dom().contains(i));
    }
    if forall|i: int| in_block(b, addr, i) ==> !#[trigger] s.dirty.contains(i) {
        assert(s2.dram =~= s.dram);
    }
}

pub proof fn cbo_clean_sat() -> (s: Hart)
    ensures
        cbo_clean_req(s, 64, 0),
{
    hart0()
}

#[verifier::external_body]
pub unsafe fn cbo_clean(addr: u64, b: Ghost<int>, Tracked(h): Tracked<&mut HartTok>)
    requires
        cbo_clean_req(old(h)@, b@, addr),
    ensures
        cbo_clean_ens(old(h)@, b@, addr, final(h)@),
{
    unimplemented!()
}

// @site src/arch/riscv/mm/mod.rs:152 level=derived name=cbo_inval
// 作用: 让地址所在的缓存块失效, 使 CPU 之后读到设备写入内存的数据.
// 前提: cbo.inval 可用: 硬件有 Zicbom, 固件设了 menvcfg.CBIE (s.k.cbo_inval; 代码只检查前者). 块大小 b 与硬件一致. 整个块都归调用者. 块内没有脏字节, 否则结果取决于固件的设置.
// 保证: 块内 CPU 看到的值变为主存中的值; 主存不变; 块外不变.
// 注意: 固件可以把 cbo.inval 设成先写回再失效 (CBIE=01) 或直接丢弃 (CBIE=11), 参数 flush 表示这两种情况. 有脏字节时, 前者会用旧数据盖掉设备写的数据, 后者会丢失 CPU 写的数据, 所以前提里要求没有脏字节. 源码没有写出这个要求.
// 注意: 其他汇编的规约在写过内存之后不再保留"哪些字节是脏的"这一信息, 所以中间隔着别的写入时, 要先 cbo.clean 才能满足这里的前提.
pub open spec fn cbo_inval_asm(
    s: Hart,
    b: int,
    addr: u64,
    flush: bool,
    wb: ISet<int>,
    s2: Hart,
) -> bool {
    // cbo.inval (addr)
    wb_ok(s, b, addr, wb) && s2 == drop_block(
        if flush { cbo_clean_i(s, b, addr, wb) } else { s },
        b,
        addr,
    )
}

pub open spec fn cbo_inval_req(s: Hart, b: int, addr: u64) -> bool {
    &&& s.k.cbo_inval
    &&& cbo_req(s, b, addr)
    &&& forall|i: int| in_block(b, addr, i) ==> !#[trigger] s.dirty.contains(i)
}

pub open spec fn cbo_inval_ens(s: Hart, b: int, addr: u64, s2: Hart) -> bool {
    &&& s2 == (Hart { mem: s2.mem, cache: s2.cache, dirty: s2.dirty, ..s })
    &&& cache_wf(s2)
    &&& forall|i: int| #[trigger]
        s.mem.dom().contains(i) ==> s2.mem[i] == (if in_block(b, addr, i) {
            s.dram[i]
        } else {
            s.mem[i]
        })
    &&& s2.dirty.subset_of(s.dirty)
}

pub proof fn cbo_inval_ok(s: Hart, b: int, addr: u64, flush: bool, wb: ISet<int>, s2: Hart)
    requires
        cbo_inval_req(s, b, addr),
        cbo_inval_asm(s, b, addr, flush, wb, s2),
    ensures
        cbo_inval_ens(s, b, addr, s2),
        only_regs(s.x, s2.x, iset![]),
{
    let c = cbo_clean_i(s, b, addr, wb);
    assert(c.dram =~= s.dram);
    assert(c.dirty =~= s.dirty);
    assert(c == s);
    assert(s2.mem.dom() =~= s.mem.dom());
}

pub proof fn cbo_inval_sat() -> (s: Hart)
    ensures
        cbo_inval_req(s, 64, 0),
{
    hart0()
}

#[verifier::external_body]
pub unsafe fn cbo_inval(addr: u64, b: Ghost<int>, Tracked(h): Tracked<&mut HartTok>)
    requires
        cbo_inval_req(old(h)@, b@, addr),
    ensures
        cbo_inval_ens(old(h)@, b@, addr, final(h)@),
{
    unimplemented!()
}

// ============================================================ fallible user access
/// Registers a `*_fallible` function may change; all are caller-saved.
pub open spec fn t_a_regs() -> ISet<int> {
    iset![T0, T1, T2, A0, A1, A2]
}

pub open spec fn fallible_req(s: Hart) -> bool {
    &&& legal(s, SSTATUS)
    &&& s.csr[SSTATUS] & SUM == 0
    &&& no_user_owned(s.mem)
}

pub proof fn sum_roundtrip(v: u64)
    requires
        v & SUM == 0,
    ensures
        (v | SUM) & !SUM == v,
{
    assert(v & 0x4_0000 == 0 ==> (v | 0x4_0000) & !0x4_0000u64 == v) by (bit_vector);
}

/// Everything except registers, memory and cache is as `finish` says, and SUM is 0 again.
pub open spec fn sum_restored(s: Hart, s2: Hart, quiet: bool) -> bool {
    &&& finish(s, Hart { x: s2.x, mem: s2.mem, ..s }, s2, quiet)
    &&& keeps_abi(s, s2)
}

/// User addresses can fault, so the trap entry must be in place, and the
/// handler must know the exception table.
pub open spec fn fault_ready(s: Hart, quiet: bool) -> bool {
    quiet || traps_ready(s) && s.k.ex_table
}

pub open spec fn sext8(b: u8) -> u64 {
    b as i8 as i64 as u64
}

pub open spec fn sext32(v: u32) -> u64 {
    v as i32 as i64 as u64
}

// @site src/arch/riscv/mm/util.rs:5 level=derived name=memcpy_fallible
// 作用: 逐字节复制 size 字节. 源或目的可以是用户内存. 遇到处理不了的缺页就停下, 返回还没有复制的字节数.
// 前提: 源和目的各自是下面三种之一: 调用者拥有的内核内存; 映射好的共享内核内存 (如 MMIO, 与用户或设备共用的页); 整个在用户空间. 进入时 sstatus.SUM = 0; 有用户地址时, 陷入入口已装好 (stvec 指向 trap_entry, sscratch = 0), 并且 trap_handler 会查异常表 (s.k.ex_table).
// 保证: 返回值 r <= size, 恰好前 size - r 个字节被复制, 其余内存不变. 两边都是内核地址时 r = 0. 都归调用者且互不重叠时, 目的内容等于源. 返回时 SUM 恢复为 0, 只改动调用者保存的寄存器.
// 注意: 用户内存随时可能被别的线程改写, 所以从用户读到的内容只知道是"某个时刻的值", 写到用户的内容不作保证.
// 注意: 有用户地址时, 途中可能处理过若干次缺页, 处理程序还可能睡眠. 所以返回后 sepc, scause, stval 等 CSR 和浮点寄存器都不作保证, 哪怕返回值是 0. 只有内核地址时它们不变. 下面三个函数也是这样.
// 注意: 处理程序睡眠后, 任务可能在别的 hart 上醒来, 这时 gp 还是旧的, 而 s.k.base 已是新 hart 的基址. 所以中断开着时, 返回后不能推出 gp 不变量, 也就不能直接调用 get_base (已知缺陷, gp_after_migration). 调用时中断已关, 处理程序就不能睡眠, gp 不变量保持. 只关抢占也能防止迁移, 但状态里没有抢占计数, 这一情形没有写进保证.
// 注意: 源和目的可以重叠. 安全的 VmSpace::reader_writer 加上 read_fallible 就能造成重叠, 这时只保证改动的范围和字节数, 不保证内容等于源.
// 注意: s.k.ex_table 的含义是: 在 .ex_table 列出的指令上发生处理不了的缺页时, trap_handler 只把返回地址改成表中的地址. 这是给定的条件, 没有从 trap_handler 的 Rust 代码证明. 异常表的内容与 .S 文件一致靠人工比对.
/// State at the head of the loop after `k` iterations.
pub open spec fn memcpy_iter(s: Hart, k: nat, obs: spec_fn(int) -> u8) -> Hart
    decreases k,
{
    if k == 0 {
        s
    } else {
        let t = memcpy_iter(s, (k - 1) as nat, obs);
        let v = obs(k - 1);
        let t = setx(t, T0, sext8(v));  // lb t0, (a1)
        let t = Hart { mem: store_byte(t.mem, t.x[A0] as int, v), ..t };  // sb t0, (a0)
        let t = setx(t, A0, (t.x[A0] + 1) as u64);  // addi a0, a0, 1
        let t = setx(t, A1, (t.x[A1] + 1) as u64);  // addi a1, a1, 1
        setx(t, A2, (t.x[A2] - 1) as u64)  // addi a2, a2, -1
    }
}

/// `k` iterations complete, then either a2 == 0 or an access of byte `k` faults.
/// A fault at the store has already loaded t0, hence the free value `junk`.
pub open spec fn memcpy_fallible_asm(
    s: Hart,
    k: nat,
    obs: spec_fn(int) -> u8,
    junk: u64,
    s2: Hart,
) -> bool {
    let (dst, src, n) = (s.x[A0] as int, s.x[A1] as int, s.x[A2] as nat);
    let s1 = csrs(setx(s, T1, SUM), SSTATUS, SUM);  // li t1, SUM; csrs sstatus, t1
    let e = memcpy_iter(s1, k, obs);
    let e = if k < n { setx(e, T0, junk) } else { e };
    &&& k <= n
    &&& obs_ok(s.mem, dst, src, k, obs)
    &&& k < n ==> may_fault(dst + k) || may_fault(src + k)  // only user memory faults
    &&& finish(s, csrc(setx(e, A0, e.x[A2]), SSTATUS, e.x[T1]), s2, dst >= max_user() && src >= max_user())  // mv a0, a2; csrc sstatus, t1; ret
}

pub open spec fn memcpy_fallible_req(s: Hart, dst: u64, src: u64, n: u64) -> bool {
    &&& fallible_req(s)
    &&& dst + n <= u64::MAX && src + n <= u64::MAX
    &&& accessible(s.mem, dst as int, n as int)
    &&& accessible(s.mem, src as int, n as int)
    &&& fault_ready(s, dst >= max_user() && src >= max_user())
}

pub open spec fn memcpy_fallible_ens(
    s: Hart,
    dst: u64,
    src: u64,
    n: u64,
    ret: u64,
    s2: Hart,
) -> bool {
    let c = n - ret;
    &&& ret <= n
    &&& sum_restored(s, s2, dst >= max_user() && src >= max_user())
    &&& mem_frame(s.mem, s2.mem, dst as int, c)
    &&& dst >= max_user() && src >= max_user() ==> ret == 0
    &&& owns(s.mem, dst as int, n as int) && owns(s.mem, src as int, n as int) && disjoint(
        dst as int,
        src as int,
        n as int,
    ) ==> ret == 0 && forall|j: int|
        0 <= j < n ==> #[trigger] s2.mem[dst + j] == s.mem[src + j]
}

pub proof fn memcpy_iter_ok(s: Hart, k: nat, obs: spec_fn(int) -> u8)
    requires
        k <= s.x[A2],
        s.x[A0] + s.x[A2] <= u64::MAX,
        s.x[A1] + s.x[A2] <= u64::MAX,
    ensures
        ({
            let t = memcpy_iter(s, k, obs);
            &&& t == (Hart { x: t.x, mem: t.mem, ..s })
            &&& t.mem == copied(s.mem, s.x[A0] as int, k, obs)
            &&& t.x[A0] == s.x[A0] + k
            &&& t.x[A1] == s.x[A1] + k
            &&& t.x[A2] == s.x[A2] - k
            &&& only_regs(s.x, t.x, iset![T0, A0, A1, A2])
        }),
    decreases k,
{
    if k > 0 {
        memcpy_iter_ok(s, (k - 1) as nat, obs);
    }
}

pub proof fn memcpy_fallible_ok(s: Hart, k: nat, obs: spec_fn(int) -> u8, junk: u64, s2: Hart)
    requires
        memcpy_fallible_req(s, s.x[A0], s.x[A1], s.x[A2]),
        memcpy_fallible_asm(s, k, obs, junk, s2),
    ensures
        memcpy_fallible_ens(s, s.x[A0], s.x[A1], s.x[A2], s2.x[A0], s2),
        only_regs(s.x, s2.x, t_a_regs()),
{
    let s1 = csrs(setx(s, T1, SUM), SSTATUS, SUM);
    let (dst, src, n) = (s.x[A0] as int, s.x[A1] as int, s.x[A2] as int);
    memcpy_iter_ok(s1, k, obs);
    copied_ok(s.mem, dst, k, obs);
    sum_roundtrip(s.csr[SSTATUS]);
    assert(csrc(csrs(s, SSTATUS, SUM), SSTATUS, SUM).csr =~= s.csr);
    if owns(s.mem, dst, n) && owns(s.mem, src, n) && disjoint(dst, src, n) {
        if k < n {
            assert(s.mem.dom().contains(dst + k) && s.mem.dom().contains(src + k));
        }
        assert forall|j: int| 0 <= j < n implies #[trigger] s2.mem[dst + j] == s.mem[src + j] by {
            assert(s.mem.dom().contains(dst + j) && s.mem.dom().contains(src + j));
            copied_ok(s.mem, dst, j as nat, obs);
        }
    }
}

pub proof fn memcpy_fallible_sat() -> (r: (Hart, Hart))
    ensures
        memcpy_fallible_req(r.0, 0, 0, 0),
        memcpy_fallible_asm(r.0, 0, |i: int| 0u8, 0, r.1),
{
    let s = Hart { mem: IMap::empty(), ..hart0() };
    assert(0u64 & 0x4_0000 == 0) by (bit_vector);
    let s1 = csrs(setx(s, T1, SUM), SSTATUS, SUM);
    let e = memcpy_iter(s1, 0, |i: int| 0u8);
    (s, settle(s, csrc(setx(e, A0, e.x[A2]), SSTATUS, e.x[T1])))
}

#[verifier::external_body]
pub unsafe fn memcpy_fallible(
    dst: *mut u8,
    src: *const u8,
    size: usize,
    Tracked(h): Tracked<&mut HartTok>,
) -> (ret: usize)
    requires
        memcpy_fallible_req(old(h)@, dst as usize as u64, src as usize as u64, size as u64),
    ensures
        memcpy_fallible_ens(
            old(h)@,
            dst as usize as u64,
            src as usize as u64,
            size as u64,
            ret as u64,
            final(h)@,
        ),
{
    unimplemented!()
}

// @site src/arch/riscv/mm/util.rs:6 level=derived name=memset_fallible
// 作用: 把 size 个字节逐个设为 value. 目的可以是用户内存. 遇到处理不了的缺页就停下, 返回还没有写的字节数.
// 前提: 目的是调用者拥有的内核内存, 或映射好的共享内核内存, 或整个在用户空间; 进入时 sstatus.SUM = 0; 有用户地址时, 陷入入口已装好, 并且 trap_handler 会查异常表.
// 保证: 返回值 r <= size, 恰好前 size - r 个字节被写成 value, 其余内存不变. 目的是内核地址时 r = 0. 返回时 SUM 恢复为 0, 只改动调用者保存的寄存器.
pub open spec fn memset_iter(s: Hart, k: nat) -> Hart
    decreases k,
{
    if k == 0 {
        s
    } else {
        let t = memset_iter(s, (k - 1) as nat);
        let t = Hart { mem: store_byte(t.mem, t.x[A0] as int, t.x[A1] as u8), ..t };  // sb a1, (a0)
        let t = setx(t, A0, (t.x[A0] + 1) as u64);  // addi a0, a0, 1
        setx(t, A2, (t.x[A2] - 1) as u64)  // addi a2, a2, -1
    }
}

pub open spec fn memset_fallible_asm(s: Hart, k: nat, s2: Hart) -> bool {
    let s1 = csrs(setx(s, T0, SUM), SSTATUS, SUM);  // li t0, SUM; csrs sstatus, t0
    let e = memset_iter(s1, k);
    &&& k <= s.x[A2]
    &&& k < s.x[A2] ==> may_fault(s.x[A0] + k)
    &&& finish(s, csrc(setx(e, A0, e.x[A2]), SSTATUS, e.x[T0]), s2, s.x[A0] >= max_user())  // mv a0, a2; csrc sstatus, t0; ret
}

pub open spec fn memset_fallible_req(s: Hart, dst: u64, n: u64) -> bool {
    &&& fallible_req(s)
    &&& dst + n <= u64::MAX
    &&& accessible(s.mem, dst as int, n as int)
    &&& fault_ready(s, dst >= max_user())
}

pub open spec fn memset_fallible_ens(
    s: Hart,
    dst: u64,
    v: u8,
    n: u64,
    ret: u64,
    s2: Hart,
) -> bool {
    &&& ret <= n
    &&& sum_restored(s, s2, dst >= max_user())
    &&& mem_frame(s.mem, s2.mem, dst as int, n - ret)
    &&& dst >= max_user() ==> ret == 0
    &&& owns(s.mem, dst as int, n as int) ==> ret == 0 && forall|i: int|
        dst <= i < dst + n ==> #[trigger] s2.mem[i] == v
}

pub proof fn memset_iter_ok(s: Hart, k: nat)
    requires
        k <= s.x[A2],
        s.x[A0] + s.x[A2] <= u64::MAX,
    ensures
        ({
            let t = memset_iter(s, k);
            &&& t == (Hart { x: t.x, mem: t.mem, ..s })
            &&& t.mem == copied(s.mem, s.x[A0] as int, k, |i: int| s.x[A1] as u8)
            &&& t.x[A0] == s.x[A0] + k
            &&& t.x[A2] == s.x[A2] - k
            &&& only_regs(s.x, t.x, iset![A0, A2])
        }),
    decreases k,
{
    if k > 0 {
        memset_iter_ok(s, (k - 1) as nat);
        assert(memset_iter(s, (k - 1) as nat).x[A1] == s.x[A1]);
    }
}

pub proof fn memset_fallible_ok(s: Hart, k: nat, s2: Hart)
    requires
        memset_fallible_req(s, s.x[A0], s.x[A2]),
        memset_fallible_asm(s, k, s2),
    ensures
        memset_fallible_ens(s, s.x[A0], s.x[A1] as u8, s.x[A2], s2.x[A0], s2),
        only_regs(s.x, s2.x, t_a_regs()),
{
    let s1 = csrs(setx(s, T0, SUM), SSTATUS, SUM);
    memset_iter_ok(s1, k);
    assert(memset_iter(s1, k).x[T0] == SUM);
    copied_ok(s.mem, s.x[A0] as int, k, |i: int| s1.x[A1] as u8);
    sum_roundtrip(s.csr[SSTATUS]);
    assert(csrc(csrs(s, SSTATUS, SUM), SSTATUS, SUM).csr =~= s.csr);
    if owns(s.mem, s.x[A0] as int, s.x[A2] as int) {
        if k < s.x[A2] {
            assert(s.mem.dom().contains(s.x[A0] + k));
        }
        assert forall|i: int| s.x[A0] <= i < s.x[A0] + s.x[A2] implies #[trigger] s2.mem[i]
            == s.x[A1] as u8 by {
            assert(s.mem.dom().contains(i));
        }
    }
}

pub proof fn memset_fallible_sat() -> (r: (Hart, Hart))
    ensures
        memset_fallible_req(r.0, 0, 0),
        memset_fallible_asm(r.0, 0, r.1),
{
    let s = Hart { mem: IMap::empty(), ..hart0() };
    assert(0u64 & 0x4_0000 == 0) by (bit_vector);
    let e = memset_iter(csrs(setx(s, T0, SUM), SSTATUS, SUM), 0);
    (s, settle(s, csrc(setx(e, A0, e.x[A2]), SSTATUS, e.x[T0])))
}

#[verifier::external_body]
pub unsafe fn memset_fallible(
    dst: *mut u8,
    value: u8,
    size: usize,
    Tracked(h): Tracked<&mut HartTok>,
) -> (ret: usize)
    requires
        memset_fallible_req(old(h)@, dst as usize as u64, size as u64),
    ensures
        memset_fallible_ens(
            old(h)@,
            dst as usize as u64,
            value,
            size as u64,
            ret as u64,
            final(h)@,
        ),
{
    unimplemented!()
}

/// An aligned 4-byte cell the atomic functions may touch.
pub open spec fn atomic_req(s: Hart, p: u64) -> bool {
    &&& fallible_req(s)
    &&& p % 4 == 0
    &&& accessible(s.mem, p as int, 4)
    &&& fault_ready(s, p >= max_user())
}

/// The value seen by an atomic access: exact if we own the cell.
pub open spec fn sees(s: Hart, p: u64, v: u32) -> bool {
    owns(s.mem, p as int, 4) ==> v == rd(s.mem, p as int, 4)
}

// @site src/arch/riscv/mm/util.rs:8 level=derived name=atomic_load_fallible
// 作用: 原子地读一个 32 位值, 零扩展后返回. 缺页且处理不了时返回全 1 (u64::MAX).
// 前提: 地址按 4 字节对齐; 是调用者拥有的内核内存, 映射好的共享内核内存, 或在用户空间; 进入时 sstatus.SUM = 0; 有用户地址时, 陷入入口已装好, 并且 trap_handler 会查异常表.
// 保证: 返回 u64::MAX 表示缺页失败, 否则返回值小于 2^32, 是该地址某个时刻的值. 两种情况不会混淆. 内存不变, SUM 恢复为 0. 是内核内存时一定成功.
// 注意: 内存序是 Relaxed, 不与其他访问建立先后关系.
pub open spec fn atomic_load_fallible_asm(s: Hart, r: Option<u32>, s2: Hart) -> bool {
    let p = s.x[A0];
    let s1 = csrs(setx(s, T0, SUM), SSTATUS, SUM);  // li t0, SUM; csrs sstatus, t0
    match r {
        // load: lwu a0, (a0); csrc sstatus, t0; ret
        Some(v) => sees(s, p, v) && finish(
            s,
            csrc(setx(s1, A0, v as u64), SSTATUS, s1.x[T0]),
            s2,
            p >= max_user(),
        ),
        // load_fault: li a0, -1; csrc sstatus, t0; ret
        None => may_fault(p as int) && finish(
            s,
            csrc(setx(s1, A0, u64::MAX), SSTATUS, s1.x[T0]),
            s2,
            false,
        ),
    }
}

pub open spec fn atomic_load_fallible_req(s: Hart, p: u64) -> bool {
    atomic_req(s, p)
}

pub open spec fn atomic_load_fallible_ens(s: Hart, p: u64, ret: u64, s2: Hart) -> bool {
    &&& ret == u64::MAX || (ret <= u32::MAX && sees(s, p, ret as u32))
    &&& p >= max_user() ==> ret != u64::MAX
    &&& sum_restored(s, s2, p >= max_user()) && s2.mem == s.mem
}

pub proof fn atomic_load_fallible_ok(s: Hart, r: Option<u32>, s2: Hart)
    requires
        atomic_load_fallible_req(s, s.x[A0]),
        atomic_load_fallible_asm(s, r, s2),
    ensures
        atomic_load_fallible_ens(s, s.x[A0], s2.x[A0], s2),
        r is None <==> s2.x[A0] == u64::MAX,
        only_regs(s.x, s2.x, t_a_regs()),
{
    sum_roundtrip(s.csr[SSTATUS]);
    assert(csrc(csrs(s, SSTATUS, SUM), SSTATUS, SUM).csr =~= s.csr);
}

pub proof fn atomic_load_fallible_sat() -> (r: (Hart, Hart))
    ensures
        atomic_load_fallible_req(r.0, r.0.x[A0]),
        atomic_load_fallible_asm(r.0, Some(0u32), r.1),
{
    let s = atomic_witness();
    let s1 = csrs(setx(s, T0, SUM), SSTATUS, SUM);
    (s, settle(s, csrc(setx(s1, A0, 0), SSTATUS, s1.x[T0])))
}

/// A hart that owns one zeroed cell just above user space.
pub proof fn atomic_witness() -> (s: Hart)
    ensures
        atomic_req(s, s.x[A0]),
        owns(s.mem, s.x[A0] as int, 4),
        rd(s.mem, s.x[A0] as int, 4) == 0,
        s.x[A1] == 0,
{
    axiom_max_user();
    let p = 0xffff_ffff_8000_0000u64;
    assert(0u64 & 0x4_0000 == 0) by (bit_vector);
    let s = Hart {
        x: hart0().x.insert(A0, p),
        mem: IMap::new(|i: int| p <= i < p + 4, |i: int| 0u8),
        ..hart0()
    };
    reveal_with_fuel(rd, 5);
    s
}

#[verifier::external_body]
pub unsafe fn atomic_load_fallible(p: *const u32, Tracked(h): Tracked<&mut HartTok>) -> (ret: u64)
    requires
        atomic_load_fallible_req(old(h)@, p as usize as u64),
    ensures
        atomic_load_fallible_ens(old(h)@, p as usize as u64, ret, final(h)@),
{
    unimplemented!()
}

// @site src/arch/riscv/mm/util.rs:9 level=derived name=atomic_cmpxchg_fallible
// 作用: 用 lr.w/sc.w 循环实现 32 位比较并交换. 返回交换前的值, 缺页且处理不了时返回全 1.
// 前提: 地址按 4 字节对齐; 是调用者拥有的内核内存, 映射好的共享内核内存 (须支持 lr/sc, 不能是设备内存), 或在用户空间; 进入时 SUM = 0; 有用户地址时, 陷入入口已装好, 并且 trap_handler 会查异常表; 编译器按 ABI 把 u32 参数符号扩展后传入.
// 保证 (实际代码): 返回值是旧值的符号扩展. 旧值等于 old_val 时内存变为 new_val, 否则不变. SUM 恢复为 0.
// 注意: Rust 文档说返回旧值, 全 1 表示缺页, 返回类型是 u64, 意味着旧值应当零扩展. 代码没有做到. 旧值为 0xffffffff 时返回值与缺页失败无法区分, 而内存可能已经改了. 下面的 cmpxchg_ambiguous 证明了这一点.
// 注意: 用户地址若映射到设备内存, lr/sc 可能触发访问异常而不是缺页, 规约没有覆盖.
// 注意: 内存序是 Relaxed. 伪失败时重试, 因此不会因为 sc.w 失败而返回.
pub open spec fn atomic_cmpxchg_fallible_asm(
    s: Hart,
    r: Option<u32>,
    junk0: u64,
    junk: u64,
    s2: Hart,
) -> bool {
    let p = s.x[A0];
    let s1 = csrs(setx(s, T2, SUM), SSTATUS, SUM);  // li t2, SUM; csrs sstatus, t2
    match r {
        // lr.w t0, (a0); bne t0, a1, done; sc.w t1, a2, (a0) succeeds; mv a0, t0; csrc; ret
        Some(v) => {
            let hit = sext32(v) == s.x[A1];
            let s1 = setx(s1, T0, sext32(v));
            let s1 = if hit { setx(s1, T1, 0) } else { setx(s1, T1, junk) };  // junk: earlier failed sc.w
            let m = if hit && owns(s.mem, p as int, 4) {
                wr(s.mem, p as int, 4, (s.x[A2] as u32) as nat)
            } else {
                s.mem
            };
            sees(s, p, v) && finish(
                s,
                csrc(setx(Hart { mem: m, ..s1 }, A0, s1.x[T0]), SSTATUS, s1.x[T2]),
                s2,
                p >= max_user(),
            )
        },
        // cmpxchg_fault: li a0, -1; csrc sstatus, t2; ret
        None => {
            let s1 = setx(setx(s1, T0, junk0), T1, junk);
            may_fault(p as int) && finish(
                s,
                csrc(setx(s1, A0, u64::MAX), SSTATUS, s1.x[T2]),
                s2,
                false,
            )
        },
    }
}

/// Shared kernel memory at `p` supports lr/sc: main memory, not a device.
pub uninterp spec fn lrsc_ok(p: int) -> bool;

pub open spec fn atomic_cmpxchg_fallible_req(s: Hart, p: u64) -> bool {
    atomic_req(s, p) && (owns(s.mem, p as int, 4) || p < max_user() || lrsc_ok(p as int))
}

pub open spec fn atomic_cmpxchg_fallible_ens(
    s: Hart,
    p: u64,
    old_val: u32,
    new_val: u32,
    ret: u64,
    s2: Hart,
) -> bool {
    &&& sum_restored(s, s2, p >= max_user())
    &&& mem_frame(s.mem, s2.mem, p as int, 4)
    &&& ret == sext32(ret as u32)  // sign-extended: not what the Rust docs promise
    &&& owns(s.mem, p as int, 4) ==> {
        let v = rd(s.mem, p as int, 4) as u32;
        &&& ret as u32 == v
        &&& rd(s2.mem, p as int, 4) == (if v == old_val { new_val } else { v }) as nat
    }
}

pub proof fn sext32_facts(a: u32, b: u32)
    ensures
        sext32(a) == sext32(b) <==> a == b,
        sext32(a) as u32 == a,
        sext32(0xffff_ffff) == u64::MAX,
{
    assert((a as i32 as i64 as u64 == b as i32 as i64 as u64) <==> a == b) by (bit_vector);
    assert((a as i32 as i64 as u64) as u32 == a) by (bit_vector);
    assert(0xffff_ffffu32 as i32 as i64 as u64 == 0xffff_ffff_ffff_ffffu64) by (bit_vector);
}

pub proof fn atomic_cmpxchg_fallible_ok(
    s: Hart,
    old_val: u32,
    new_val: u32,
    r: Option<u32>,
    junk0: u64,
    junk: u64,
    s2: Hart,
)
    requires
        atomic_cmpxchg_fallible_req(s, s.x[A0]),
        s.x[A1] == sext32(old_val),
        s.x[A2] == sext32(new_val),
        atomic_cmpxchg_fallible_asm(s, r, junk0, junk, s2),
    ensures
        atomic_cmpxchg_fallible_ens(s, s.x[A0], old_val, new_val, s2.x[A0], s2),
        r is None ==> s2.x[A0] == u64::MAX,
        only_regs(s.x, s2.x, t_a_regs()),
{
    let p = s.x[A0] as int;
    sum_roundtrip(s.csr[SSTATUS]);
    assert(csrc(csrs(s, SSTATUS, SUM), SSTATUS, SUM).csr =~= s.csr);
    sext32_facts(new_val, new_val);
    pow256_values();
    if let Some(v) = r {
        sext32_facts(v, old_val);
        wr_at(s.mem, p, 4, new_val as nat);
        rd_wr_same(s.mem, p, 4, new_val as nat);
        rd_bound(s.mem, p, 4);
    } else {
        if owns(s.mem, p, 4) {
            assert(s.mem.dom().contains(p));
        }
        sext32_facts(0xffff_ffff, 0);
        assert(0xffff_ffff_ffff_ffffu64 as u32 == 0xffff_ffffu32) by (bit_vector);
    }
}

/// The documented contract is unsatisfiable by this code: a successful
/// exchange can return exactly the value that means "page fault".
pub proof fn cmpxchg_ambiguous() -> (r: (Hart, Hart))
    ensures
        atomic_cmpxchg_fallible_req(r.0, r.0.x[A0]),
        atomic_cmpxchg_fallible_asm(r.0, Some(0xffff_ffffu32), 0, 0, r.1),
        r.1.x[A0] == u64::MAX,
        r.1.mem != r.0.mem,
{
    let w = atomic_witness();
    let p = w.x[A0] as int;
    pow256_values();
    wr_at(w.mem, p, 4, 0xffff_ffff);
    rd_wr_same(w.mem, p, 4, 0xffff_ffff);
    let s = Hart { x: w.x.insert(A1, u64::MAX).insert(A2, 0), mem: wr(w.mem, p, 4, 0xffff_ffff), ..w };
    assert(owns(s.mem, p, 4)) by {
        assert forall|i: int| p <= i < p + 4 implies #[trigger] s.mem.dom().contains(i) by {
            assert(w.mem.dom().contains(i));
        }
    }
    assert(no_user_owned(s.mem));
    sext32_facts(0xffff_ffff, 0);
    let s1 = csrs(setx(s, T2, SUM), SSTATUS, SUM);
    let s1 = setx(setx(s1, T0, u64::MAX), T1, 0);
    let m = wr(s.mem, p, 4, 0);
    rd_wr_same(s.mem, p, 4, 0);
    let s2 = settle(s, csrc(setx(Hart { mem: m, ..s1 }, A0, u64::MAX), SSTATUS, SUM));
    (s, s2)
}

pub proof fn atomic_cmpxchg_fallible_sat() -> (r: (Hart, Hart))
    ensures
        atomic_cmpxchg_fallible_req(r.0, r.0.x[A0]),
        atomic_cmpxchg_fallible_asm(r.0, Some(0xffff_ffffu32), 0, 0, r.1),
{
    cmpxchg_ambiguous()
}

#[verifier::external_body]
pub unsafe fn atomic_cmpxchg_fallible(
    p: *mut u32,
    old_val: u32,
    new_val: u32,
    Tracked(h): Tracked<&mut HartTok>,
) -> (ret: u64)
    requires
        atomic_cmpxchg_fallible_req(old(h)@, p as usize as u64),
    ensures
        atomic_cmpxchg_fallible_ens(old(h)@, p as usize as u64, old_val, new_val, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ FPU
// @site src/arch/riscv/cpu/context.rs:454 level=derived name=fpu
// 作用: 保存或恢复 32 个浮点寄存器和 fcsr. F, D, Q 三种扩展各有一对函数, 只有寄存器宽度 w 不同 (4, 8, 16 字节).
// 前提: w 等于硬件浮点寄存器的宽度 (s.k.flen), 也就是用硬件支持的最宽的扩展; 上下文内存 (32*w + 4 字节) 归调用者, 地址是 w 的倍数; 中断已关, 所以执行期间别的任务不会用到本 hart 的浮点.
// 保证: 保存后内存里依次是 f0..f31 和 fcsr, 浮点状态不变. 恢复后浮点寄存器等于内存中的值. 两者返回时 FS 都是 0 (浮点关闭), 其余 sstatus 位不变 (只读的汇总位 SD 随 FS 变化, 不作保证); 只改动 t0, t1.
// 保证: 先保存再恢复, 浮点状态与原来相同 (fpu_roundtrip).
// 注意: 在更宽的硬件上用较窄的函数会丢掉寄存器的高位, 恢复后也不等于原值, 所以前提要求宽度相等. FpuContext::new 按 Q, D, F 的次序选, 满足这一条.
// 注意: 函数无条件地把 FS 清为 0, 不恢复进入时的值.
// 注意: Q 扩展每次访问 16 字节, 而 Rust 一侧的结构 QFpuContext 只保证 8 字节对齐, 未对齐时可能陷入, 所以 w = 16 时 Rust 的类型保证不了这里的对齐前提. Q 的 64 条指令是手工编码的, 用 GNU as 汇编 fsq, flq 逐条对比过, 编码一致.
pub open spec fn fpu_width(w: nat) -> bool {
    w == 4 || w == 8 || w == 16
}

pub open spec fn fpu_size(w: nat) -> int {
    (32 * w + 4) as int
}

/// fsw/fsd/fsq f{i}, i*w(a0) for i in 0..32; frcsr t0; sw t0, 32*w(a0)
pub open spec fn fpu_saved(s: Hart, base: int, w: nat) -> Mem {
    wr(save_arr(s.mem, base, w, s.f, 32), base + 32 * w, 4, s.fcsr as nat)
}

/// `v` is `old` with FS cleared. SD is recomputed by hardware, so nothing is said about it.
pub open spec fn fs_off(old: u64, v: u64) -> bool {
    v & !SD == old & !FS & !SD
}

pub open spec fn fpu_save_asm(s: Hart, w: nat, s2: Hart) -> bool {
    let s1 = csrs(setx(s, T1, FS), SSTATUS, FS);  // li t1, FS; csrs sstatus, t1
    let s1 = Hart { mem: fpu_saved(s1, s.x[A0] as int, w), ..setx(s1, T0, s.fcsr) };
    let e = csrc(s1, SSTATUS, s1.x[T1]);  // csrc sstatus, t1; ret
    &&& s2.csr[SSTATUS] & !SD == e.csr[SSTATUS] & !SD
    &&& settled(s, csrw(e, SSTATUS, s2.csr[SSTATUS]), s2)
}

pub open spec fn fpu_load_asm(s: Hart, w: nat, s2: Hart) -> bool {
    let base = s.x[A0] as int;
    let s1 = csrs(setx(s, T1, FS), SSTATUS, FS);
    // flw/fld/flq f{i}, i*w(a0); lw t0, 32*w(a0); fscsr t0
    let t = sext32(rd(s.mem, base + 32 * w, 4) as u32);
    let s1 = Hart {
        f: load_arr(s.f, s.mem, base, w, 32),
        fcsr: t & 0xff,
        ..setx(s1, T0, t)
    };
    let e = csrc(s1, SSTATUS, s1.x[T1]);
    &&& s2.csr[SSTATUS] & !SD == e.csr[SSTATUS] & !SD
    &&& settled(s, csrw(e, SSTATUS, s2.csr[SSTATUS]), s2)
}

pub open spec fn fpu_req(s: Hart, ctx: u64, w: nat) -> bool {
    &&& fpu_width(w) && w == s.k.flen
    &&& legal(s, SSTATUS)
    &&& irq_off(s)
    &&& ctx as int % w as int == 0
    &&& s.f.dom() == IMap::<int, nat>::new(|i: int| 0 <= i < 32, |i: int| 0).dom()
    &&& cells_fit(w, s.f, 32)
    &&& s.fcsr <= 0xff
    &&& owns(s.mem, ctx as int, fpu_size(w))
    &&& ctx + fpu_size(w) <= u64::MAX
}

/// `ctx` holds this floating-point state.
pub open spec fn holds_fpu(m: Mem, ctx: int, w: nat, f: IMap<int, nat>, fcsr: u64) -> bool {
    &&& holds_arr(m, ctx, w, f, 32)
    &&& rd(m, ctx + 32 * w, 4) == fcsr as nat
}

pub open spec fn fpu_save_ens(s: Hart, ctx: u64, w: nat, s2: Hart) -> bool {
    &&& settled(s, Hart { x: s2.x, mem: s2.mem, csr: s2.csr, ..s }, s2)
    &&& fs_off(s.csr[SSTATUS], s2.csr[SSTATUS])
    &&& s2.csr =~= s.csr.insert(SSTATUS, s2.csr[SSTATUS])
    &&& mem_frame(s.mem, s2.mem, ctx as int, fpu_size(w))
    &&& holds_fpu(s2.mem, ctx as int, w, s.f, s.fcsr)
    &&& keeps_abi(s, s2)
}

pub open spec fn fpu_load_ens(s: Hart, ctx: u64, w: nat, s2: Hart) -> bool {
    &&& settled(s, Hart { x: s2.x, f: s2.f, fcsr: s2.fcsr, csr: s2.csr, ..s }, s2)
    &&& keeps_abi(s, s2)
    &&& fs_off(s.csr[SSTATUS], s2.csr[SSTATUS])
    &&& s2.csr =~= s.csr.insert(SSTATUS, s2.csr[SSTATUS])
    &&& forall|f: IMap<int, nat>, fcsr: u64|
        fcsr <= 0xff && f.dom() == s.f.dom() && #[trigger] holds_fpu(s.mem, ctx as int, w, f, fcsr)
            ==> s2.f == f && s2.fcsr == fcsr
}

pub proof fn fs_roundtrip(v: u64)
    ensures
        (v | FS) & !FS == v & !FS,
{
    assert((v | 0x6000) & !0x6000u64 == v & !0x6000u64) by (bit_vector);
}

pub proof fn fpu_save_ok(s: Hart, w: nat, s2: Hart)
    requires
        fpu_req(s, s.x[A0], w),
        fpu_save_asm(s, w, s2),
    ensures
        fpu_save_ens(s, s.x[A0], w, s2),
        only_regs(s.x, s2.x, iset![T0, T1]),
{
    let base = s.x[A0] as int;
    let m1 = save_arr(s.mem, base, w, s.f, 32);
    fs_roundtrip(s.csr[SSTATUS]);
    assert(owns(s.mem, base, (32 * w) as int));
    save_arr_ok(s.mem, base, w, s.f, 32);
    pow256_values();
    rd_wr_same(m1, base + 32 * w, 4, s.fcsr as nat);
    assert(owns(m1, base + 32 * w, 4)) by {
        assert forall|i: int| base + 32 * w <= i < base + 32 * w + 4 implies
            #[trigger] m1.dom().contains(i) by {
            assert(s.mem.dom().contains(i));
        }
    }
    wr_at(m1, base + 32 * w, 4, s.fcsr as nat);
    assert forall|i: int| #![trigger s.f[i]] 0 <= i < 32 implies rd(s2.mem, base + i * w, w)
        == s.f[i] by {
        assert(i * w + w <= 32 * w) by (nonlinear_arith)
            requires i + 1 <= 32;
        rd_wr_other(m1, base + 32 * w, 4, s.fcsr as nat, base + i * w, w);
    }
}

pub proof fn fpu_load_ok(s: Hart, w: nat, s2: Hart)
    requires
        fpu_req(s, s.x[A0], w),
        fpu_load_asm(s, w, s2),
    ensures
        fpu_load_ens(s, s.x[A0], w, s2),
        only_regs(s.x, s2.x, iset![T0, T1]),
{
    fs_roundtrip(s.csr[SSTATUS]);
    let base = s.x[A0] as int;
    assert forall|f: IMap<int, nat>, fcsr: u64|
        fcsr <= 0xff && f.dom() == s.f.dom() && #[trigger] holds_fpu(s.mem, base, w, f, fcsr) implies
        s2.f == f && s2.fcsr == fcsr by {
        assert forall|i: int| s2.f.dom().contains(i) implies s2.f[i] == f[i] by {
            assert(0 <= i < 32);
            assert(f[i] == rd(s.mem, base + i * w, w));
        }
        assert(s2.f =~= f);
        let c = fcsr as u32;
        assert(c <= 0xff ==> (c as i32 as i64 as u64) & 0xff == c as u64) by (bit_vector);
    }
}

/// Save on one hart, restore (possibly elsewhere) from the unchanged context.
pub proof fn fpu_roundtrip(a: Hart, w: nat, a2: Hart, b: Hart, b2: Hart)
    requires
        fpu_req(a, a.x[A0], w),
        fpu_save_asm(a, w, a2),
        fpu_req(b, b.x[A0], w),
        b.x[A0] == a.x[A0],
        b.mem == a2.mem,
        fpu_load_asm(b, w, b2),
    ensures
        b2.f == a.f && b2.fcsr == a.fcsr,
{
    fpu_save_ok(a, w, a2);
    fpu_load_ok(b, w, b2);
    assert(holds_fpu(b.mem, b.x[A0] as int, w, a.f, a.fcsr));
}

pub proof fn fpu_sat() -> (s: Hart)
    ensures
        fpu_req(s, 0, 8),
{
    pow256_values();
    assert(0u64 & 0x2 == 0) by (bit_vector);
    Hart { f: IMap::new(|i: int| 0 <= i < 32, |i: int| 0nat), ..hart0() }
}

#[verifier::external_body]
pub unsafe fn fpu_save(ctx: *mut u8, w: Ghost<nat>, Tracked(h): Tracked<&mut HartTok>)
    requires
        fpu_req(old(h)@, ctx as usize as u64, w@),
    ensures
        fpu_save_ens(old(h)@, ctx as usize as u64, w@, final(h)@),
{
    unimplemented!()
}

#[verifier::external_body]
pub unsafe fn fpu_load(ctx: *const u8, w: Ghost<nat>, Tracked(h): Tracked<&mut HartTok>)
    requires
        fpu_req(old(h)@, ctx as usize as u64, w@),
    ensures
        fpu_load_ens(old(h)@, ctx as usize as u64, w@, final(h)@),
{
    unimplemented!()
}

// ============================================================ task switch
// @site src/arch/riscv/task/mod.rs:7 level=derived name=context_switch
// 作用: 把当前任务的 ra, sp, s0..s11 存进 cur, 再从 nxt 装入这些寄存器并跳到其中的 ra. first_context_switch 只做后一半. kernel_task_entry_wrapper 只是调用 kernel_task_entry 的栈底.
// 前提: cur 和 nxt 两块 112 字节的上下文都归调用者, 地址是 8 的倍数, 互不重叠; 中断已关; nxt 里保存的是一个可以恢复的任务, 即其中的 14 个寄存器值在 s.k.resumable 里.
// 保证: cur 里是切换前的寄存器; 切换后的寄存器来自 nxt; 其他内存, CSR, gp 都不变.
// 保证: 切换后 cur 里的任务可以恢复, nxt 里的任务正在运行, 不能再恢复一次 (switched). 所以之后切回 cur 的前提成立, 只要它的上下文没有被改 (usage.rs 的 switch_there_and_back).
// 保证: 任务被切走后, 只要上下文没有被改, 再切回来时 ra, sp, s0..s11 与切走前完全相同 (switch_roundtrip).
// 注意: "nxt 可以恢复" 是高阶的: ra 指向的代码从那个栈继续执行必须安全. 一个机器状态表达不了它, 所以用幽灵集合 s.k.resumable 表示. 新任务的初始上下文由创建它的代码说明, 这里没有证明. 任务退出后栈会释放, 它的上下文却还在集合里, 不再切换到它要由 Rust 一侧保证. 别的 CPU 切走的任务也不会自动进入本 CPU 的集合. Rust 一侧怎样用线性令牌表达这些, 见 routes/switch-spec/switch.rs.
// 注意: 函数在另一个任务的栈上返回, 所以没有为它写可执行的桩, 以免被误当作普通函数调用. gp 不保存, 任务可以迁移到别的 hart.
pub open spec fn ctx_slots() -> Slots {
    seq![
        (RA, 0x68int), (SP, 0x0), (8int, 0x8int), (9, 0x10), (18, 0x18), (19, 0x20), (20, 0x28),
        (21, 0x30), (22, 0x38), (23, 0x40), (24, 0x48), (25, 0x50), (26, 0x58), (27, 0x60),
    ]
}

pub spec const CTX_SIZE: int = 0x70;

pub open spec fn context_switch_asm(s: Hart, s2: Hart) -> bool {
    let (nxt, cur) = (s.x[A0] as int, s.x[A1] as int);
    let m = save_regs(s.mem, cur, s.x, ctx_slots());  // sd ra, 0x68(a1) ... sd s11, 0x60(a1)
    // ld ra, 0x68(a0) ...; ret
    settled(
        s,
        Hart {
            mem: m,
            x: load_regs(s.x, m, nxt, ctx_slots()),
            k: switched(s.k, ctx_of(s.x), ctx_at(s.mem, nxt)),  // ghost
            ..s
        },
        s2,
    )
}

/// Registers as `ctx_slots` lists them, and the same read from a saved context.
pub open spec fn ctx_of(x: IMap<int, u64>) -> Seq<u64> {
    Seq::new(ctx_slots().len(), |i: int| x[ctx_slots()[i].0])
}

pub open spec fn ctx_at(m: Mem, base: int) -> Seq<u64> {
    Seq::new(ctx_slots().len(), |i: int| rd64(m, base + ctx_slots()[i].1))
}

/// A ghost step, not an instruction: the task that leaves may be resumed from
/// now on, the one that enters runs and may not be resumed a second time.
pub open spec fn switched(k: Env, out: Seq<u64>, into: Seq<u64>) -> Env {
    Env { resumable: k.resumable.remove(into).insert(out), ..k }
}

/// `first_context_switch`: the boot context is given up, not saved.
pub open spec fn entered(k: Env, into: Seq<u64>) -> Env {
    Env { resumable: k.resumable.remove(into), ..k }
}

/// The task saved at `nxt` may continue.
pub open spec fn can_resume(s: Hart, nxt: u64) -> bool {
    s.k.resumable.contains(ctx_at(s.mem, nxt as int))
}

pub open spec fn context_switch_req(s: Hart, nxt: u64, cur: u64) -> bool {
    &&& irq_off(s)
    &&& cur % 8 == 0 && nxt % 8 == 0
    &&& can_resume(s, nxt)
    &&& owns(s.mem, cur as int, CTX_SIZE)
    &&& owns(s.mem, nxt as int, CTX_SIZE)
    &&& nxt + CTX_SIZE <= cur || cur + CTX_SIZE <= nxt
}

pub open spec fn context_switch_ens(s: Hart, nxt: u64, cur: u64, s2: Hart) -> bool {
    &&& settled(s, Hart { x: s2.x, mem: s2.mem, k: s2.k, ..s }, s2)
    &&& s2.k == switched(s.k, ctx_of(s.x), ctx_at(s.mem, nxt as int))
    &&& can_resume(s2, cur)
    &&& mem_frame(s.mem, s2.mem, cur as int, CTX_SIZE)
    &&& holds_regs(s2.mem, cur as int, s.x, ctx_slots())
    &&& holds_regs(s.mem, nxt as int, s2.x, ctx_slots())  // includes the new ra, i.e. the next pc
    &&& s2.x[RA] == rd64(s.mem, nxt + 0x68) && s2.x[SP] == rd64(s.mem, nxt as int)
    &&& s2.x[GP] == s.x[GP]
}

pub proof fn ctx_slots_ok()
    ensures
        slots_ok(ctx_slots(), CTX_SIZE),
        !in_slots(ctx_slots(), GP) && !in_slots(ctx_slots(), A0) && !in_slots(ctx_slots(), A1),
{
}

pub proof fn context_switch_ok(s: Hart, s2: Hart)
    requires
        context_switch_req(s, s.x[A0], s.x[A1]),
        context_switch_asm(s, s2),
    ensures
        context_switch_ens(s, s.x[A0], s.x[A1], s2),
        only_regs(s.x, s2.x, iset![1int, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]),
{
    let l = ctx_slots();
    let (nxt, cur) = (s.x[A0] as int, s.x[A1] as int);
    ctx_slots_ok();
    save_ok(s.mem, cur, s.x, l, CTX_SIZE);
    load_ok(s.x, s2.mem, nxt, l, CTX_SIZE);
    assert forall|i: int| 0 <= i < l.len() implies rd64(s.mem, nxt + (#[trigger] l[i]).1)
        == s2.x[l[i].0] by {
        rd_eq(s.mem, s2.mem, nxt + l[i].1, 8);
    }
    assert(l[0] == (RA, 0x68int) && l[1] == (SP, 0x0int));
    assert(ctx_at(s2.mem, cur) =~= ctx_of(s.x));
    assert forall|r: int|
        !iset![1int, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].contains(r) implies
        #[trigger] s2.x[r] == s.x[r] by {
        assert(!in_slots(l, r));
    }
}

/// Task A switches away (`a` to `a2`); later somebody switches back to it
/// (`b` to `b2`) with A's saved context intact.
pub proof fn switch_roundtrip(a: Hart, a2: Hart, b: Hart, b2: Hart)
    requires
        context_switch_req(a, a.x[A0], a.x[A1]),
        context_switch_asm(a, a2),
        context_switch_req(b, b.x[A0], b.x[A1]),
        context_switch_asm(b, b2),
        b.x[A0] == a.x[A1],
        forall|i: int| a.x[A1] <= i < a.x[A1] + CTX_SIZE ==> #[trigger] b.mem[i] == a2.mem[i],
    ensures
        forall|i: int| 0 <= i < 14 ==> b2.x[(#[trigger] ctx_slots()[i]).0] == a.x[ctx_slots()[i].0],
        b2.x[RA] == a.x[RA] && b2.x[SP] == a.x[SP],
{
    let l = ctx_slots();
    ctx_slots_ok();
    context_switch_ok(a, a2);
    context_switch_ok(b, b2);
    assert forall|i: int| 0 <= i < 14 implies b2.x[(#[trigger] l[i]).0] == a.x[l[i].0] by {
        rd_eq(a2.mem, b.mem, a.x[A1] as int + l[i].1, 8);
    }
    assert(l[0].0 == RA && l[1].0 == SP);
}

/// `first_context_switch`: only the restoring half.
pub open spec fn first_context_switch_asm(s: Hart, s2: Hart) -> bool {
    s2 == (Hart {
        x: load_regs(s.x, s.mem, s.x[A0] as int, ctx_slots()),
        k: entered(s.k, ctx_at(s.mem, s.x[A0] as int)),  // ghost
        ..s
    })
}

pub proof fn first_context_switch_ok(s: Hart, s2: Hart)
    requires
        irq_off(s),
        s.x[A0] % 8 == 0,
        can_resume(s, s.x[A0]),
        owns(s.mem, s.x[A0] as int, CTX_SIZE),
        first_context_switch_asm(s, s2),
    ensures
        s2 == (Hart { x: s2.x, k: s2.k, ..s }),
        s2.k == entered(s.k, ctx_at(s.mem, s.x[A0] as int)),
        s2.x[RA] == rd64(s.mem, s.x[A0] + 0x68) && s2.x[SP] == rd64(s.mem, s.x[A0] as int),
        holds_regs(s.mem, s.x[A0] as int, s2.x, ctx_slots()),
{
    ctx_slots_ok();
    load_ok(s.x, s.mem, s.x[A0] as int, ctx_slots(), CTX_SIZE);
    assert(ctx_slots()[0] == (RA, 0x68int) && ctx_slots()[1] == (SP, 0x0int));
}

pub proof fn context_switch_sat() -> (s: Hart)
    ensures
        context_switch_req(s, 0x1000, 0x2000),
        rd64(s.mem, 0x1068) == 0xffff_ffff_8030_0000,  // ra, in the kernel image
        rd64(s.mem, 0x1000) == 0xffff_ffc0_0001_0000,  // sp
{
    assert(0u64 & 0x2 == 0) by (bit_vector);
    let z = hart0();
    let m1 = wr64(z.mem, 0x1068, 0xffff_ffff_8030_0000);
    let m = wr64(m1, 0x1000, 0xffff_ffc0_0001_0000);
    wr64_ok(z.mem, 0x1068, 0xffff_ffff_8030_0000);
    wr64_ok(m1, 0x1000, 0xffff_ffc0_0001_0000);
    rd64_frame(m1, m, 0x1000, 8, 0x1068);
    Hart { mem: m, dram: m, k: Env { resumable: iset![ctx_at(m, 0x1000)], ..z.k }, ..z }
}

// ============================================================ traps and user mode
// @site src/arch/riscv/trap/trap.rs:37 level=derived name=trap
// 作用: trap.S 是所有陷入的入口, 也包含进入用户态的 run_user. run_user 保存内核寄存器, 装入用户寄存器, sret 进入用户态. 用户态发生陷入时, trap_entry 把用户寄存器存回上下文, 恢复内核寄存器, 从 run_user 返回. 内核态发生陷入时, trap_entry 在当前栈上存一个 TrapFrame, 调用 trap_handler, 再原样恢复.
// 前提 (run_user): 上下文 (34 个字) 和栈顶下方 112 字节归调用者, 互不重叠, 地址都是 8 的倍数; 上下文地址不为 0; 调用时中断已关; 用户上下文的 sstatus 满足 SPP = 0, SIE = 0; 有 H 扩展时 hstatus.SPV = 0; 分页已打开; 陷入入口已装好 (stvec 指向 trap_entry, sscratch = 0).
// 前提 (内核态陷入): 陷入入口已装好, 中断是关的 (硬件在陷入时关掉), 栈下方至少有 272 字节可写, sp 是 8 的倍数.
// 保证 (用户态往返): run_user 返回时 sp, gp, ra, s0..s11 与调用前相同; 上下文里是陷入时的全部用户寄存器, sstatus 和 sepc; sscratch = 0; FS 和 SUM 已清除; 中断是关的; hstatus.SPV 仍为 0; stvec 和 satp 不变; scause, stval, sepc 是这次陷入的; 浮点寄存器仍是用户的.
// 保证 (内核态往返): 只要 trap_handler 不改 TrapFrame, 且返回时中断是关的, 执行 sret 之前所有寄存器和 sepc 与刚陷入时相同, sstatus 的可写位 (SIE, SPIE, SPP, FS, SUM, MXR) 也相同. 随后 sret 按 sstatus 恢复特权级和中断开关.
// 注意: csrw sstatus 只写可写位, UXL 是 WARL, 其余只读位和 SD 不受写入值影响 (sstatus_wr). 所以整个 sstatus 恢复原值还要求处理程序没有改动只读位, 并且保存的值里 SD 与 FS, VS, XS 一致.
// 注意: 用户态期间的假设写在 user_ran 里: 用户代码不能改动内核内存和特权 CSR, 只能经陷入离开. 它是关于硬件隔离和页表的公理, 没有证明.
// 注意: SPP = 0, SIE = 0 这个前提源码没有写成 Safety 注释. SPP 不为 0 时 sret 会以内核权限跳到用户给的地址.
// 注意: 调用时中断必须已关, 因为写 sscratch 之后, 恢复 sstatus 之前, 当前的 SIE 仍起作用, 这时来的中断会被当作来自用户态. 源码用 DisabledLocalIrqGuard 参数表达它.
// 注意: hstatus.SPV = 1 时 sret 进入的是客户机的 VU 模式, 用的是客户机页表. 目前没有代码写 hstatus, 所以没有问题; 将来虚拟化代码设了 SPV, 又在进入客户机之前回到 run_user, 就会出错. 源码没有写出这个前提.
// 注意: 陷入返回会恢复旧的 gp. 处理程序睡眠后若迁移到别的 hart, gp 就指向错误的 CPU (已知缺陷, gp_after_migration). tp 不保存: 从 run_user 返回后 tp 是用户的值, 内核不使用它. 从入口到清 sscratch 之间再次陷入会被误当作来自用户态.
/// x1, x3, x4, ..., x31 at word offsets equal to their numbers.
pub open spec fn frame_slots() -> Slots {
    Seq::new(30, |i: int| if i == 0 { (1int, 8int) } else { (i + 2, (i + 2) * 8) })
}

pub spec const FRAME_SIZE: int = 272;  // 34 words: x0..x31, sstatus, sepc

/// s0..s11, ra, gp on the kernel stack, words 0..14.
pub open spec fn kstack_slots() -> Slots {
    seq![
        (8int, 0int), (9, 8), (18, 16), (19, 24), (20, 32), (21, 40), (22, 48), (23, 56), (24, 64),
        (25, 72), (26, 80), (27, 88), (RA, 96), (GP, 104),
    ]
}

pub spec const KSAVE: int = 112;

/// `_trap_return`: sp points at a frame; everything is loaded from it.
pub open spec fn trap_return(s: Hart) -> Hart {
    let f = s.x[SP] as int;
    let s1 = csrw(csrw(s, SSTATUS, sstatus_wr(s.csr[SSTATUS], rd64(s.mem, f + 256))), SEPC, rd64(s.mem, f + 264) & !1);  // only writable bits; sepc[0] is always 0
    let x = s1.x.insert(T0, rd64(s.mem, f + 256)).insert(T1, rd64(s.mem, f + 264));
    let x = load_regs(x, s.mem, f, frame_slots());  // LOAD_SP x1, x3 ... x31
    Hart { x: x.insert(SP, rd64(s.mem, f + 16)), ..s1 }  // LOAD_SP x2, 2; sret follows
}

/// run_user up to and excluding the sret.
pub open spec fn run_user_asm(s: Hart, s2: Hart) -> bool {
    let sp = s.x[SP] - KSAVE;  // addi sp, sp, -14*XLENB
    let m = save_regs(s.mem, sp, s.x, kstack_slots());
    let ctx = s.x[A0];
    let m = wr64(m, ctx as int, sp as u64);  // mv t0, sp; mv sp, a0; STORE_SP t0, 0
    let s1 = Hart { mem: m, x: s.x.insert(T0, sp as u64).insert(SP, ctx), ..s };
    settled(s, trap_return(csrw(s1, SSCRATCH, ctx)), s2)  // csrw sscratch, sp
}

pub open spec fn user_ctx_ok(m: Mem, ctx: int) -> bool {
    &&& rd64(m, ctx + 256) & SPP == 0
    &&& rd64(m, ctx + 256) & SIE == 0
}

pub open spec fn run_user_req(s: Hart, ctx: u64) -> bool {
    let sp = s.x[SP];
    &&& legal(s, SSTATUS) && legal(s, SEPC) && legal(s, SSCRATCH)
    &&& traps_ready(s)
    &&& irq_off(s)  // an interrupt after `csrw sscratch` would be taken for a user trap
    &&& spv_off(s)
    &&& sp % 8 == 0 && ctx % 8 == 0
    &&& s.csr[SATP] >> 60 != 0  // paging on; in Bare mode user code reaches all of memory
    &&& ctx != 0  // else trap_entry would take the user trap for a kernel one
    &&& sp >= KSAVE
    &&& owns(s.mem, sp - KSAVE, KSAVE)
    &&& owns(s.mem, ctx as int, FRAME_SIZE)
    &&& ctx + FRAME_SIZE <= sp - KSAVE || sp <= ctx
    &&& user_ctx_ok(s.mem, ctx as int)
}

/// CSRs that neither user code nor the trap hardware changes.
pub open spec fn kept_csr(c: int) -> bool {
    c == SSCRATCH || c == STVEC || c == SATP
}

/// FP state as hardware can hold it.
pub open spec fn fpu_wf(s: Hart) -> bool {
    &&& s.f.dom() == IMap::<int, nat>::new(|i: int| 0 <= i < 32, |i: int| 0).dom()
    &&& cells_fit(s.k.flen, s.f, 32)
    &&& s.fcsr <= 0xff
}

/// What user mode may do before it traps: its registers, FP state and most
/// CSRs (sepc, scause, stval, sip, ...) are arbitrary afterwards, but kernel
/// memory and `kept_csr` are untouched. On the trap the hardware clears SPP
/// (it came from U), SIE and hstatus.SPV (it did not come from a guest, see
/// `spv_off`). An axiom about the ISA and the page tables.
pub open spec fn user_ran(s: Hart, t: Hart) -> bool {
    &&& t.mem == s.mem
    &&& t.k == s.k
    &&& cache_wf(s) ==> cache_wf(t)
    &&& spv_off(s) ==> spv_off(t)
    &&& t.csr.dom() == s.csr.dom()
    &&& t.csr[SSTATUS] & SPP == 0
    &&& t.csr[SSTATUS] & SIE == 0
    &&& forall|c: int| kept_csr(c) ==> #[trigger] t.csr[c] == s.csr[c]
    &&& fpu_wf(t)
}

/// sstatus.SD, which hardware recomputes when FS is cleared, is not modelled here.
/// `_trap_from_user` up to `csrr t2, sepc` and the three stores, with sp = f.
pub open spec fn trap_save(s: Hart, f: int, old_sp: u64) -> Hart {
    let m = save_regs(s.mem, f, s.x, frame_slots());  // STORE_SP x1, x3 ... x31
    let s1 = csrw(s, SSCRATCH, 0);  // csrrw t0, sscratch, x0
    let st = s.csr[SSTATUS];
    let mask = FS | SUM;  // li t3, FS | SUM
    let s1 = csrc(s1, SSTATUS, mask);  // csrrc t1, sstatus, t3
    let ep = s.csr[SEPC];  // csrr t2, sepc
    let m = wr64(wr64(wr64(m, f + 16, old_sp), f + 256, st), f + 264, ep);
    Hart {
        mem: m,
        x: s.x.insert(SP, f as u64).insert(T0, old_sp).insert(28, mask).insert(T2, ep).insert(
            T1,
            st & SPP,
        ),  // andi t1, t1, 1 << 8
        ..s1
    }
}

/// trap_entry when sscratch != 0 and SPP == 0, up to the `ret` to run_user's caller.
pub open spec fn trap_from_user_asm(t: Hart, s2: Hart) -> bool {
    let f = t.csr[SSCRATCH];  // csrrw sp, sscratch, sp; bnez sp
    let s1 = trap_save(t, f as int, t.x[SP]);
    &&& f != 0
    &&& t.csr[SSTATUS] & SPP == 0  // beqz t1, _end_trap_from_user
    &&& {
        let sp = rd64(s1.mem, f as int);  // LOAD_SP sp, 0
        let x = load_regs(s1.x.insert(SP, sp), s1.mem, sp as int, kstack_slots());
        settled(t, Hart { x: x.insert(SP, (sp + KSAVE) as u64), ..s1 }, s2)  // addi sp, sp, 14*XLENB; ret
    }
}

pub proof fn frame_slots_ok()
    ensures
        slots_ok(frame_slots(), FRAME_SIZE),
        forall|r: int| 1 <= r < 32 && r != 2 ==> #[trigger] in_slots(frame_slots(), r),
        !in_slots(frame_slots(), SP),
{
    let l = frame_slots();
    assert forall|r: int| 1 <= r < 32 && r != 2 implies #[trigger] in_slots(l, r) by {
        if r == 1 {
            assert(l[0].0 == 1);
        } else {
            assert(l[r - 2].0 == r);
        }
    }
}

pub proof fn kstack_slots_ok()
    ensures
        slots_ok(kstack_slots(), KSAVE),
        !in_slots(kstack_slots(), SP),
{
}

pub proof fn run_user_ok(s: Hart, s2: Hart)
    requires
        run_user_req(s, s.x[A0]),
        run_user_asm(s, s2),
    ensures
        ({
            let (ctx, sp) = (s.x[A0] as int, s.x[SP] - KSAVE);
            // sret will enter U mode at the saved sepc with interrupts still off until then
            &&& s2.csr[SSTATUS] & SPP == 0 && s2.csr[SSTATUS] & SIE == 0
            &&& s2.csr[SEPC] == rd64(s.mem, ctx + 264) & !1
            &&& s2.csr[SSCRATCH] == ctx
            &&& s2.csr[STVEC] == s.csr[STVEC] && s2.csr[SATP] == s.csr[SATP]
            &&& s2.csr.dom() == s.csr.dom()
            &&& spv_off(s2) && s2.k == s.k
            &&& cache_wf(s) ==> cache_wf(s2)
            &&& forall|r: int| 1 <= r < 32 ==> #[trigger] s2.x[r] == rd64(s.mem, ctx + r * 8)
            &&& holds_regs(s2.mem, sp, s.x, kstack_slots())
            &&& rd64(s2.mem, ctx) == sp
            &&& s2.mem.dom() == s.mem.dom()
            &&& forall|i: int|
                !(sp <= i < sp + KSAVE) && !(ctx <= i < ctx + 8) ==> #[trigger] s2.mem[i] == s.mem[i]
        }),
{
    let (ctx, sp) = (s.x[A0] as int, s.x[SP] - KSAVE);
    sstatus_wr_ok(s.csr[SSTATUS], rd64(s.mem, ctx + 256));
    let l = kstack_slots();
    let m1 = save_regs(s.mem, sp, s.x, l);
    let m = wr64(m1, ctx, sp as u64);
    kstack_slots_ok();
    frame_slots_ok();
    save_ok(s.mem, sp, s.x, l, KSAVE);
    assert(owns(m1, ctx, 8)) by {
        assert forall|i: int| ctx <= i < ctx + 8 implies #[trigger] m1.dom().contains(i) by {
            assert(s.mem.dom().contains(i));
        }
    }
    wr_at(m1, ctx, 8, sp as nat);
    rd64_wr64(m1, ctx, sp as u64, ctx);
    assert forall|i: int| 0 <= i < l.len() implies rd64(m, sp + (#[trigger] l[i]).1)
        == s.x[l[i].0] by {
        rd64_wr64(m1, ctx, sp as u64, sp + l[i].1);
    }
    assert forall|w: int| 1 <= w < 34 implies #[trigger] rd64(m, ctx + w * 8) == rd64(
        s.mem,
        ctx + w * 8,
    ) by {
        rd_eq(s.mem, m, ctx + w * 8, 8);
    }
    assert(rd64(m, ctx + 32 * 8) == rd64(s.mem, ctx + 32 * 8));
    assert(rd64(m, ctx + 33 * 8) == rd64(s.mem, ctx + 33 * 8));
    assert(rd64(m, ctx + 2 * 8) == rd64(s.mem, ctx + 2 * 8));
    let x = s.x.insert(T0, sp as u64).insert(SP, ctx as u64).insert(T0, rd64(m, ctx + 256)).insert(
        T1,
        rd64(m, ctx + 264),
    );
    load_ok(x, m, ctx, frame_slots(), FRAME_SIZE);
    assert forall|r: int| 1 <= r < 32 implies #[trigger] s2.x[r] == rd64(s.mem, ctx + r * 8) by {
        if r != 2 {
            assert(in_slots(frame_slots(), r));
            let i = choose|i: int|
                0 <= i < frame_slots().len() && (#[trigger] frame_slots()[i]).0 == r;
            assert(rd64(m, ctx + r * 8) == rd64(s.mem, ctx + r * 8));
        }
    }
    let v = rd64(s.mem, ctx + 256);
    let w = sstatus_wr(s.csr[SSTATUS], v);
    assert(rd64(m, ctx + 256) == v);
    assert(s2.csr[SSTATUS] == w);
    assert(w & 0xc6122u64 == v & 0xc6122u64 && v & 0x100 == 0 && v & 0x2 == 0 ==> w & 0x100 == 0 && w & 0x2 == 0)
        by (bit_vector);
}

/// The frame holds the interrupted registers, sstatus and sepc.
pub open spec fn holds_frame(m: Mem, f: int, x: IMap<int, u64>, sstatus: u64, sepc: u64) -> bool {
    &&& forall|r: int| 1 <= r < 32 ==> rd64(m, f + r * 8) == #[trigger] x[r]
    &&& rd64(m, f + 256) == sstatus
    &&& rd64(m, f + 264) == sepc
}

pub proof fn trap_save_ok(s: Hart, f: int, old_sp: u64)
    requires
        0 <= f <= u64::MAX,
        owns(s.mem, f, FRAME_SIZE),
    ensures
        ({
            let t = trap_save(s, f, old_sp);
            &&& holds_frame(t.mem, f, s.x.insert(SP, old_sp), s.csr[SSTATUS], s.csr[SEPC])
            &&& mem_frame(s.mem, t.mem, f, FRAME_SIZE)
            &&& rd64(t.mem, f) == rd64(s.mem, f)  // word 0 is not written
        }),
{
    let l = frame_slots();
    frame_slots_ok();
    let (st, ep) = (s.csr[SSTATUS], s.csr[SEPC]);
    let m0 = save_regs(s.mem, f, s.x, l);
    let m1 = wr64(m0, f + 16, old_sp);
    let m2 = wr64(m1, f + 256, st);
    let m3 = wr64(m2, f + 264, ep);
    save_ok(s.mem, f, s.x, l, FRAME_SIZE);
    assert(owns(m0, f, FRAME_SIZE)) by {
        assert forall|i: int| f <= i < f + FRAME_SIZE implies #[trigger] m0.dom().contains(i) by {
            assert(s.mem.dom().contains(i));
        }
    }
    wr_at(m0, f + 16, 8, old_sp as nat);
    wr_at(m1, f + 256, 8, st as nat);
    wr_at(m2, f + 264, 8, ep as nat);
    assert forall|r: int| 1 <= r < 32 implies rd64(m3, f + r * 8) == #[trigger] s.x.insert(
        SP,
        old_sp,
    )[r] by {
        rd64_wr64(m0, f + 16, old_sp, f + r * 8);
        rd64_wr64(m1, f + 256, st, f + r * 8);
        rd64_wr64(m2, f + 264, ep, f + r * 8);
        if r != 2 {
            assert(in_slots(l, r));
            let i = choose|i: int| 0 <= i < l.len() && (#[trigger] l[i]).0 == r;
            assert(rd64(m0, f + l[i].1) == s.x[l[i].0]);
        }
    }
    rd64_wr64(m1, f + 256, st, f);
    rd64_wr64(m2, f + 264, ep, f + 256);
    rd64_wr64(m2, f + 264, ep, f);
    // word 0: no slot covers it
    assert forall|i: int| 0 <= i < l.len() implies (#[trigger] l[i]).1 >= 8 by {}
    save_low(s.mem, f, s.x, l, 8);
    rd_eq(s.mem, m3, f, 8);
}

/// Saves at offsets >= `lo` leave the bytes below `base + lo` alone.
pub proof fn save_low(m: Mem, base: int, x: IMap<int, u64>, l: Slots, lo: int)
    requires
        forall|i: int| 0 <= i < l.len() ==> (#[trigger] l[i]).1 >= lo,
    ensures
        forall|i: int| i < base + lo ==> #[trigger] save_regs(m, base, x, l)[i] == m[i],
    decreases l.len(),
{
    if l.len() > 0 {
        let p = l.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies (#[trigger] p[i]).1 >= lo by {
            assert(p[i] == l[i]);
        }
        save_low(m, base, x, p, lo);
        let last = l[l.len() - 1];
        wr_at(save_regs(m, base, x, p), base + last.1, 8, x[last.0] as nat);
    }
}

/// run_user as its Rust caller sees it: enter user mode, run anything there,
/// trap back.
pub open spec fn run_user_ens(s: Hart, ctx: u64, t: Hart, s2: Hart) -> bool {
    &&& s2.csr.dom() == s.csr.dom()
    &&& s2.k == s.k
    &&& s2.csr[STVEC] == s.csr[STVEC] && s2.csr[SATP] == s.csr[SATP]
    &&& irq_off(s2) && spv_off(s2)
    // scause, stval, sepc are those of the trap
    &&& forall|c: int| c != SSTATUS && c != SSCRATCH ==> #[trigger] s2.csr[c] == t.csr[c]
    &&& fpu_wf(s2) && s2.f == t.f && s2.fcsr == t.fcsr  // still the user's, for FpuContext::save
    &&& cache_wf(s) ==> cache_wf(s2)
    &&& s2.csr[SSCRATCH] == 0
    &&& s2.csr[SSTATUS] & (FS | SUM) == 0
    &&& s2.x[SP] == s.x[SP]
    &&& forall|i: int|
        0 <= i < 14 ==> s2.x[(#[trigger] kstack_slots()[i]).0] == s.x[kstack_slots()[i].0]
    &&& holds_frame(s2.mem, ctx as int, t.x, t.csr[SSTATUS], t.csr[SEPC])
    &&& user_ctx_ok(s2.mem, ctx as int)
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|i: int|
        !(s.x[SP] - KSAVE <= i < s.x[SP]) && !(ctx <= i < ctx + FRAME_SIZE)
            ==> #[trigger] s2.mem[i] == s.mem[i]
}

pub proof fn trap_ok(s: Hart, u: Hart, t: Hart, s2: Hart)
    requires
        run_user_req(s, s.x[A0]),
        run_user_asm(s, u),
        user_ran(u, t),
        trap_from_user_asm(t, s2),
    ensures
        run_user_ens(s, s.x[A0], t, s2),
{
    let (ctx, sp) = (s.x[A0], s.x[SP] - KSAVE);
    let l = kstack_slots();
    run_user_ok(s, u);
    kstack_slots_ok();
    assert(owns(t.mem, ctx as int, FRAME_SIZE)) by {
        assert forall|i: int| ctx <= i < ctx + FRAME_SIZE implies #[trigger] t.mem.dom().contains(
            i,
        ) by {
            assert(s.mem.dom().contains(i));
        }
    }
    trap_save_ok(t, ctx as int, t.x[SP]);
    let s1 = trap_save(t, ctx as int, t.x[SP]);
    assert(rd64(s1.mem, ctx as int) == sp);
    load_ok(s1.x.insert(SP, sp as u64), s1.mem, sp, l, KSAVE);
    assert forall|i: int| 0 <= i < 14 implies s2.x[(#[trigger] l[i]).0] == s.x[l[i].0] by {
        rd_eq(u.mem, s1.mem, sp + l[i].1, 8);
        assert(in_slots(l, l[i].0));
    }
    assert forall|r: int| 1 <= r < 32 implies rd64(s2.mem, ctx + r * 8) == #[trigger] t.x[r] by {
        assert(t.x.insert(SP, t.x[SP])[r] == t.x[r]);
    }
    let v = t.csr[SSTATUS];
    assert(u.csr.dom() =~= s.csr.dom());
    assert(s2.csr.dom() =~= t.csr.dom());
    assert((v & !(0x6000u64 | 0x4_0000)) & (0x6000u64 | 0x4_0000) == 0) by (bit_vector);
    assert(v & 0x2 == 0 ==> (v & !(0x6000u64 | 0x4_0000)) & 0x2 == 0) by (bit_vector);
}

/// trap_entry when sscratch == 0, up to the jump to trap_handler. The stack
/// must have room for a frame: `csrr sp, sscratch; addi sp, sp, -34*XLENB`.
/// `back` is the address of `_trap_return`.
pub open spec fn trap_from_kernel_asm(t: Hart, back: u64, h: Hart) -> bool {
    let f = t.x[SP] - FRAME_SIZE;
    // sscratch holds the interrupted sp after the first csrrw; sp was 0
    let s1 = trap_save(t, f, t.x[SP]);
    &&& t.csr[SSCRATCH] == 0
    &&& t.csr[SSTATUS] & SPP != 0
    // mv a0, sp; lla ra, _trap_return; j trap_handler
    &&& settled(t, setx(setx(s1, A0, f as u64), RA, back), h)
}

/// A kernel trap is invisible to the interrupted code if the handler keeps
/// the frame, sp, and the memory below stays private to the handler.
pub proof fn kernel_trap_roundtrip(t: Hart, back: u64, h: Hart, r: Hart)
    requires
        t.x[SP] >= FRAME_SIZE,
        owns(t.mem, t.x[SP] - FRAME_SIZE, FRAME_SIZE),
        t.x[SP] % 8 == 0,
        traps_ready(t),
        irq_off(t),  // the hardware did this on the trap
        t.csr[SEPC] & 1 == 0,  // true of any value read from sepc
        trap_from_kernel_asm(t, back, h),
        r.x[SP] == h.x[SP],
        r.csr[SSTATUS] & SIE == 0,  // else a trap before the sret would overwrite sepc
        forall|i: int| t.x[SP] - FRAME_SIZE <= i < t.x[SP] ==> #[trigger] r.mem[i] == h.mem[i],
    ensures
        h.x[A0] == t.x[SP] - FRAME_SIZE,
        h.x[RA] == back,
        holds_frame(h.mem, h.x[A0] as int, t.x, t.csr[SSTATUS], t.csr[SEPC]),
        forall|i: int| 1 <= i < 32 ==> #[trigger] trap_return(r).x[i] == t.x[i],
        // csrw sstatus writes only the writable bits; the rest come back only if the
        // handler left them as they were and SD in the saved value was consistent
        trap_return(r).csr[SSTATUS] & SSTATUS_W == t.csr[SSTATUS] & SSTATUS_W,
        r.csr[SSTATUS] & !SSTATUS_W & !SD == t.csr[SSTATUS] & !SSTATUS_W & !SD && with_sd(t.csr[SSTATUS])
            == t.csr[SSTATUS] ==> trap_return(r).csr[SSTATUS] == t.csr[SSTATUS],
        trap_return(r).csr[SEPC] == t.csr[SEPC],
{
    sstatus_wr_ok(r.csr[SSTATUS], t.csr[SSTATUS]);
    let ep = t.csr[SEPC];
    assert(ep & 1 == 0 ==> ep & !1u64 == ep) by (bit_vector);
    let f = t.x[SP] - FRAME_SIZE;
    trap_save_ok(t, f, t.x[SP]);
    frame_slots_ok();
    assert forall|w: int| 1 <= w < 34 implies #[trigger] rd64(r.mem, f + w * 8) == rd64(
        h.mem,
        f + w * 8,
    ) by {
        rd_eq(h.mem, r.mem, f + w * 8, 8);
    }
    assert(rd64(r.mem, f + 32 * 8) == rd64(h.mem, f + 32 * 8));
    assert(rd64(r.mem, f + 33 * 8) == rd64(h.mem, f + 33 * 8));
    assert forall|i: int| 1 <= i < 32 implies rd64(h.mem, f + i * 8) == #[trigger] t.x[i] by {
        assert(t.x.insert(SP, t.x[SP])[i] == t.x[i]);
    }
    let x = r.x.insert(T0, rd64(r.mem, f + 256)).insert(T1, rd64(r.mem, f + 264));
    load_ok(x, r.mem, f, frame_slots(), FRAME_SIZE);
    assert forall|i: int| 1 <= i < 32 implies #[trigger] trap_return(r).x[i] == t.x[i] by {
        assert(rd64(r.mem, f + i * 8) == rd64(h.mem, f + i * 8));
        if i != 2 {
            assert(in_slots(frame_slots(), i));
            let j = choose|j: int|
                0 <= j < frame_slots().len() && (#[trigger] frame_slots()[j]).0 == i;
            assert(frame_slots()[j].1 == i * 8);
        }
    }
}

/// The known defect with gp. `r` is the hart on which the handler returns; its
/// `k.base` is another one if the task migrated. The gp invariant, which held
/// before the trap, holds after it exactly if the task did not migrate.
pub proof fn gp_after_migration(t: Hart, back: u64, h: Hart, r: Hart)
    requires
        t.x[SP] >= FRAME_SIZE,
        owns(t.mem, t.x[SP] - FRAME_SIZE, FRAME_SIZE),
        t.x[SP] % 8 == 0,
        traps_ready(t),
        irq_off(t),
        t.csr[SEPC] & 1 == 0,
        trap_from_kernel_asm(t, back, h),
        r.x[SP] == h.x[SP],
        irq_off(r),
        forall|i: int| t.x[SP] - FRAME_SIZE <= i < t.x[SP] ==> #[trigger] r.mem[i] == h.mem[i],
        t.x[GP] == t.k.base,
    ensures
        trap_return(r).x[GP] == trap_return(r).k.base <==> r.k.base == t.k.base,
{
    kernel_trap_roundtrip(t, back, h, r);
}

/// FpuContext::save may follow run_user.
pub proof fn save_after_user(s: Hart, ctx: u64, t: Hart, s2: Hart, area: u64)
    requires
        run_user_ens(s, ctx, t, s2),
        legal(s, SSTATUS),
        fpu_width(s.k.flen),
        area as int % s.k.flen as int == 0,
        owns(s.mem, area as int, fpu_size(s.k.flen)),
        area + fpu_size(s.k.flen) <= u64::MAX,
    ensures
        fpu_req(s2, area, s.k.flen),
{
    assert forall|i: int| area <= i < area + fpu_size(s.k.flen) implies #[trigger] s2.mem.dom().contains(i) by {
        assert(s.mem.dom().contains(i));
    }
}

pub proof fn trap_sat() -> (s: Hart)
    ensures
        run_user_req(s, 0x1000),
{
    let s = Hart {
        x: hart0().x.insert(SP, 0x9000),
        csr: hart0().csr.insert(SATP, 0x8000_0000_0000_0000),
        ..hart0()
    };
    assert(0x8000_0000_0000_0000u64 >> 60 != 0) by (bit_vector);
    let v = rd64(s.mem, 0x1100int);
    reveal_with_fuel(rd, 9);
    assert(v == 0);
    assert(0u64 & 0x100 == 0 && 0u64 & 0x2 == 0 && 0u64 & 0x80 == 0) by (bit_vector);
    s
}

/// Runs the user task until it traps. The user's behaviour is the ghost `t`.
#[verifier::external_body]
pub unsafe fn run_user(ctx: *mut u8, Tracked(h): Tracked<&mut HartTok>) -> (t: Ghost<Hart>)
    requires
        run_user_req(old(h)@, ctx as usize as u64),
    ensures
        user_ctx_ok(final(h)@.mem, ctx as usize as int),
        run_user_ens(old(h)@, ctx as usize as u64, t@, final(h)@),
{
    unimplemented!()
}

// ============================================================ boot
pub spec const PTE_V: u64 = 0x01;
pub spec const PTE_VRWXAD: u64 = 0xCF;
pub spec const MB2: int = 0x20_0000;
pub spec const KOFF: u64 = 0xffff_ffff_0000_0000;  // KERNEL_VMA_OFFSET

/// Page table entry for physical address `pa` with the given flags.
pub open spec fn pte(pa: u64, flags: u64) -> u64 {
    (pa >> 2) | flags  // srli 12 - 10; ori flags
}

/// The physical address a PTE points to.
pub open spec fn pte_pa(e: u64) -> u64 {
    ((e >> 10) & 0xfff_ffff_ffff) << 12
}

pub open spec fn satp_of(root: u64, mode: u64) -> u64 {
    (root >> 12) | (mode << 60)
}

/// Link-time and load-time addresses used by bsp_boot.S. Physical, except
/// the `_va` ones.
pub ghost struct BspSyms {
    pub start: u64,  // _start as loaded
    pub end: u64,  // __kernel_end - KERNEL_VMA_OFFSET as loaded
    pub start_va: u64,  // _start + KERNEL_VMA_OFFSET
    pub offset_cell: u64,  // __kernel_loaded_offset
    pub l2: u64,
    pub l3_39: u64,
    pub l3_48: u64,
    pub l4_48: u64,
    pub stack_top_va: u64,
    pub bss: u64,
    pub bss_len: nat,
    pub cpu_local_va: u64,
}

/// The linker script keeps the objects bsp_boot.S writes apart.
pub open spec fn bsp_syms_ok(y: BspSyms) -> bool {
    &&& y.start < y.end <= 0x20_0000_0000
    &&& y.start_va >= y.start
    &&& y.l2 % 4096 == 0 && y.l3_39 % 4096 == 0 && y.l3_48 % 4096 == 0 && y.l4_48 % 4096 == 0
    &&& apart(y.l2 as int, 4096, y.l3_39 as int, 4096)
    &&& apart(y.l2 as int, 4096, y.l3_48 as int, 4096)
    &&& apart(y.l2 as int, 4096, y.l4_48 as int, 4096)
    &&& apart(y.l3_39 as int, 4096, y.l3_48 as int, 4096)
    &&& apart(y.l3_39 as int, 4096, y.l4_48 as int, 4096)
    &&& apart(y.l3_48 as int, 4096, y.l4_48 as int, 4096)
    &&& forall|t: u64|
        t == y.l2 || t == y.l3_39 || t == y.l3_48 || t == y.l4_48 ==> t + 4096 <= 0x20_0000_0000
            && apart(#[trigger] id(t) as int, 4096, y.bss as int, y.bss_len as int) && apart(
            id(t) as int,
            4096,
            y.offset_cell as int,
            8,
        )
    &&& apart(y.offset_cell as int, 8, y.bss as int, y.bss_len as int)
}

/// The entries bsp_boot.S has the assembler write: 512 GiB or 1 GiB leaves
/// mapping physical memory at 0 (identity) and at the linear mapping.
pub open spec fn static_ptes(m: Mem, y: BspSyms) -> bool {
    &&& rd64(m, y.l4_48 as int) == PTE_VRWXAD
    &&& rd64(m, y.l4_48 + 256 * 8) == PTE_VRWXAD
    &&& forall|i: int|
        0 <= i < 128 || 256 <= i < 384 ==> #[trigger] rd64(m, y.l3_39 + i * 8) == gib_pte(i)
}

/// Entry `i` of the Sv39 root maps `i % 256` GiB.
pub open spec fn gib_pte(i: int) -> u64 {
    pte(((i % 256) * 0x4000_0000) as u64, PTE_VRWXAD)
}

pub open spec fn id(t: u64) -> u64 {
    t
}

/// Number of 2 MiB pages the mapping loop fills: a do-while over [start, end).
pub open spec fn n_huge(y: BspSyms) -> nat {
    ((y.end - y.start + MB2 - 1) / MB2) as nat
}

/// The value stored for the i-th kernel huge page.
pub open spec fn kernel_ptes(y: BspSyms) -> IMap<int, nat> {
    IMap::total(|i: int| pte((y.start + i * MB2) as u64, PTE_VRWXAD) as nat)
}

// @site src/arch/riscv/boot/mod.rs:21 level=derived name=bsp_boot
// 作用: 启动 CPU 的入口. 检查装载地址, 把虚实地址差写进 __kernel_loaded_offset, 填好 Sv39 和 Sv48 两套启动页表里指向内核的项, 打开分页 (先试 Sv48, 不支持再试 Sv39), 切到高地址的栈, 清零 .bss, 设 gp, 跳到 riscv_boot.
// 前提: SBI 约定: a0 = hartid, a1 = 设备树地址 (s.k.hartid, s.k.dtb), S 模式 (s.k.smode), 中断关, satp = 0, 所以 PC 是物理地址. 镜像, 页表, .bss 都归它独占, 互不重叠; 只有一个 hart 进入, 这由令牌独占这些内存表达. __kernel_loaded_offset 按 8 对齐. 链接给出的 CPU-local 起始地址就是本 hart 的基址 (s.k.base).
// 前提: 静态写入的恒等映射和线性映射的页表项还在 (static_ptes): Sv48 根表的第 0, 256 项, Sv39 根表的第 0..128, 256..384 项. 开分页之后, 跳到高地址之前, 取指靠恒等映射.
// 前提: 镜像占用的 2 MiB 页不超过 511 个, 否则会写出 bsp_boot_l2pt. 汇编不检查这一点, 由链接脚本保证 (riscv64.ld.template 断言 __kernel_end <= 0xffffffffc0000000, 正好是 511 页).
// 保证: 到达 riscv_boot 时 a0, a1 不变; satp 指向硬件接受的那种模式 (s.k.mode) 的根表; 恒等映射和线性映射的页表项不变; 内核第 i 个 2 MiB 页映射到装载地址加 i*2 MiB; .bss 全为 0; sp 是启动栈顶, gp 是启动 CPU 的 CPU-local 基址, 所以 get_base 的前提从这时起成立.
// 保证: 除上面写到的地方外, 内存 (包括静态写好的页表项) 和其他 CSR 都不变.
// 注意: 装载地址没有按 2 MiB 对齐, 结尾超过 128 GiB, 或两种分页模式都不支持时, 代码停在死循环, 不会到达 riscv_boot. 这里的规约只描述到达的情形.
// 注意: static_ptes 说的是内存里的页表项. 硬件按这些页表项翻译地址这一步没有建模.
// 注意: 退回 Sv39 后, Rust 一侧仍按 48 位布局计算地址 (已知缺陷). ra 和 s0 没有设置.
pub open spec fn bsp_tables(m: Mem, y: BspSyms) -> Mem {
    let m = wr64(m, y.offset_cell as int, (y.start_va - y.start) as u64);
    // bsp_map_kernel: entries 1.. of the L2 table
    let m = save_arr(m, y.l2 + 8, 8, kernel_ptes(y), n_huge(y));
    let m = wr64(m, y.l3_39 + 510 * 8, pte(y.l2, PTE_V));
    let m = wr64(m, y.l3_48 + 510 * 8, pte(y.l2, PTE_V));
    wr64(m, y.l4_48 + 511 * 8, pte(y.l3_48, PTE_V))
}

/// `mode` is the paging mode the hart accepted: 9 (Sv48) or 8 (Sv39).
/// `junk` holds the scratch registers, which nobody may rely on.
pub open spec fn bsp_boot_asm(
    s: Hart,
    y: BspSyms,
    mode: u64,
    junk: IMap<int, u64>,
    s2: Hart,
) -> bool {
    let root = if mode == 9 { y.l4_48 } else { y.l3_39 };
    let m = fill(bsp_tables(s.mem, y), y.bss as int, y.bss_len, 0);  // bsp_zero_bss_loop
    &&& y.start % 0x20_0000 == 0  // else bsp_unreachable_pa
    &&& y.end <= 0x20_0000_0000
    &&& mode == s.k.mode  // what `csrr t1, satp; beq t0, t1` finds
    &&& mode == 9 || mode == 8
    &&& only_regs(s.x, junk, iset![5int, 6, 7, 28, 29])  // t0..t4
    &&& settled(
        s,
        Hart {
            mem: m,
            csr: s.csr.insert(SATP, satp_of(root, mode)),
            x: junk.insert(SP, y.stack_top_va).insert(GP, y.cpu_local_va),
            ..s
        },
        s2,
    )
}

pub open spec fn bsp_boot_req(s: Hart, y: BspSyms) -> bool {
    &&& legal(s, SATP) && s.csr[SATP] == 0
    &&& s.k.smode && irq_off(s)
    &&& s.x[A0] == s.k.hartid && s.x[A1] == s.k.dtb
    &&& y.cpu_local_va == s.k.base
    &&& bsp_syms_ok(y)
    &&& y.offset_cell % 8 == 0
    &&& static_ptes(s.mem, y)
    &&& n_huge(y) <= 511  // asserted by the linker script
    &&& owns(s.mem, y.l2 as int, 4096)
    &&& owns(s.mem, y.l3_39 as int, 4096)
    &&& owns(s.mem, y.l3_48 as int, 4096)
    &&& owns(s.mem, y.l4_48 as int, 4096)
    &&& owns(s.mem, y.offset_cell as int, 8)
    &&& owns(s.mem, y.bss as int, y.bss_len as int)
}

pub open spec fn bsp_boot_ens(s: Hart, y: BspSyms, s2: Hart) -> bool {
    let m = s2.mem;
    &&& s2.x[A0] == s.k.hartid && s2.x[A1] == s.k.dtb
    &&& s2.x[SP] == y.stack_top_va && s2.x[GP] == y.cpu_local_va
    &&& s2.k == s.k && get_base_req(s2)
    &&& s.k.mode == 9 && s2.csr[SATP] == satp_of(y.l4_48, 9) || s.k.mode == 8 && s2.csr[SATP]
        == satp_of(y.l3_39, 8)
    &&& static_ptes(m, y)
    &&& rd64(m, y.offset_cell as int) == y.start_va - y.start
    &&& forall|i: int|
        0 <= i < n_huge(y) ==> pte_pa(#[trigger] rd64(m, y.l2 + 8 + i * 8)) == y.start + i * MB2
    &&& pte_pa(rd64(m, y.l3_39 + 510 * 8)) == y.l2
    &&& pte_pa(rd64(m, y.l3_48 + 510 * 8)) == y.l2
    &&& pte_pa(rd64(m, y.l4_48 + 511 * 8)) == y.l3_48
    &&& forall|i: int| y.bss <= i < y.bss + y.bss_len ==> #[trigger] m[i] == 0
    &&& m.dom() == s.mem.dom()
    // everything else, including the static page table entries, is as loaded
    &&& forall|i: int| !bsp_writes(y, i) ==> #[trigger] m[i] == s.mem[i]
    &&& forall|c: int| c != SATP ==> #[trigger] s2.csr[c] == s.csr[c]
    &&& cache_wf(s) ==> cache_wf(s2)
}

/// The bytes bsp_boot.S writes.
pub open spec fn bsp_writes(y: BspSyms, i: int) -> bool {
    ||| y.offset_cell <= i < y.offset_cell + 8
    ||| y.l2 + 8 <= i < y.l2 + 8 + n_huge(y) * 8
    ||| y.l3_39 + 510 * 8 <= i < y.l3_39 + 511 * 8
    ||| y.l3_48 + 510 * 8 <= i < y.l3_48 + 511 * 8
    ||| y.l4_48 + 511 * 8 <= i < y.l4_48 + 512 * 8
    ||| y.bss <= i < y.bss + y.bss_len
}

pub proof fn pte_ok(pa: u64)
    requires
        pa % 4096 == 0,
        pa < 0x100_0000_0000_0000,
    ensures
        pte_pa(pte(pa, PTE_V)) == pa,
        pte_pa(pte(pa, PTE_VRWXAD)) == pa,
{
    assert(pa % 4096 == 0 && pa < 0x100_0000_0000_0000 ==> ((((pa >> 2) | 0x01) >> 10) & 0xfff_ffff_ffff) << 12 == pa) by (bit_vector);
    assert(pa % 4096 == 0 && pa < 0x100_0000_0000_0000 ==> ((((pa >> 2) | 0xCF) >> 10) & 0xfff_ffff_ffff) << 12 == pa) by (bit_vector);
}

/// Nothing bsp_boot.S writes overlaps the static entries.
pub proof fn static_kept(m: Mem, m2: Mem, y: BspSyms)
    requires
        bsp_syms_ok(y),
        n_huge(y) <= 511,
        static_ptes(m, y),
        forall|i: int| !bsp_writes(y, i) ==> #[trigger] m2[i] == m[i],
    ensures
        static_ptes(m2, y),
{
    let (a, b) = (y.l3_39 as int, y.l4_48 as int);
    assert(id(y.l3_39) == y.l3_39 && id(y.l4_48) == y.l4_48);
    assert forall|i: int| a <= i < a + 510 * 8 || b <= i < b + 511 * 8 implies #[trigger] m2[i]
        == m[i] by {
        assert(!bsp_writes(y, i));
    }
    assert forall|i: int| 0 <= i < 128 || 256 <= i < 384 implies #[trigger] rd64(m2, a + i * 8)
        == gib_pte(i) by {
        assert(rd64(m, a + i * 8) == gib_pte(i));
        rd_eq(m, m2, a + i * 8, 8);
    }
    rd_eq(m, m2, b, 8);
    rd_eq(m, m2, b + 256 * 8, 8);
}

pub proof fn bsp_boot_ok(s: Hart, y: BspSyms, mode: u64, junk: IMap<int, u64>, s2: Hart)
    requires
        bsp_boot_req(s, y),
        bsp_boot_asm(s, y, mode, junk, s2),
    ensures
        bsp_boot_ens(s, y, s2),
{
    let n = n_huge(y);
    let f = kernel_ptes(y);
    let l2 = y.l2 as int;
    let (bss, len) = (y.bss as int, y.bss_len as int);
    assert(id(y.l2) == y.l2 && id(y.l3_39) == y.l3_39 && id(y.l3_48) == y.l3_48 && id(y.l4_48)
        == y.l4_48);
    let m0 = s.mem;
    let m1 = wr64(m0, y.offset_cell as int, (y.start_va - y.start) as u64);
    wr64_ok(m0, y.offset_cell as int, (y.start_va - y.start) as u64);
    let m2 = save_arr(m1, l2 + 8, 8, f, n);
    pow256_values();
    assert(cells_fit(8, f, n));
    owns_sub(m0, m1, l2, 4096, l2 + 8, (n * 8) as int);
    save_arr_ok(m1, l2 + 8, 8, f, n);
    let (a3, a4, a5) = (y.l3_39 + 510 * 8, y.l3_48 + 510 * 8, y.l4_48 + 511 * 8);
    let m3 = wr64(m2, a3, pte(y.l2, PTE_V));
    owns_sub(m0, m2, y.l3_39 as int, 4096, a3, 8);
    wr64_ok(m2, a3, pte(y.l2, PTE_V));
    let m4 = wr64(m3, a4, pte(y.l2, PTE_V));
    owns_sub(m0, m3, y.l3_48 as int, 4096, a4, 8);
    wr64_ok(m3, a4, pte(y.l2, PTE_V));
    let m5 = wr64(m4, a5, pte(y.l3_48, PTE_V));
    owns_sub(m0, m4, y.l4_48 as int, 4096, a5, 8);
    wr64_ok(m4, a5, pte(y.l3_48, PTE_V));
    let m6 = fill(m5, bss, y.bss_len, 0);
    owns_sub(m0, m5, bss, len, bss, len);
    fill_ok(m5, bss, y.bss_len, 0);
    assert(s2.mem == m6);
    pte_ok(y.l2);
    pte_ok(y.l3_48);
    assert forall|i: int| !bsp_writes(y, i) implies #[trigger] m6[i] == m0[i] by {
        assert(m6[i] == m5[i] && m5[i] == m4[i] && m4[i] == m3[i] && m3[i] == m2[i] && m2[i]
            == m1[i] && m1[i] == m0[i]);
    }
    static_kept(m0, m6, y);
    // later writes do not disturb earlier ones
    let c = y.offset_cell as int;
    rd64_frame(m1, m2, l2 + 8, (n * 8) as int, c);
    rd64_frame(m2, m3, a3, 8, c);
    rd64_frame(m3, m4, a4, 8, c);
    rd64_frame(m4, m5, a5, 8, c);
    rd64_frame(m5, m6, bss, len, c);
    rd64_frame(m3, m4, a4, 8, a3);
    rd64_frame(m4, m5, a5, 8, a3);
    rd64_frame(m5, m6, bss, len, a3);
    rd64_frame(m4, m5, a5, 8, a4);
    rd64_frame(m5, m6, bss, len, a4);
    rd64_frame(m5, m6, bss, len, a5);
    assert forall|i: int| 0 <= i < n implies pte_pa(#[trigger] rd64(m6, l2 + 8 + i * 8)) == y.start
        + i * MB2 by {
        let e = l2 + 8 + i * 8;
        let pa = y.start + i * MB2;
        assert(f[i] == rd(m2, l2 + 8 + i * 8, 8));
        rd64_frame(m2, m3, a3, 8, e);
        rd64_frame(m3, m4, a4, 8, e);
        rd64_frame(m4, m5, a5, 8, e);
        rd64_frame(m5, m6, bss, len, e);
        assert(pa % 4096 == 0);
        pte_ok(pa as u64);
    }
}

pub proof fn bsp_boot_sat() -> (r: (Hart, BspSyms))
    ensures
        bsp_boot_req(r.0, r.1),
        r.1.start % 0x20_0000 == 0,
{
    let y = BspSyms {
        start: 0x8020_0000,
        end: 0x8100_0000,
        start_va: 0xffff_ffff_8020_0000,
        offset_cell: 0x8060_0000,
        l2: 0x8030_0000,
        l3_39: 0x8030_1000,
        l3_48: 0x8030_2000,
        l4_48: 0x8030_3000,
        stack_top_va: 0xffff_ffff_8040_0000,
        bss: 0x8070_0000,
        bss_len: 0x1000,
        cpu_local_va: 0xffff_ffff_8050_0000,
    };
    assert(0u64 & 0x2 == 0) by (bit_vector);
    let h = hart0();
    let f = IMap::total(|i: int| if 0 <= i < 128 || 256 <= i { gib_pte(i) as nat } else { 0 });
    let (a, b) = (y.l3_39 as int, y.l4_48 as int);
    pow256_values();
    assert(cells_fit(8, f, 384));
    let m1 = save_arr(h.mem, a, 8, f, 384);
    save_arr_ok(h.mem, a, 8, f, 384);
    let m2 = wr64(m1, b, PTE_VRWXAD);
    wr64_ok(m1, b, PTE_VRWXAD);
    let m3 = wr64(m2, b + 2048, PTE_VRWXAD);
    wr64_ok(m2, b + 2048, PTE_VRWXAD);
    rd64_frame(m2, m3, b + 2048, 8, b);
    assert forall|i: int| 0 <= i < 128 || 256 <= i < 384 implies #[trigger] rd64(m3, a + i * 8)
        == gib_pte(i) by {
        assert(f[i] == rd(m1, a + i * 8, 8));
        rd64_frame(m1, m2, b, 8, a + i * 8);
        rd64_frame(m2, m3, b + 2048, 8, a + i * 8);
    }
    (Hart { mem: m3, k: Env { base: y.cpu_local_va, ..h.k }, ..h }, y)
}

/// One `PerApRawInfo`: stack top and CPU-local base.
pub open spec fn ap_slot(m: Mem, arr: int, i: int) -> (u64, u64) {
    (rd64(m, arr + i * 16), rd64(m, arr + i * 16 + 8))
}

pub ghost struct ApSyms {
    pub root_cell: u64,  // __ap_boot_page_table_pointer
    pub arr_cell: u64,  // __ap_boot_info_array_pointer
    pub tail_cell: u64,  // __ap_boot_cpu_id_tail
}

// @site src/arch/riscv/boot/smp.rs:16 level=derived name=ap_boot
// 作用: 其他 CPU 的入口. 读启动 CPU 留下的页表根并打开分页, 用 lr.d/sc.d 原子地领取一个 CPU 编号, 按编号取自己的栈和 CPU-local 基址, 跳到 riscv_ap_early_entry(编号, hartid).
// 前提: a0 = hartid (s.k.hartid), S 模式, 中断关, satp = 0, 所以 PC 是物理地址. 启动 CPU 已写好页表根, 信息数组的地址和内容, 并且这些写入对本 hart 可见, 也就是本 hart 的 mem 里就是这些值. 计数器按 8 对齐 (lr.d 要求). 领到的编号 id 满足 1 <= id < num_cpus, 数组第 id-1 项的第二个字是本 hart 的 CPU-local 基址.
// 前提: 页表根指向的页表符合本 hart 接受的分页模式的格式, 并且把启动代码同时映射在物理地址和高地址 (s.k.roots).
// 保证: 到达入口时 a0 = id, a1 = hartid; sp 和 gp 来自数组第 id-1 项, gp 是本 hart 的基址; fp = 0; satp 是启动 CPU 的页表根加本 hart 的模式; 计数器加 1, 所以每个 hart 领到的编号都不同.
// 注意: 计数器被多个 hart 同时修改, 这里把 lr.d/sc.d 循环当作一次原子的取值加 1. 编号互不相同由 ap_ids_distinct 说明.
// 注意: 启动 CPU 用普通写入准备这些数据, 之后没有 fence, 可见性依赖 SBI 固件. 本 hart 自己探测分页模式, 若与启动 CPU 的不同, 页表格式就对不上, 前提里 s.k.roots 一条就不成立.
// 注意: 源码的注释说, 到达这里时是 M 模式还是 S 模式取决于 SBI 实现. 按 SBI 的 HSM 扩展是 S 模式, 且 satp = 0, sstatus.SIE = 0. M 模式下 satp 不影响取指, 之后跳到高地址会失败.
/// `id` is the counter value the successful lr.d saw.
pub open spec fn ap_boot_asm(
    s: Hart,
    y: ApSyms,
    id: u64,
    mode: u64,
    junk: IMap<int, u64>,
    s2: Hart,
) -> bool {
    let root = rd64(s.mem, y.root_cell as int);
    let arr = rd64(s.mem, y.arr_cell as int);
    let slot = arr + (id - 1) * 16;  // addi t3, t1, -1; slli t3, t3, 4; add t3, t3, t2
    &&& mode == s.k.mode  // what `csrr t3, satp; beq t3, t1` finds
    &&& mode == 9 || mode == 8  // else ap_unreachable_pa
    &&& id == rd64(s.mem, y.tail_cell as int)
    &&& only_regs(s.x, junk, iset![5int, 6, 7, 28, 29])
    &&& settled(s, Hart {
        mem: wr64(s.mem, y.tail_cell as int, (id + 1) as u64),  // sc.d
        csr: s.csr.insert(SATP, satp_of(root, mode)),
        x: junk.insert(SP, rd64(s.mem, slot)).insert(GP, rd64(s.mem, slot + 8)).insert(
            8,
            0,
        ).insert(A0, id).insert(A1, s.x[A0]),
        ..s
    }, s2)
}

pub open spec fn ap_boot_req(s: Hart, y: ApSyms, num_cpus: u64) -> bool {
    let arr = rd64(s.mem, y.arr_cell as int);
    let tail = y.tail_cell as int;
    let id = rd64(s.mem, tail);
    &&& legal(s, SATP) && s.csr[SATP] == 0
    &&& s.k.smode && irq_off(s)
    &&& s.x[A0] == s.k.hartid
    &&& s.k.roots.contains((rd64(s.mem, y.root_cell as int), s.k.mode))
    &&& y.root_cell % 8 == 0 && y.arr_cell % 8 == 0 && tail % 8 == 0 && arr % 8 == 0
    &&& ap_slot(s.mem, arr as int, id - 1).1 == s.k.base
    &&& owns(s.mem, y.root_cell as int, 8) && owns(s.mem, y.arr_cell as int, 8) && owns(
        s.mem,
        tail,
        8,
    )
    &&& 1 <= id < num_cpus
    &&& owns(s.mem, arr as int, (num_cpus - 1) * 16)
    &&& apart(tail, 8, arr as int, (num_cpus - 1) * 16)
    &&& apart(tail, 8, y.root_cell as int, 8) && apart(tail, 8, y.arr_cell as int, 8)
}

pub open spec fn ap_boot_ens(s: Hart, y: ApSyms, num_cpus: u64, s2: Hart) -> bool {
    let id = s2.x[A0];
    let arr = rd64(s2.mem, y.arr_cell as int);
    &&& 1 <= id < num_cpus
    &&& id == rd64(s.mem, y.tail_cell as int)
    &&& s2.x[A1] == s.k.hartid
    &&& s2.x[8] == 0  // fp: ends the call chain
    &&& s2.k == s.k && get_base_req(s2)
    &&& (s2.x[SP], s2.x[GP]) == ap_slot(s2.mem, arr as int, id - 1)
    &&& s2.csr[SATP] == satp_of(rd64(s.mem, y.root_cell as int), s.k.mode)
    &&& s.k.mode == 8 || s.k.mode == 9
    &&& rd64(s2.mem, y.tail_cell as int) == id + 1
    &&& mem_frame(s.mem, s2.mem, y.tail_cell as int, 8)
    &&& forall|c: int| c != SATP ==> #[trigger] s2.csr[c] == s.csr[c]
    &&& cache_wf(s) ==> cache_wf(s2)
}

pub proof fn ap_boot_ok(
    s: Hart,
    y: ApSyms,
    num_cpus: u64,
    id: u64,
    mode: u64,
    junk: IMap<int, u64>,
    s2: Hart,
)
    requires
        ap_boot_req(s, y, num_cpus),
        ap_boot_asm(s, y, id, mode, junk, s2),
    ensures
        ap_boot_ens(s, y, num_cpus, s2),
{
    let tail = y.tail_cell as int;
    let arr = rd64(s.mem, y.arr_cell as int) as int;
    wr64_ok(s.mem, tail, (id + 1) as u64);
    rd64_frame(s.mem, s2.mem, tail, 8, y.arr_cell as int);
    rd64_frame(s.mem, s2.mem, tail, 8, arr + (id - 1) * 16);
    rd64_frame(s.mem, s2.mem, tail, 8, arr + (id - 1) * 16 + 8);
}

/// Two harts that boot one after the other get different ids.
pub proof fn ap_ids_distinct(
    a: Hart,
    a2: Hart,
    b: Hart,
    b2: Hart,
    y: ApSyms,
    n: u64,
)
    requires
        ap_boot_ens(a, y, n, a2),
        ap_boot_ens(b, y, n, b2),
        rd64(b.mem, y.tail_cell as int) >= rd64(a2.mem, y.tail_cell as int),
    ensures
        a2.x[A0] != b2.x[A0],
{
}

pub proof fn ap_boot_sat() -> (r: (Hart, ApSyms))
    ensures
        ap_boot_req(r.0, r.1, 4),
{
    let h = hart0();
    assert(0u64 & 0x2 == 0) by (bit_vector);
    let y = ApSyms { root_cell: 0x1000, arr_cell: 0x1008, tail_cell: 0x1010 };
    let (root, arr, base) = (0x8031_0000u64, 0xffff_ffc0_8100_0000u64, 0xffff_ffc0_8101_0000u64);
    let m1 = wr64(h.mem, 0x1000, root);
    let m2 = wr64(m1, 0x1008, arr);
    let m3 = wr64(m2, 0x1010, 1);
    let m = wr64(m3, arr + 8, base);
    wr64_ok(h.mem, 0x1000, root);
    wr64_ok(m1, 0x1008, arr);
    wr64_ok(m2, 0x1010, 1);
    wr64_ok(m3, arr + 8, base);
    rd64_frame(m1, m2, 0x1008, 8, 0x1000);
    rd64_frame(m2, m3, 0x1010, 8, 0x1000);
    rd64_frame(m2, m3, 0x1010, 8, 0x1008);
    rd64_frame(m3, m, arr + 8, 8, 0x1000);
    rd64_frame(m3, m, arr + 8, 8, 0x1008);
    rd64_frame(m3, m, arr + 8, 8, 0x1010);
    (Hart { mem: m, dram: m, k: Env { base, roots: iset![(root, 9u64)], ..h.k }, ..h }, y)
}

} // verus!
