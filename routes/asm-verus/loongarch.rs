// SPDX-License-Identifier: MPL-2.0
//! LoongArch64 (LA64, PLV0): 10 sites.
use vstd::prelude::*;

use crate::common::*;

verus! {

/// One cached 4 KiB translation. The hardware caches an even and an odd page
/// together; here they are two entries.
pub ghost struct TlbEnt {
    pub g: bool,
    pub asid: u64,
    /// VA[47:12].
    pub vpn: int,
    /// The TLBELO layout; bit 0 is V. An entry with V = 0 is still cached.
    pub elo: u64,
}

/// One CPU as the kernel's assembly sees it.
///
/// `csr` holds only the CSRs that are legal to access here: an instruction
/// naming a CSR outside the domain would trap or do something unknown. CSRs
/// that change by themselves (`volatile_csr`) are never in it, so "unchanged"
/// says nothing about them. `mem` holds what can be accessed without a fault,
/// which rests on the DMW windows and page tables being set up (`windows_ok`).
/// With interrupts on, a handler may run between any two instructions and
/// overwrite ERA, PRMD, BADV, BADI and `ecode`; if it switches tasks, also
/// `k.resumable`. "Unchanged" says what the asm itself does, so rely on
/// those only while interrupts are off.
pub ghost struct Cpu {
    /// r1..r31. r0 is hard-wired to zero, see `gx`.
    pub x: IMap<int, u64>,
    /// xr0..xr31 as raw bits. fN and vrN are the low 64 and 128 bits of xrN.
    pub f: IMap<int, nat>,
    /// fcc0..fcc7, one bit each.
    pub fcc: IMap<int, nat>,
    pub fcsr: u64,
    pub csr: IMap<int, u64>,
    pub mem: Mem,
    pub tlb: ISet<TlbEnt>,
    /// EUEN bits of the floating-point and vector units this CPU has. Constant.
    pub units: u64,
    /// ESTAT.Ecode and EsubCode, the cause of the last trap. A TLB refill keeps
    /// them. The interrupt bits of ESTAT change by themselves and are left out.
    pub ecode: u64,
    /// Facts from outside the asm, see `Env`.
    pub k: Env,
}

/// What the asm takes for granted about this CPU and the rest of the kernel.
/// Only a task switch changes it, and only `resumable`, see `switched`. Whoever
/// owns the token has to justify the initial value.
pub ghost struct Env {
    /// Base address of this CPU's CPU-local area.
    pub base: u64,
    /// Physical address of _handle_tlb_refill. Its contract is `bsp_boot_refill_ens`.
    pub refill: u64,
    /// Saved contexts, the registers in the order of `ctx_slots`: loading them
    /// and jumping to ra is safe, now and here.
    pub resumable: ISet<Seq<u64>>,
}

pub type CpuTok = Token<Cpu>;

pub spec const RA: int = 1;
pub spec const TP: int = 2;
pub spec const SP: int = 3;
pub spec const A0: int = 4;
pub spec const A1: int = 5;
pub spec const A2: int = 6;
pub spec const T0: int = 12;
pub spec const T1: int = 13;
pub spec const T2: int = 14;
pub spec const T3: int = 15;
pub spec const R21: int = 21;  // CPU-local base in the kernel
pub spec const FP: int = 22;  // s0..s8 are r23..r31

pub spec const CRMD: int = 0x0;
pub spec const PRMD: int = 0x1;
pub spec const EUEN: int = 0x2;
pub spec const ECFG: int = 0x4;
pub spec const ERA: int = 0x6;
pub spec const EENTRY: int = 0xc;
pub spec const ASID: int = 0x18;
pub spec const PGDL: int = 0x19;
pub spec const PGDH: int = 0x1a;
pub spec const PWCL: int = 0x1c;
pub spec const PWCH: int = 0x1d;
pub spec const STLBPS: int = 0x1e;
pub spec const SAVE0: int = 0x30;  // SAVE_TLBREFILL_T1
pub spec const SAVE7: int = 0x37;  // SAVE_SCRATCH
pub spec const TLBRENTRY: int = 0x88;
pub spec const TLBRBADV: int = 0x89;
pub spec const TLBRERA: int = 0x8a;
pub spec const TLBRSAVE: int = 0x8b;
pub spec const TLBRELO0: int = 0x8c;
pub spec const TLBRELO1: int = 0x8d;
pub spec const TLBREHI: int = 0x8e;
pub spec const DMW0: int = 0x180;
pub spec const DMW1: int = 0x181;
pub spec const DMW2: int = 0x182;
pub spec const DMW3: int = 0x183;

pub spec const FPE: u64 = 1;  // EUEN bits
pub spec const SXE: u64 = 2;
pub spec const ASXE: u64 = 4;

/// Implemented bits of fcsr0: Enables 4:0, RM 9:8, Flags 20:16, Cause 28:24.
pub spec const FCSR_BITS: u64 = 0x1f1f_031f;

/// ESTAT, PGD (computed from BADV), TVAL, LLBCTL and the performance counters.
pub open spec fn volatile_csr(c: int) -> bool {
    c == 0x5 || c == 0x1b || c == 0x42 || c == 0x60 || 0x200 <= c < 0x240
}

/// CSRs a TLB refill overwrites: SAVE0, TLBRBADV, TLBRERA (not IsTLBR, which
/// is 0 again after its ertn), TLBRSAVE, TLBRELO0, TLBRELO1, TLBREHI (only the
/// page number, not PS in bits 5:0) and TLBRPRMD. Nothing else.
pub open spec fn refill_csr(c: int) -> bool {
    c == SAVE0 || 0x89 <= c <= 0x8f
}

// ---- instructions ----

pub open spec fn gx(s: Cpu, r: int) -> u64 {
    if r == 0 { 0 } else { s.x[r] }
}

pub open spec fn setx(s: Cpu, r: int, v: u64) -> Cpu {
    if r == 0 { s } else { Cpu { x: s.x.insert(r, v), ..s } }
}

/// `v` must have only implemented bits; the hardware drops the others.
pub open spec fn csrw(s: Cpu, c: int, v: u64) -> Cpu {
    Cpu { csr: s.csr.insert(c, v), ..s }
}

/// `csrwr rd, c` swaps: the CSR gets rd, and rd gets the old CSR value.
pub open spec fn csrwr(s: Cpu, rd: int, c: int) -> Cpu {
    setx(csrw(s, c, gx(s, rd)), rd, s.csr[c])
}

pub open spec fn csrrd(s: Cpu, rd: int, c: int) -> Cpu {
    setx(s, rd, s.csr[c])
}

/// `ertn` with TLBRERA.IsTLBR = 0 (`not_refill`), apart from the jump to ERA:
/// PLV and IE come back from PRMD. (CRMD.WE, used by watchpoints, is not
/// modelled.)
pub open spec fn ertn(s: Cpu) -> Cpu {
    csrw(s, CRMD, (s.csr[CRMD] & !7u64) | (s.csr[PRMD] & 7))
}

pub proof fn ertn_ok(s: Cpu)
    ensures
        ertn(s).csr[CRMD] & 7 == s.csr[PRMD] & 7,
        ertn(s).csr[CRMD] & !7u64 == s.csr[CRMD] & !7u64,
        crmd_kept(s, ertn(s)),
{
    let (c, p) = (s.csr[CRMD], s.csr[PRMD]);
    assert(((c & !7u64) | (p & 7)) & 7 == p & 7) by (bit_vector);
    assert(((c & !7u64) | (p & 7)) & !7u64 == c & !7u64) by (bit_vector);
    assert(((c & !7u64) | (p & 7)) & 0x1f8 == c & 0x1f8) by (bit_vector);
}

/// What TLB refills during a sequence leave behind. Code that touches paged
/// memory (kernel stacks and heap areas are paged) can be interrupted by
/// refills at any access, even with interrupts off.
pub ghost struct Refills {
    pub tlb: ISet<TlbEnt>,
    pub csr: IMap<int, u64>,
}

pub open spec fn refilled(s: Cpu, n: Refills) -> Cpu {
    Cpu {
        tlb: n.tlb,
        csr: IMap::new(
            |c: int| s.csr.dom().contains(c),
            |c: int|
                if c == TLBREHI {
                    (n.csr[c] & !0x3fu64) | (s.csr[c] & 0x3f)
                } else if c == TLBRERA {
                    (n.csr[c] & !1u64) | (s.csr[c] & 1)
                } else if refill_csr(c) {
                    n.csr[c]
                } else {
                    s.csr[c]
                },
        ),
        ..s
    }
}

/// The parts of the refill CSRs that a refill keeps: the page size tlbfill
/// uses, and IsTLBR.
pub open spec fn refill_kept(s: Cpu, s2: Cpu) -> bool {
    &&& legal(s, TLBREHI) ==> s2.csr[TLBREHI] & 0x3f == s.csr[TLBREHI] & 0x3f
    &&& legal(s, TLBRERA) ==> s2.csr[TLBRERA] & 1 == s.csr[TLBRERA] & 1
}

pub proof fn refilled_ok(s: Cpu, n: Refills)
    ensures
        same_csr(s, refilled(s, n)),
{
    let (a, b) = (n.csr[TLBREHI], s.csr[TLBREHI]);
    assert(((a & !0x3fu64) | (b & 0x3f)) & 0x3f == b & 0x3f) by (bit_vector);
    let (a, b) = (n.csr[TLBRERA], s.csr[TLBRERA]);
    assert(((a & !1u64) | (b & 1)) & 1 == b & 1) by (bit_vector);
    assert(refilled(s, n).csr.dom() =~= s.csr.dom());
}

/// The CSRs are the same, except those a TLB refill overwrites.
pub open spec fn same_csr(s: Cpu, s2: Cpu) -> bool {
    &&& s2.csr.dom() == s.csr.dom()
    &&& forall|c: int| legal(s, c) && !refill_csr(c) ==> #[trigger] s2.csr[c] == s.csr[c]
    &&& refill_kept(s, s2)
}

pub open spec fn legal(s: Cpu, c: int) -> bool {
    s.csr.dom().contains(c)
}

pub open spec fn sext32(v: u32) -> u64 {
    v as i32 as i64 as u64
}

/// Everything but the general registers is unchanged.
pub open spec fn same_but_x(s: Cpu, s2: Cpu) -> bool {
    s2 == (Cpu { x: s2.x, ..s })
}

pub open spec fn is_reg(r: int) -> bool {
    1 <= r < 32
}

pub open spec fn plv0(s: Cpu) -> bool {
    legal(s, CRMD) && s.csr[CRMD] & 3 == 0
}

/// PLV0 with interrupts off.
pub open spec fn plv0_irq_off(s: Cpu) -> bool {
    legal(s, CRMD) && s.csr[CRMD] & 7 == 0
}

/// Address translation goes through the page tables: PG = 1, DA = 0.
pub open spec fn paging_on(s: Cpu) -> bool {
    legal(s, CRMD) && s.csr[CRMD] & 0x18 == 0x10
}

/// CRMD bits 8:3 stay: DA, PG, DATF, DATM.
pub open spec fn crmd_kept(s: Cpu, s2: Cpu) -> bool {
    s2.csr[CRMD] & 0x1f8 == s.csr[CRMD] & 0x1f8
}

/// Not inside a TLB refill: TLBRERA.IsTLBR = 0, so ertn uses ERA and PRMD.
pub open spec fn not_refill(s: Cpu) -> bool {
    legal(s, TLBRERA) && s.csr[TLBRERA] & 1 == 0
}

/// A TLB refill would work: it enters _handle_tlb_refill, and the walk
/// parameters are those bsp_boot sets. Stacks and heap areas are paged, so code
/// that touches them needs this.
pub open spec fn refill_ready(s: Cpu) -> bool {
    &&& legal(s, TLBRENTRY) && legal(s, PWCL) && legal(s, PWCH) && legal(s, TLBREHI)
    &&& s.csr[TLBRENTRY] == s.k.refill
    &&& walk_regs_ok(s)
}

/// Registers the compiler may pick for `out(reg)`: never r0, tp, sp, r21, fp, s8.
pub open spec fn reg_class() -> ISet<int> {
    ISet::new(|r: int| r == 1 || 4 <= r <= 20 || 23 <= r <= 30)
}

pub open spec fn cpu0() -> Cpu {
    Cpu {
        x: IMap::total(|r: int| 0u64),
        f: IMap::new(|i: int| 0 <= i < 32, |i: int| 0nat),
        fcc: IMap::new(|i: int| 0 <= i < 8, |i: int| 0nat),
        fcsr: 0,
        csr: IMap::new(
            |c: int| !volatile_csr(c),
            |c: int|
                if c == PWCL {
                    0x13e4_d52cu64
                } else if c == PWCH {
                    0x267
                } else if c == TLBREHI {
                    12
                } else {
                    0
                },
        ),
        mem: IMap::total(|a: int| 0u8),
        tlb: ISet::empty(),
        units: 7,
        ecode: 0,
        k: Env { base: 0, refill: 0, resumable: iset![] },
    }
}

pub proof fn cpu0_refill()
    ensures
        refill_ready(cpu0()),
{
    assert(12u64 & 0x3f == 12) by (bit_vector);
}

// ============================================================ CPU-local
// @site src/arch/loongarch/cpu/local.rs:9 level=derived name=get_base
// 作用: 把 r21 复制到编译器选的寄存器, 得到本 CPU 的 CPU-local 基址.
// 前提: 输出寄存器不是 r0; r21 不变量成立 (r21 等于当前 CPU 的基址 s.k.base).
// 保证: 返回 r21 的值, 即本 CPU 的基址; 除输出寄存器外什么都不变.
// 注意: 指令本身没有前提. r21 不变量是把结果当作基址用时才需要的, 源码没有写出它. bsp_boot 建立它, run_user 保持它.
// 注意: 输出寄存器的范围 (reg_class) 按我对 Rust 参考手册中 reg 类的理解写, 它不含 r0, tp, sp, r21, fp, s8.
// 注意: r21 在 psABI 中是保留寄存器, 编译器不会使用它, 所以内核能用它放基址. 这一点依赖编译目标, 没有检查.
// 注意: 内核态陷入返回时恢复旧的 r21. 目前 LoongArch 只支持一个 CPU (boot/smp.rs), 不会出错; 支持多核后, 任务在处理程序中迁移就会破坏 r21 不变量.
pub open spec fn get_base_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setx(s, rd, gx(s, R21))  // move rd, $r21
}

pub open spec fn get_base_req(s: Cpu) -> bool {
    s.x[R21] == s.k.base
}

pub open spec fn get_base_ens(s: Cpu, ret: u64, s2: Cpu) -> bool {
    &&& ret == s.x[R21] && ret == s.k.base
    &&& same_but_x(s, s2)
    &&& only_regs(s.x, s2.x, reg_class())
}

pub proof fn get_base_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        get_base_req(s),
        reg_class().contains(rd),
        get_base_asm(s, rd, s2),
    ensures
        get_base_ens(s, s2.x[rd], s2),
        only_regs(s.x, s2.x, iset![rd]),
{
}

pub proof fn get_base_sat() -> (s: Cpu)
    ensures
        get_base_req(s),
{
    cpu0()
}

#[verifier::external_body]
pub fn get_base(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u64)
    requires
        get_base_req(old(h)@),
    ensures
        get_base_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// ============================================================ TLB
/// What `invtlb op, rj, rk` removes. Only the two ops OSTD uses: op 0 removes
/// everything, op 3 every entry with G = 0. Neither looks at the operands.
pub open spec fn invtlb_hit(op: int, asid: u64, va: u64, e: TlbEnt) -> bool {
    if op == 3 { !e.g } else { true }
}

pub open spec fn invtlb(s: Cpu, op: int, asid: u64, va: u64) -> Cpu {
    Cpu {
        tlb: ISet::new(|e: TlbEnt| s.tlb.contains(e) && !invtlb_hit(op, asid, va, e)),
        ..s
    }
}

/// Physical memory as far as `mem` has it, seen through the 0x9000.. window.
pub open spec fn phys(mem: Mem) -> Mem {
    IMap::new(
        |pa: int| 0 <= pa < 0x1_0000_0000_0000 && mem.dom().contains(pa + KOFF),
        |pa: int| mem[pa + KOFF],
    )
}

/// The root table used for `va`: PGDL for the lower half, PGDH for the upper.
pub open spec fn root_of(csr: IMap<int, u64>, va: u64) -> u64 {
    if (va >> 47) & 1 == 0 { csr[PGDL] } else { csr[PGDH] }
}

/// The translations the page tables behind these CSRs give: what
/// _handle_tlb_refill puts into the TLB for some address (`refill_walkable`).
pub open spec fn walkable(csr: IMap<int, u64>, mem: Mem) -> ISet<TlbEnt> {
    ISet::new(
        |e: TlbEnt| exists|va: u64| #[trigger] pt_ent(csr[ASID], phys(mem), root_of(csr, va), va) == e,
    )
}

/// The page tables in use lie in `mem` and are well formed.
pub open spec fn tables_in(csr: IMap<int, u64>, mem: Mem) -> bool {
    forall|va: u64| #[trigger] walk_ok(phys(mem), root_of(csr, va), va)
}

/// Only the two roots, ASID and the tables matter, so what a flush promises
/// still applies after a refill or another flush (`same_csr`).
pub proof fn walk_same(csr: IMap<int, u64>, csr2: IMap<int, u64>, mem: Mem)
    requires
        csr2[PGDL] == csr[PGDL] && csr2[PGDH] == csr[PGDH] && csr2[ASID] == csr[ASID],
    ensures
        walkable(csr2, mem) == walkable(csr, mem),
        tables_in(csr2, mem) == tables_in(csr, mem),
{
    assert forall|va: u64| #[trigger] root_of(csr2, va) == root_of(csr, va) by {}
    assert forall|e: TlbEnt| walkable(csr2, mem).contains(e) == walkable(csr, mem).contains(e) by {
        if walkable(csr2, mem).contains(e) {
            let va = choose|va: u64| #[trigger] pt_ent(csr2[ASID], phys(mem), root_of(csr2, va), va) == e;
            assert(pt_ent(csr[ASID], phys(mem), root_of(csr, va), va) == e);
        }
        if walkable(csr, mem).contains(e) {
            let va = choose|va: u64| #[trigger] pt_ent(csr[ASID], phys(mem), root_of(csr, va), va) == e;
            assert(pt_ent(csr2[ASID], phys(mem), root_of(csr2, va), va) == e);
        }
    }
    assert(walkable(csr2, mem) =~= walkable(csr, mem));
    if tables_in(csr, mem) {
        assert forall|va: u64| #[trigger] walk_ok(phys(mem), root_of(csr2, va), va) by {
            assert(walk_ok(phys(mem), root_of(csr, va), va));
        }
    }
    if tables_in(csr2, mem) {
        assert forall|va: u64| #[trigger] walk_ok(phys(mem), root_of(csr, va), va) by {
            assert(walk_ok(phys(mem), root_of(csr2, va), va));
        }
    }
}

/// What the three TLB flushes need. The instruction needs PLV0 only; the rest
/// is for the refills that may follow it.
pub open spec fn flush_req(s: Cpu) -> bool {
    plv0(s) && refill_ready(s)
}

/// All-zero memory is a valid, empty page table.
pub proof fn cpu0_flush()
    ensures
        flush_req(cpu0()),
        tables_in(cpu0().csr, cpu0().mem),
{
    let s = cpu0();
    let pm = phys(s.mem);
    cpu0_refill();
    assert(0u64 & 3 == 0 && 0u64 & 1 == 0) by (bit_vector);
    assert forall|va: u64| #[trigger] walk_ok(pm, root_of(s.csr, va), va) by {
        let i = pt_idx(va, 39);
        assert((va >> 39) & 0x1ff <= 0x1ff) by (bit_vector);
        assert(0 <= i < 512);
        zero_word(pm, i * 8);
    }
}

/// `s2` is `t` after any number of evictions and refills, which also overwrite
/// the refill CSRs (the code or stack may be paged). A flush can only
/// promise that entries which the page tables no longer give are gone. If the
/// page tables are not in `mem`, nothing is known about what was refilled.
pub open spec fn settled(t: Cpu, s2: Cpu) -> bool {
    &&& s2 == (Cpu { tlb: s2.tlb, csr: s2.csr, ..t })
    &&& same_csr(t, s2)
    &&& tables_in(t.csr, t.mem) ==> forall|e: TlbEnt| #[trigger]
        s2.tlb.contains(e) ==> t.tlb.contains(e) || walkable(t.csr, t.mem).contains(e)
}

pub open spec fn vpn_of(va: u64) -> int {
    ((va >> 12) & 0xf_ffff_ffff) as int
}

// @site src/arch/loongarch/mm/mod.rs:96 level=derived name=tlb_flush_addr
// 作用: 函数名说的是使一个虚拟地址的 TLB 表项失效. 实际执行的是 invtlb 0, 它清空本 CPU 的整个 TLB.
// 前提: 处于 PLV0. 指令之后可能发生 TLB 重填, 所以还要求重填入口和页表遍历参数已设好 (refill_ready).
// 保证: 指令清空本 CPU 的 TLB, 全局表项也被清掉. 调用者的 mem 里有当前页表的各级表, 并且格式正确 (tables_in) 时, 返回时 TLB 里若有表项, 都是之后按当前页表重新填入的, 所以 vaddr 的旧翻译一定不在其中. 寄存器和内存不变, CSR 除 TLB 重填用的几个外不变.
// 注意: 操作码用错了. 按手册, 看地址的是 op 5 和 op 6, op 0 不看操作数. 结果是多刷, 不影响正确性, 只影响性能: tlb_flush_addr_range 刷 N 页会清空 N 次. tlb_flush_addr_overkill 给出了多刷的例子.
// 注意: 手册 4.2.4.7 说 op 不需要地址时 rk 应写 r0, 没有说写别的寄存器会怎样. 这里传了 vaddr. QEMU 忽略它, 转写也按忽略处理.
// 注意: 只作用于本 CPU. 改页表项的写入与 invtlb 之间是否需要 dbar, 没有在手册中核实. 当前页表给出哪些翻译由 walkable 表示, 它按 _handle_tlb_refill 的做法从 mem 里的页表算出 (refill_walkable). mem 里没有的页表它看不到, 所以这一条保证以 tables_in 为条件; 缺页处理程序这样的调用者没有整套页表, 仍可以调用, 但得不到关于重填内容的保证. 页表内存按 0x9000 窗口的地址查找.
pub open spec fn tlb_flush_addr_asm(s: Cpu, rk: int, s2: Cpu) -> bool {
    settled(invtlb(s, 0, gx(s, 0), gx(s, rk)), s2)  // invtlb 0, $zero, rk
}

pub open spec fn tlb_flush_addr_req(s: Cpu) -> bool {
    flush_req(s)
}

pub open spec fn tlb_flush_addr_ens(s: Cpu, va: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { tlb: s2.tlb, csr: s2.csr, ..s })
    &&& same_csr(s, s2)
    &&& tables_in(s.csr, s.mem) ==> forall|e: TlbEnt| #[trigger]
        s2.tlb.contains(e) ==> walkable(s.csr, s.mem).contains(e)  // for `va` and any other page
}

pub proof fn tlb_flush_addr_ok(s: Cpu, rk: int, s2: Cpu)
    requires
        tlb_flush_addr_req(s),
        tlb_flush_addr_asm(s, rk, s2),
    ensures
        invtlb(s, 0, 0, gx(s, rk)).tlb == ISet::<TlbEnt>::empty(),  // the instruction itself
        tlb_flush_addr_ens(s, gx(s, rk), s2),
        only_regs(s.x, s2.x, iset![]),
{
    assert(invtlb(s, 0, 0, gx(s, rk)).tlb =~= ISet::empty());
}

/// What the name promises: entries of other pages stay.
pub open spec fn flushes_only(s: Cpu, va: u64, s2: Cpu) -> bool {
    forall|e: TlbEnt| #[trigger] s.tlb.contains(e) && e.vpn != vpn_of(va) ==> s2.tlb.contains(e)
}

/// Counterexample: a global entry of another page is lost.
pub proof fn tlb_flush_addr_overkill() -> (r: (Cpu, Cpu))
    ensures
        tlb_flush_addr_req(r.0),
        tlb_flush_addr_asm(r.0, A0, r.1),
        !flushes_only(r.0, r.0.x[A0], r.1),
{
    let e = TlbEnt { g: true, asid: 0, vpn: 1000, elo: 1 };
    let s = Cpu { tlb: iset![e], ..cpu0() };
    assert((0u64 >> 12) & 0xf_ffff_ffff == 0) by (bit_vector);
    let s2 = invtlb(s, 0, 0, s.x[A0]);
    assert(s.tlb.contains(e) && !s2.tlb.contains(e));
    cpu0_flush();
    (s, s2)
}

pub proof fn tlb_flush_addr_sat() -> (s: Cpu)
    ensures
        tlb_flush_addr_req(s),
{
    cpu0_flush();
    cpu0()
}

#[verifier::external_body]
pub fn tlb_flush_addr(vaddr: usize, Tracked(h): Tracked<&mut CpuTok>)
    requires
        tlb_flush_addr_req(old(h)@),
    ensures
        tlb_flush_addr_ens(old(h)@, vaddr as u64, final(h)@),
{
    unimplemented!()
}

// @site src/arch/loongarch/mm/mod.rs:111 level=derived name=tlb_flush_nonglobal
// 作用: 清掉本 CPU 的 TLB 中所有非全局表项 (G = 0), 不分 ASID. 切换页表后调用.
// 前提: 处于 PLV0. 指令之后可能发生 TLB 重填, 所以还要求重填入口和页表遍历参数已设好 (refill_ready).
// 保证: 指令恰好留下原来的全局表项. 调用者的 mem 里有当前页表的各级表, 并且格式正确 (tables_in) 时, 返回时 TLB 里的表项要么是原来的全局表项, 要么是之后按当前页表重新填入的; 寄存器和内存不变, CSR 除 TLB 重填用的几个外不变.
// 注意: 只作用于本 CPU. 所有地址空间共用一个 ASID, 所以切换页表时必须调用它. activate_page_table 先写 PGDL, PGDH, 再调用它, 两步之间旧的用户翻译还可能被用到, 这段时间内核不能访问用户地址. 写 CSR 之后不需要屏障 (手册 7.3).
// 注意: 硬件把相邻的偶页和奇页放在一项里, 两页的 G 位都是 1 时这一项才算全局. 只有一页有映射的内核页对也会被清掉, 这只影响性能.
pub open spec fn tlb_flush_nonglobal_asm(s: Cpu, s2: Cpu) -> bool {
    settled(invtlb(s, 3, gx(s, 0), gx(s, 0)), s2)  // invtlb 3, $zero, $zero
}

pub open spec fn tlb_flush_nonglobal_req(s: Cpu) -> bool {
    flush_req(s)
}

pub open spec fn tlb_flush_nonglobal_ens(s: Cpu, s2: Cpu) -> bool {
    &&& s2 == (Cpu { tlb: s2.tlb, csr: s2.csr, ..s })
    &&& same_csr(s, s2)
    &&& tables_in(s.csr, s.mem) ==> forall|e: TlbEnt| #[trigger]
        s2.tlb.contains(e) ==> s.tlb.contains(e) && e.g || walkable(s.csr, s.mem).contains(e)
}

pub proof fn tlb_flush_nonglobal_ok(s: Cpu, s2: Cpu)
    requires
        tlb_flush_nonglobal_req(s),
        tlb_flush_nonglobal_asm(s, s2),
    ensures
        // the instruction itself keeps every global entry
        forall|e: TlbEnt| #[trigger]
            invtlb(s, 3, 0, 0).tlb.contains(e) <==> s.tlb.contains(e) && e.g,
        tlb_flush_nonglobal_ens(s, s2),
        only_regs(s.x, s2.x, iset![]),
{
}

pub proof fn tlb_flush_nonglobal_sat() -> (s: Cpu)
    ensures
        tlb_flush_nonglobal_req(s),
{
    cpu0_flush();
    cpu0()
}

#[verifier::external_body]
pub fn tlb_flush_nonglobal(Tracked(h): Tracked<&mut CpuTok>)
    requires
        tlb_flush_nonglobal_req(old(h)@),
    ensures
        tlb_flush_nonglobal_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// @site src/arch/loongarch/mm/mod.rs:116 level=derived name=tlb_flush_all
// 作用: 清空本 CPU 的整个 TLB, 包括全局表项. 启用内核页表时每个 CPU 调用一次.
// 前提: 处于 PLV0. 指令之后可能发生 TLB 重填, 所以还要求重填入口和页表遍历参数已设好 (refill_ready).
// 保证: 指令清空本 CPU 的 TLB. 调用者的 mem 里有当前页表的各级表, 并且格式正确 (tables_in) 时, 返回时其中的表项都是之后按当前页表重新填入的; 寄存器和内存不变, CSR 除 TLB 重填用的几个外不变.
// 注意: 只作用于本 CPU. 与前后内存访问的顺序没有在手册中核实.
pub open spec fn tlb_flush_all_asm(s: Cpu, s2: Cpu) -> bool {
    settled(invtlb(s, 0, gx(s, 0), gx(s, 0)), s2)  // invtlb 0, $zero, $zero
}

pub open spec fn tlb_flush_all_req(s: Cpu) -> bool {
    flush_req(s)
}

pub open spec fn tlb_flush_all_ens(s: Cpu, s2: Cpu) -> bool {
    &&& s2 == (Cpu { tlb: s2.tlb, csr: s2.csr, ..s })
    &&& same_csr(s, s2)
    &&& tables_in(s.csr, s.mem) ==> forall|e: TlbEnt| #[trigger]
        s2.tlb.contains(e) ==> walkable(s.csr, s.mem).contains(e)
}

pub proof fn tlb_flush_all_ok(s: Cpu, s2: Cpu)
    requires
        tlb_flush_all_req(s),
        tlb_flush_all_asm(s, s2),
    ensures
        invtlb(s, 0, 0, 0).tlb == ISet::<TlbEnt>::empty(),  // the instruction itself
        tlb_flush_all_ens(s, s2),
        only_regs(s.x, s2.x, iset![]),
{
    assert(invtlb(s, 0, 0, 0).tlb =~= ISet::empty());
}

pub proof fn tlb_flush_all_sat() -> (s: Cpu)
    ensures
        tlb_flush_all_req(s),
{
    cpu0_flush();
    cpu0()
}

#[verifier::external_body]
pub fn tlb_flush_all(Tracked(h): Tracked<&mut CpuTok>)
    requires
        tlb_flush_all_req(old(h)@),
    ensures
        tlb_flush_all_ens(old(h)@, final(h)@),
{
    unimplemented!()
}

// ============================================================ FCSR
/// The floating-point unit is on, so the instructions do not trap.
pub open spec fn fp_on(s: Cpu) -> bool {
    legal(s, EUEN) && s.csr[EUEN] & FPE != 0
}

/// No exception is both enabled (bits 4:0) and recorded in Cause (28:24).
pub open spec fn fcsr_quiet(v: u64) -> bool {
    v & ((v & 0x1f) << 24) == 0
}

pub open spec fn fcsr_wf(s: Cpu) -> bool {
    s.fcsr & !FCSR_BITS == 0
}

/// `movgr2fcsr $fcsr0, rj` uses the low 32 bits; reserved bits stay 0.
pub open spec fn set_fcsr(s: Cpu, v: u64) -> Cpu {
    Cpu { fcsr: v & FCSR_BITS, ..s }
}

// @site src/arch/loongarch/cpu/context.rs:244 level=derived name=read_fcsr
// 作用: 用户程序触发浮点异常后, 读出 fcsr0, 以便报告异常原因.
// 前提: 浮点单元已打开 (EUEN.FPE = 1), 否则这条指令本身会触发异常.
// 保证: 返回 fcsr0 的 32 位值; 除输出寄存器外什么都不变.
// 注意: 源码的理由是 "发生了浮点异常, 所以 FPU 是打开的". 这还依赖 trap.S 不清 EUEN: 从用户态回到内核后, EUEN 仍是用户的值 (见 trap 的 run_user_ens). 源码没有把它写成不变量.
// 注意: 读到的是用户的值, 还要求从陷入到这里没有切换任务, 也没有执行别的浮点指令. handle_trap 持有关中断的 guard, 满足前一点; 后一点靠软浮点编译目标.
pub open spec fn read_fcsr_asm(s: Cpu, rd: int, s2: Cpu) -> bool {
    s2 == setx(s, rd, sext32(s.fcsr as u32))  // movfcsr2gr rd, $fcsr0
}

pub open spec fn read_fcsr_req(s: Cpu) -> bool {
    fp_on(s) && fcsr_wf(s)
}

pub open spec fn read_fcsr_ens(s: Cpu, ret: u32, s2: Cpu) -> bool {
    &&& ret as u64 == s.fcsr
    &&& same_but_x(s, s2)
    &&& only_regs(s.x, s2.x, reg_class())
}

pub proof fn read_fcsr_ok(s: Cpu, rd: int, s2: Cpu)
    requires
        read_fcsr_req(s),
        reg_class().contains(rd),
        read_fcsr_asm(s, rd, s2),
    ensures
        read_fcsr_ens(s, s2.x[rd] as u32, s2),
        only_regs(s.x, s2.x, iset![rd]),
{
    let v = s.fcsr;
    assert(v & !0x1f1f_031fu64 == 0 ==> (v as u32 as i32 as i64 as u64) as u32 as u64 == v)
        by (bit_vector);
}

pub proof fn read_fcsr_sat() -> (s: Cpu)
    ensures
        read_fcsr_req(s),
{
    assert(1u64 & 1 != 0 && 0u64 & !0x1f1f_031fu64 == 0) by (bit_vector);
    Cpu { csr: cpu0().csr.insert(EUEN, 1), ..cpu0() }
}

#[verifier::external_body]
pub unsafe fn read_fcsr(Tracked(h): Tracked<&mut CpuTok>) -> (ret: u32)
    requires
        read_fcsr_req(old(h)@),
    ensures
        read_fcsr_ens(old(h)@, ret, final(h)@),
{
    unimplemented!()
}

// @site src/arch/loongarch/cpu/context.rs:254 level=derived name=write_fcsr
// 作用: 把清掉 "已使能的 Cause 位" 之后的值写回 fcsr0, 使同一个浮点异常不留在用户状态里.
// 前提: 浮点单元已打开. 写入的值没有限制.
// 保证: fcsr0 等于写入值的有效位; 其他都不变. 源码先读, 再清位, 再写, 合起来只清掉了已使能的 Cause 位, 舍入模式, 使能位, Flags 都不变 (clear_causes_ok).
// 注意: 即使写入的值里同一个异常的使能位和 Cause 位都是 1, movgr2fcsr 也不触发浮点异常 (手册 3.2.4.5). 所以先清位不是这条指令的安全条件, 只是为了不把已经处理的异常留给用户. 写入的值没有这种组合时, 写完后 fcsr0 也没有.
// 注意: 字段位置 (Enables 4:0, RM 9:8, Flags 20:16, Cause 28:24) 与手册表 6 一致.
pub open spec fn write_fcsr_asm(s: Cpu, rs: int, s2: Cpu) -> bool {
    s2 == set_fcsr(s, gx(s, rs))  // movgr2fcsr $fcsr0, rs
}

pub open spec fn write_fcsr_req(s: Cpu, v: u32) -> bool {
    fp_on(s)
}

pub open spec fn write_fcsr_ens(s: Cpu, v: u32, s2: Cpu) -> bool {
    &&& s2 == (Cpu { fcsr: v as u64 & FCSR_BITS, ..s })
    &&& fcsr_wf(s2)
    &&& fcsr_quiet(v as u64) ==> fcsr_quiet(s2.fcsr)
}

pub proof fn write_fcsr_ok(s: Cpu, rs: int, s2: Cpu)
    requires
        write_fcsr_req(s, gx(s, rs) as u32),  // the upper half of a u32 operand is unspecified
        write_fcsr_asm(s, rs, s2),
    ensures
        write_fcsr_ens(s, gx(s, rs) as u32, s2),
        only_regs(s.x, s2.x, iset![]),
{
    let v = gx(s, rs);
    assert(v & 0x1f1f_031f == (v as u32) as u64 & 0x1f1f_031f) by (bit_vector);
    let w = v as u32 as u64;
    assert((w & 0x1f1f_031f) & !0x1f1f_031fu64 == 0) by (bit_vector);
    assert(w & ((w & 0x1f) << 24) == 0 ==> (w & 0x1f1f_031f) & (((w & 0x1f1f_031f) & 0x1f) << 24)
        == 0) by (bit_vector);
}

/// The value handle_trap writes, given the value it read.
pub open spec fn clear_causes(fcsr: u32) -> u32 {
    fcsr & !((fcsr & 0x1f) << 24)
}

/// Clearing removes exactly the enabled Cause bits.
pub proof fn clear_causes_ok(fcsr: u32)
    ensures
        fcsr_quiet(clear_causes(fcsr) as u64),
        clear_causes(fcsr) & 0x00ff_ffff == fcsr & 0x00ff_ffff,  // Enables, RM, Flags
        clear_causes(fcsr) >> 24 == (fcsr >> 24) & !(fcsr & 0x1f),
{
    let v = fcsr & !((fcsr & 0x1f) << 24);
    assert(v == fcsr & !((fcsr & 0x1f) << 24) ==> (v as u64) & (((v as u64) & 0x1f) << 24) == 0)
        by (bit_vector);
    assert((fcsr & !((fcsr & 0x1f) << 24)) & 0x00ff_ffff == fcsr & 0x00ff_ffff) by (bit_vector);
    assert((fcsr & !((fcsr & 0x1f) << 24)) >> 24 == (fcsr >> 24) & !(fcsr & 0x1f)) by (bit_vector);
}

pub proof fn write_fcsr_sat() -> (s: Cpu)
    ensures
        write_fcsr_req(s, 0x0100_0001),  // even an enabled exception with its Cause bit
{
    assert(1u64 & 1 != 0) by (bit_vector);
    Cpu { csr: cpu0().csr.insert(EUEN, 1), ..cpu0() }
}

#[verifier::external_body]
pub unsafe fn write_fcsr(v: u32, Tracked(h): Tracked<&mut CpuTok>)
    requires
        write_fcsr_req(old(h)@, v),
    ensures
        write_fcsr_ens(old(h)@, v, final(h)@),
{
    unimplemented!()
}

// ============================================================ FPU
/// Bytes saved per register: xvst, vst or fst.d. The widest enabled unit wins.
pub open spec fn fpu_width(units: u64) -> nat {
    if units & ASXE != 0 { 32 } else if units & SXE != 0 { 16 } else { 8 }
}

pub spec const STRIDE: int = 32;
pub spec const FCC_OFFSET: int = 1024;
pub spec const FCSR_OFFSET: int = 1032;
pub spec const FPU_SIZE: int = 1056;  // size_of FpSimdRegisters, with padding

/// Byte `a` belongs to one of the `k` register cells.
pub open spec fn cell_byte(base: int, w: nat, k: nat, a: int) -> bool {
    base <= a < base + k * 32 && (a - base) % 32 < w
}

/// The low `w` bytes of `f[0..k]`, one register every 32 bytes.
pub open spec fn vec_save(m: Mem, base: int, w: nat, f: IMap<int, nat>, k: nat) -> Mem
    decreases k,
{
    if k == 0 {
        m
    } else {
        wr(vec_save(m, base, w, f, (k - 1) as nat), base + (k - 1) * STRIDE, w, f[k - 1] % pow256(w))
    }
}

/// `f[0..32]` after loading `w` bytes each. The bits above are unspecified by
/// the architecture for fld.d and vld; `hi` is whatever they become.
pub open spec fn vec_load_i(f: IMap<int, nat>, m: Mem, base: int, w: nat, hi: IMap<int, nat>) -> IMap<
    int,
    nat,
> {
    IMap::new(
        |i: int| f.dom().contains(i),
        |i: int| rd(m, base + i * STRIDE, w) + pow256(w) * hi[i],
    )
}

// @site src/arch/loongarch/cpu/context.rs:490 level=derived name=fpu
// 作用: save_fpu_context 把浮点或向量寄存器, 8 个条件标志 fcc 和 fcsr0 存进上下文; load_fpu_context 从上下文恢复. 参数 units 是要用的单元 (EUEN 的位): 有 LASX 时每个寄存器存 32 字节, 否则有 LSX 时存 16 字节, 否则存 8 字节, 每个寄存器都占 32 字节的格子.
// 前提: units 含 FPE, 并且只含硬件支持的单元; 上下文 (1056 字节, 地址是 32 的倍数) 归调用者; 中断已关; 这块内存可能经页表映射, 所以还要求 TLB 重填能正确进行 (refill_ready). 进入时 EUEN 可以是任意值.
// 保证: 保存后每格的低 w 字节是对应的寄存器, 后面是 fcc 和 fcsr, 其余字节和浮点状态都不变. 恢复后寄存器的低 w 字节, fcc, fcsr 来自内存, 内存不变. 两者返回时 EUEN 都回到进入时的值, 只改动 t0, t1.
// 保证: units 是硬件支持的全部单元时, 先保存再恢复, 浮点状态与原来完全相同 (fpu_roundtrip). FpuContext 总是这样传参.
// 注意: load 对上下文里的 fcsr 没有要求. rt_sigreturn 把用户栈上的浮点上下文原样读进 FpuContext, 其中的使能位和 Cause 位可以都是 1, 但 movgr2fcsr 本身不触发浮点异常 (手册 3.2.4.5). 没有定义的位由硬件丢掉.
// 注意: load 改动全部浮点寄存器. 硬浮点 ABI 里 f24..f31 由被调用者保存, 所以这个函数只在软浮点目标 (loongarch64-unknown-none-softfloat) 下符合 ABI.
// 注意: 写 EUEN 后紧接着执行浮点指令不需要屏障, CSR 引起的冲突由硬件处理 (手册 7.3).
/// csrrd $t0, EUEN; or $t1, $t0, $a1; csrwr $t1, EUEN
pub open spec fn fpu_on_i(s: Cpu) -> Cpu {
    let t = csrrd(s, T0, EUEN);
    let t = setx(t, T1, t.x[T0] | t.x[A1]);
    csrwr(t, T1, EUEN)
}

pub open spec fn fpu_save_asm(s: Cpu, n: Refills, s2: Cpu) -> bool {
    let base = s.x[A0] as int;
    let t = fpu_on_i(s);
    let w = fpu_width(t.x[A1]);  // andi $t1, $a1, EUEN_ASXE; bnez; andi $t1, $a1, EUEN_SXE; bnez
    let m = vec_save(t.mem, base, w, t.f, 32);  // {xvst,vst,fst.d} i, $a0, i * REGISTER_STRIDE
    let m = save_arr(m, base + FCC_OFFSET, 1, t.fcc, 8);  // movcf2gr $t1, $fcc{i}; st.b $t1, $a0, FCC_OFFSET + i
    let t = setx(t, T1, sext32(t.fcsr as u32));  // movfcsr2gr $t1, $fcsr0
    let m = wr(m, base + FCSR_OFFSET, 4, (t.x[T1] as u32) as nat);  // st.w $t1, $a0, FCSR_OFFSET
    s2 == refilled(csrwr(Cpu { mem: m, ..t }, T0, EUEN), n)  // csrwr $t0, EUEN; ret
}

/// load_fpu_context up to the last csrwr.
pub open spec fn fpu_load_i(s: Cpu, hi: IMap<int, nat>) -> Cpu {
    let base = s.x[A0] as int;
    let t = fpu_on_i(s);
    let w = fpu_width(t.x[A1]);
    let f = vec_load_i(t.f, t.mem, base, w, hi);  // {xvld,vld,fld.d} i, $a0, i * REGISTER_STRIDE
    let c = IMap::new(  // ld.bu $t1, $a0, FCC_OFFSET + i; movgr2cf $fcc{i}, $t1
        |i: int| t.fcc.dom().contains(i),
        |i: int| t.mem[base + FCC_OFFSET + i] as nat % 2,
    );
    let t = setx(t, T1, rd(t.mem, base + FCSR_OFFSET, 4) as u64);  // ld.wu $t1, $a0, FCSR_OFFSET
    let t = set_fcsr(t, t.x[T1]);  // movgr2fcsr $fcsr0, $t1
    Cpu { f: f, fcc: c, ..t }
}

pub open spec fn fpu_load_asm(s: Cpu, hi: IMap<int, nat>, n: Refills, s2: Cpu) -> bool {
    let t = fpu_load_i(s, hi);
    &&& cells_fit(fpu_width(s.units), t.f, 32)  // registers are no wider than the hardware's
    &&& s2 == refilled(csrwr(t, T0, EUEN), n)  // csrwr $t0, EUEN; ret
}

/// The floating-point state has the shape the hardware gives it.
pub open spec fn fpu_wf(s: Cpu) -> bool {
    &&& s.f.dom() == ISet::new(|i: int| 0 <= i < 32)
    &&& s.fcc.dom() == ISet::new(|i: int| 0 <= i < 8)
    &&& cells_fit(fpu_width(s.units), s.f, 32)
    &&& forall|i: int| 0 <= i < 8 ==> #[trigger] s.fcc[i] < 2
    &&& fcsr_wf(s)
}

pub open spec fn fpu_req(s: Cpu, ctx: u64, units: u64) -> bool {
    &&& plv0_irq_off(s)
    &&& refill_ready(s)
    &&& legal(s, EUEN)
    &&& units & FPE != 0
    &&& units & !s.units == 0
    &&& fpu_wf(s)
    &&& ctx % 32 == 0
    &&& owns(s.mem, ctx as int, FPU_SIZE)
    &&& ctx + FPU_SIZE <= u64::MAX
}

/// `ctx` holds the low `w` bytes of each register, fcc and fcsr.
pub open spec fn holds_fpu(m: Mem, ctx: int, w: nat, f: IMap<int, nat>, fcc: IMap<int, nat>, fcsr: u64) -> bool {
    &&& forall|i: int| 0 <= i < 32 ==> rd(m, ctx + i * STRIDE, w) == #[trigger] f[i] % pow256(w)
    &&& forall|i: int| 0 <= i < 8 ==> m[ctx + FCC_OFFSET + i] as nat == #[trigger] fcc[i]
    &&& rd(m, ctx + FCSR_OFFSET, 4) == fcsr as nat
}

pub open spec fn fpu_save_ens(s: Cpu, ctx: u64, units: u64, s2: Cpu) -> bool {
    let w = fpu_width(units);
    &&& s2 == (Cpu { x: s2.x, mem: s2.mem, csr: s2.csr, tlb: s2.tlb, ..s })
    &&& same_csr(s, s2)  // EUEN included
    &&& only_regs(s.x, s2.x, iset![T0, T1])
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|a: int|
        !cell_byte(ctx as int, w, 32, a) && !(ctx + FCC_OFFSET <= a < ctx + FCSR_OFFSET + 4)
            ==> #[trigger] s2.mem[a] == s.mem[a]
    &&& holds_fpu(s2.mem, ctx as int, w, s.f, s.fcc, s.fcsr)
}

pub open spec fn fpu_load_ens(s: Cpu, ctx: u64, units: u64, s2: Cpu) -> bool {
    let w = fpu_width(units);
    &&& s2 == (Cpu { x: s2.x, f: s2.f, fcc: s2.fcc, fcsr: s2.fcsr, csr: s2.csr, tlb: s2.tlb, ..s })
    &&& same_csr(s, s2)
    &&& only_regs(s.x, s2.x, iset![T0, T1])
    &&& fpu_wf(s2)
    &&& forall|i: int|
        0 <= i < 32 ==> #[trigger] s2.f[i] % pow256(w) == rd(s.mem, ctx + i * STRIDE, w)
    &&& forall|i: int|
        0 <= i < 8 ==> #[trigger] s2.fcc[i] == s.mem[ctx + FCC_OFFSET + i] as nat % 2
    &&& s2.fcsr == rd(s.mem, ctx + FCSR_OFFSET, 4) as u64 & FCSR_BITS
}

pub proof fn pow256_pos(n: nat)
    ensures
        pow256(n) > 0,
    decreases n,
{
    if n > 0 {
        pow256_pos((n - 1) as nat);
    }
}

pub proof fn vec_save_ok(m: Mem, base: int, w: nat, f: IMap<int, nat>, k: nat)
    requires
        w <= 32,
    ensures
        forall|i: int|
            0 <= i < k ==> rd(vec_save(m, base, w, f, k), base + i * STRIDE, w) == #[trigger] f[i]
                % pow256(w),
        forall|a: int|
            !cell_byte(base, w, k, a) ==> #[trigger] vec_save(m, base, w, f, k)[a] == m[a],
        owns(m, base, k as int * 32) ==> vec_save(m, base, w, f, k).dom() =~= m.dom(),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        vec_save_ok(m, base, w, f, j);
        let m1 = vec_save(m, base, w, f, j);
        let m2 = vec_save(m, base, w, f, k);
        let a = base + j * STRIDE;
        let v = f[j as int] % pow256(w);
        pow256_pos(w);
        assert(m2 == wr(m1, a, w, v));
        rd_wr_same(m1, a, w, v);
        wr_at(m1, a, w, v);
        assert forall|i: int| 0 <= i < k implies rd(m2, base + i * STRIDE, w) == #[trigger] f[i]
            % pow256(w) by {
            if i < j {
                rd_wr_other(m1, a, w, v, base + i * STRIDE, w);
            }
        }
        assert forall|b: int| !cell_byte(base, w, k, b) implies #[trigger] m2[b] == m[b] by {
            assert(m1[b] == m[b]);
        }
        if owns(m, base, k as int * 32) {
            assert forall|i: int| a <= i < a + w implies #[trigger] m1.dom().contains(i) by {
                assert(m.dom().contains(i));
            }
        }
    }
}

/// The unit is on while it is used, and EUEN is put back afterwards.
pub proof fn fpu_euen_ok(s: Cpu)
    requires
        legal(s, EUEN),
        s.x[A1] & FPE != 0,
    ensures
        ({
            let t = fpu_on_i(s);
            &&& fp_on(t)
            &&& t.csr[EUEN] == s.csr[EUEN] | s.x[A1]
            &&& t.csr.insert(EUEN, t.x[T0]) =~= s.csr
            &&& t == (Cpu { x: t.x, csr: t.csr, ..s })
            &&& only_regs(s.x, t.x, iset![T0, T1])
        }),
{
    let (e, u) = (s.csr[EUEN], s.x[A1]);
    assert(u & 1 != 0 ==> (e | u) & 1 != 0) by (bit_vector);
}

pub proof fn fpu_save_ok(s: Cpu, n: Refills, s2: Cpu)
    requires
        fpu_req(s, s.x[A0], s.x[A1]),
        fpu_save_asm(s, n, s2),
    ensures
        fpu_save_ens(s, s.x[A0], s.x[A1], s2),
{
    let base = s.x[A0] as int;
    let w = fpu_width(s.x[A1]);
    fpu_euen_ok(s);
    let m1 = vec_save(s.mem, base, w, s.f, 32);
    let m2 = save_arr(m1, base + FCC_OFFSET, 1, s.fcc, 8);
    owns_sub(s.mem, s.mem, base, FPU_SIZE, base, 1024);
    vec_save_ok(s.mem, base, w, s.f, 32);
    pow256_values();
    assert(cells_fit(1, s.fcc, 8));
    owns_sub(s.mem, m1, base, FPU_SIZE, base + FCC_OFFSET, 8);
    save_arr_ok(m1, base + FCC_OFFSET, 1, s.fcc, 8);
    let c = s.fcsr;
    assert(c & !0x1f1f_031fu64 == 0 ==> (c as u32 as i32 as i64 as u64) as u32 as u64 == c)
        by (bit_vector);
    let a = base + FCSR_OFFSET;
    owns_sub(s.mem, m2, base, FPU_SIZE, a, 4);
    assert(c & !0x1f1f_031fu64 == 0 ==> c < 0x1_0000_0000) by (bit_vector);
    rd_wr_same(m2, a, 4, c as nat);
    wr_at(m2, a, 4, c as nat);
    assert(s2.mem == wr(m2, a, 4, c as nat));
    assert forall|i: int| 0 <= i < 32 implies rd(s2.mem, base + i * STRIDE, w) == #[trigger] s.f[i]
        % pow256(w) by {
        rd_eq(m1, s2.mem, base + i * STRIDE, w);
    }
    assert forall|i: int| 0 <= i < 8 implies s2.mem[base + FCC_OFFSET + i] as nat
        == #[trigger] s.fcc[i] by {
        assert(rd(m2, base + FCC_OFFSET + i * 1, 1) == s.fcc[i]);
        reveal_with_fuel(rd, 2);
        assert(s2.mem[base + FCC_OFFSET + i] == m2[base + FCC_OFFSET + i]);
    }
    let t = Cpu { mem: s2.mem, ..setx(fpu_on_i(s), T1, sext32(c as u32)) };
    refilled_ok(csrwr(t, T0, EUEN), n);
}

pub proof fn fpu_load_ok(s: Cpu, hi: IMap<int, nat>, n: Refills, s2: Cpu)
    requires
        fpu_req(s, s.x[A0], s.x[A1]),
        fpu_load_asm(s, hi, n, s2),
    ensures
        fpu_load_ens(s, s.x[A0], s.x[A1], s2),
{
    let base = s.x[A0] as int;
    let w = fpu_width(s.x[A1]);
    fpu_euen_ok(s);
    refilled_ok(csrwr(fpu_load_i(s, hi), T0, EUEN), n);
    assert(s2.f.dom() =~= s.f.dom());
    assert(s2.fcc.dom() =~= s.fcc.dom());
    let p = pow256(w);
    assert forall|i: int| 0 <= i < 32 implies #[trigger] s2.f[i] % p == rd(
        s.mem,
        base + i * STRIDE,
        w,
    ) by {
        let r = rd(s.mem, base + i * STRIDE, w);
        assert(s.f.dom().contains(i));
        rd_bound(s.mem, base + i * STRIDE, w);
        let h = hi[i];
        assert(s2.f[i] == r + p * h);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(h as int, r as int, p as int);
        vstd::arithmetic::div_mod::lemma_small_mod(r, p);
    }
    assert forall|i: int| 0 <= i < 8 implies #[trigger] s2.fcc[i] == s.mem[base + FCC_OFFSET + i]
        as nat % 2 by {
        assert(s.fcc.dom().contains(i));
    }
    let v = rd(s.mem, base + FCSR_OFFSET, 4) as u64;
    assert((v & 0x1f1f_031f) & !0x1f1f_031fu64 == 0) by (bit_vector);
}

/// Save on one CPU, restore later from the unchanged context, with every unit
/// the hardware has: nothing is lost. Stated on the contracts, so callers of
/// the stubs can use it.
pub proof fn fpu_roundtrip(a: Cpu, a2: Cpu, b: Cpu, b2: Cpu, ctx: u64)
    requires
        fpu_wf(a),
        fpu_save_ens(a, ctx, a.units, a2),
        fpu_load_ens(b, ctx, b.units, b2),
        b.units == a.units,
        forall|i: int| ctx <= i < ctx + FPU_SIZE ==> #[trigger] b.mem[i] == a2.mem[i],
    ensures
        b2.f == a.f && b2.fcc == a.fcc && b2.fcsr == a.fcsr,
{
    let base = ctx as int;
    let w = fpu_width(a.units);
    assert forall|i: int| a.f.dom().contains(i) implies b2.f[i] == a.f[i] by {
        assert(0 <= i < 32);
        rd_eq(a2.mem, b.mem, base + i * STRIDE, w);
        vstd::arithmetic::div_mod::lemma_small_mod(a.f[i], pow256(w));
        vstd::arithmetic::div_mod::lemma_small_mod(b2.f[i], pow256(w));
    }
    assert(b2.f =~= a.f);
    assert forall|i: int| a.fcc.dom().contains(i) implies b2.fcc[i] == a.fcc[i] by {
        assert(0 <= i < 8);
        assert(b.mem[base + FCC_OFFSET + i] == a2.mem[base + FCC_OFFSET + i]);
    }
    assert(b2.fcc =~= a.fcc);
    rd_eq(a2.mem, b.mem, base + FCSR_OFFSET, 4);
    let c = a.fcsr;
    assert(c & !0x1f1f_031fu64 == 0 ==> c & 0x1f1f_031f == c) by (bit_vector);
}

/// The preconditions can be met, and the load can then run.
pub proof fn fpu_sat() -> (r: (Cpu, IMap<int, nat>, Refills, Cpu))
    ensures
        fpu_req(r.0, 0, 7),
        r.0.x[A1] == 7,
        fpu_load_asm(r.0, r.1, r.2, r.3),
{
    let s = Cpu { x: cpu0().x.insert(A1, 7), ..cpu0() };
    assert(7u64 & 1 != 0 && 7u64 & 4 != 0 && 7u64 & !7u64 == 0 && 0u64 & !0x1f1f_031fu64 == 0
        && 0u64 & 7 == 0) by (bit_vector);
    cpu0_refill();
    pow256_pos(32);
    assert(s.f.dom() =~= ISet::new(|i: int| 0 <= i < 32));
    assert(s.fcc.dom() =~= ISet::new(|i: int| 0 <= i < 8));
    let hi = IMap::total(|i: int| 0nat);
    let n = Refills { tlb: ISet::empty(), csr: s.csr };
    let t = fpu_load_i(s, hi);
    assert forall|i: int| 0 <= i < 32 implies #[trigger] t.f[i] < pow256(32) by {
        assert(s.f.dom().contains(i));
        rd_bound(s.mem, 0 + i * STRIDE, 32);
        assert(pow256(32) * hi[i] == 0) by (nonlinear_arith)
            requires
                hi[i] == 0,
        ;
    }
    (s, hi, n, refilled(csrwr(t, T0, EUEN), n))
}

#[verifier::external_body]
pub unsafe fn fpu_save(ctx: *mut u8, units: usize, Tracked(h): Tracked<&mut CpuTok>)
    requires
        fpu_req(old(h)@, ctx as usize as u64, units as u64),
    ensures
        fpu_save_ens(old(h)@, ctx as usize as u64, units as u64, final(h)@),
{
    unimplemented!()
}

#[verifier::external_body]
pub unsafe fn fpu_load(ctx: *const u8, units: usize, Tracked(h): Tracked<&mut CpuTok>)
    requires
        fpu_req(old(h)@, ctx as usize as u64, units as u64),
    ensures
        fpu_load_ens(old(h)@, ctx as usize as u64, units as u64, final(h)@),
{
    unimplemented!()
}

// ============================================================ task switch
// @site src/arch/loongarch/task/mod.rs:7 level=derived name=context_switch
// 作用: 把当前任务的 sp, fp, s0..s8, ra 存进 cur, 再从 nxt 装入这些寄存器并跳到其中的 ra. first_context_switch 只做后一半. kernel_task_entry_wrapper 只是调用 kernel_task_entry 的栈底, 没有转写.
// 前提: cur 和 nxt 两块 96 字节的上下文都归调用者, 地址是 8 的倍数, 互不重叠; 中断已关; TLB 重填能正确进行 (refill_ready); nxt 里保存的是一个可以恢复的任务, 即其中的 12 个寄存器值在 s.k.resumable 里.
// 保证: cur 里是切换前的寄存器; 切换后的寄存器来自 nxt, 其中 sp 在偏移 0, ra 在偏移 0x58, 与 TaskContext 的布局一致; 其他内存, 浮点状态, r21, tp 都不变. CSR 除 TLB 重填用的几个外不变.
// 保证: 切换后 cur 里的任务可以恢复, nxt 里的任务正在运行, 不能再恢复一次 (switched). 所以之后切回 cur 的前提成立, 只要它的上下文没有被改 (usage.rs 的 la_switch_there_and_back).
// 保证: 任务被切走后, 只要上下文没有被改, 再切回来时 sp, fp, s0..s8, ra 与切走前完全相同 (switch_roundtrip).
// 注意: "nxt 可以恢复" 是高阶的: ra 指向的代码从那个栈继续执行必须安全. 一个机器状态表达不了它, 所以用幽灵集合 s.k.resumable 表示. 新任务的初始上下文由创建它的代码说明, 这里没有证明. 任务退出后栈会释放, 它的上下文却还在集合里, 不再切换到它要由 Rust 一侧保证. Rust 一侧怎样用线性令牌表达这些, 见 routes/switch-spec/switch.rs.
// 注意: 函数在另一个任务的栈上返回, 所以没有为它写可执行的桩, 以免被误当作普通函数调用. r21 和 tp 不保存. 浮点寄存器也不保存, 由上层用 fpu 那一处的函数处理.
pub open spec fn ctx_slots() -> Slots {
    seq![
        (SP, 0x0int), (FP, 0x8int), (23int, 0x10int), (24int, 0x18int), (25int, 0x20int),
        (26int, 0x28int), (27int, 0x30int), (28int, 0x38int), (29int, 0x40int), (30int, 0x48int),
        (31int, 0x50int), (RA, 0x58int),
    ]
}

pub spec const CTX_SIZE: int = 0x60;

pub open spec fn context_switch_asm(s: Cpu, n: Refills, s2: Cpu) -> bool {
    let (nxt, cur) = (s.x[A0] as int, s.x[A1] as int);
    let m = save_regs(s.mem, cur, s.x, ctx_slots());  // st.d $sp, $a1, 0x0 ... st.d $ra, $a1, 0x58
    let x = load_regs(s.x, m, nxt, ctx_slots());  // ld.d $sp, $a0, 0x0 ... ld.d $ra, $a0, 0x58; ret
    let k = switched(s.k, ctx_of(s.x), ctx_at(s.mem, nxt));  // ghost
    s2 == refilled(Cpu { mem: m, x: x, k: k, ..s }, n)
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
pub open spec fn can_resume(s: Cpu, nxt: u64) -> bool {
    s.k.resumable.contains(ctx_at(s.mem, nxt as int))
}

pub open spec fn context_switch_req(s: Cpu, nxt: u64, cur: u64) -> bool {
    &&& plv0_irq_off(s)
    &&& refill_ready(s)
    &&& can_resume(s, nxt)
    &&& cur % 8 == 0 && nxt % 8 == 0
    &&& owns(s.mem, cur as int, CTX_SIZE)
    &&& owns(s.mem, nxt as int, CTX_SIZE)
    &&& nxt + CTX_SIZE <= cur || cur + CTX_SIZE <= nxt
}

pub open spec fn context_switch_ens(s: Cpu, nxt: u64, cur: u64, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, mem: s2.mem, csr: s2.csr, tlb: s2.tlb, k: s2.k, ..s })
    &&& s2.k == switched(s.k, ctx_of(s.x), ctx_at(s.mem, nxt as int))
    &&& can_resume(s2, cur)
    &&& same_csr(s, s2)
    &&& mem_frame(s.mem, s2.mem, cur as int, CTX_SIZE)
    &&& holds_regs(s2.mem, cur as int, s.x, ctx_slots())
    &&& holds_regs(s.mem, nxt as int, s2.x, ctx_slots())
    &&& s2.x[SP] == rd64(s.mem, nxt as int)  // set by set_stack_pointer
    &&& s2.x[RA] == rd64(s.mem, nxt + 0x58)  // the next pc, set by set_instruction_pointer
    &&& only_regs(s.x, s2.x, ctx_regs())  // tp and r21 stay
}

pub open spec fn ctx_regs() -> ISet<int> {
    iset![1int, 3, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
}

pub proof fn ctx_slots_ok()
    ensures
        slots_ok(ctx_slots(), CTX_SIZE),
        !in_slots(ctx_slots(), R21) && !in_slots(ctx_slots(), TP),
        !in_slots(ctx_slots(), A0) && !in_slots(ctx_slots(), A1),
{
}

pub proof fn context_switch_ok(s: Cpu, n: Refills, s2: Cpu)
    requires
        context_switch_req(s, s.x[A0], s.x[A1]),
        context_switch_asm(s, n, s2),
    ensures
        context_switch_ens(s, s.x[A0], s.x[A1], s2),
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
    assert(l[0] == (SP, 0x0int) && l[11] == (RA, 0x58int));
    assert(ctx_at(s2.mem, cur) =~= ctx_of(s.x));
    assert forall|r: int| !ctx_regs().contains(r) implies #[trigger] s2.x[r] == s.x[r] by {
        assert(!in_slots(l, r));
    }
    refilled_ok(Cpu { mem: s2.mem, x: s2.x, k: s2.k, ..s }, n);
}

/// Task A switches away (`a` to `a2`); later somebody switches back to it
/// (`b` to `b2`) with A's saved context intact.
pub proof fn switch_roundtrip(a: Cpu, na: Refills, a2: Cpu, b: Cpu, nb: Refills, b2: Cpu)
    requires
        context_switch_req(a, a.x[A0], a.x[A1]),
        context_switch_asm(a, na, a2),
        context_switch_req(b, b.x[A0], b.x[A1]),
        context_switch_asm(b, nb, b2),
        b.x[A0] == a.x[A1],
        forall|i: int| a.x[A1] <= i < a.x[A1] + CTX_SIZE ==> #[trigger] b.mem[i] == a2.mem[i],
    ensures
        forall|r: int| ctx_regs().contains(r) ==> #[trigger] b2.x[r] == a.x[r],
{
    let l = ctx_slots();
    ctx_slots_ok();
    context_switch_ok(a, na, a2);
    context_switch_ok(b, nb, b2);
    assert forall|i: int| 0 <= i < 12 implies b2.x[(#[trigger] l[i]).0] == a.x[l[i].0] by {
        rd_eq(a2.mem, b.mem, a.x[A1] as int + l[i].1, 8);
    }
    assert forall|r: int| ctx_regs().contains(r) implies #[trigger] b2.x[r] == a.x[r] by {
        let i = if r == 3 { 0 } else if r == 1 { 11 } else { r - 21 };
        assert(l[i].0 == r);
    }
}

/// `first_context_switch`: only the restoring half.
pub open spec fn first_context_switch_asm(s: Cpu, n: Refills, s2: Cpu) -> bool {
    let x = load_regs(s.x, s.mem, s.x[A0] as int, ctx_slots());
    let k = entered(s.k, ctx_at(s.mem, s.x[A0] as int));  // ghost
    s2 == refilled(Cpu { x: x, k: k, ..s }, n)
}

pub proof fn first_context_switch_ok(s: Cpu, n: Refills, s2: Cpu)
    requires
        plv0_irq_off(s),
        refill_ready(s),
        can_resume(s, s.x[A0]),
        s.x[A0] % 8 == 0,
        owns(s.mem, s.x[A0] as int, CTX_SIZE),
        first_context_switch_asm(s, n, s2),
    ensures
        s2 == (Cpu { x: s2.x, csr: s2.csr, tlb: s2.tlb, k: s2.k, ..s }),
        s2.k == entered(s.k, ctx_at(s.mem, s.x[A0] as int)),
        same_csr(s, s2),
        holds_regs(s.mem, s.x[A0] as int, s2.x, ctx_slots()),
        s2.x[SP] == rd64(s.mem, s.x[A0] as int),
        s2.x[RA] == rd64(s.mem, s.x[A0] + 0x58),
        only_regs(s.x, s2.x, ctx_regs()),
{
    let l = ctx_slots();
    ctx_slots_ok();
    load_ok(s.x, s.mem, s.x[A0] as int, l, CTX_SIZE);
    assert(l[0] == (SP, 0x0int) && l[11] == (RA, 0x58int));
    assert forall|r: int| !ctx_regs().contains(r) implies #[trigger] s2.x[r] == s.x[r] by {
        assert(!in_slots(l, r));
    }
    refilled_ok(Cpu { x: s2.x, k: s2.k, ..s }, n);
}

pub proof fn context_switch_sat() -> (s: Cpu)
    ensures
        context_switch_req(s, 0x1000, 0x2000),
        rd64(s.mem, 0x1058) == 0x9000_0000_0030_0000,  // ra, in the kernel image
        rd64(s.mem, 0x1000) == 0xffff_c000_0001_0000,  // sp
{
    cpu0_refill();
    assert(0u64 & 7 == 0) by (bit_vector);
    let z = cpu0();
    let m1 = wr64(z.mem, 0x1058, 0x9000_0000_0030_0000);
    let m = wr64(m1, 0x1000, 0xffff_c000_0001_0000);
    wr64_ok(z.mem, 0x1058, 0x9000_0000_0030_0000);
    wr64_ok(m1, 0x1000, 0xffff_c000_0001_0000);
    rd64_frame(m1, m, 0x1000, 8, 0x1058);
    Cpu { mem: m, k: Env { resumable: iset![ctx_at(m, 0x1000)], ..z.k }, ..z }
}

// ============================================================ traps and user mode
// @site src/arch/loongarch/trap/trap.rs:7 level=derived name=trap
// 作用: trap.S 是除 TLB 重填以外所有陷入的入口, 也包含进入用户态的 run_user. run_user 保存内核寄存器, 装入用户寄存器, ertn 进入用户态. 用户态发生陷入时, trap_entry 把用户寄存器存回上下文, 恢复内核寄存器, 从 run_user 返回. 内核态发生陷入时, trap_entry 在当前栈上存一个 TrapFrame, 调用 trap_handler, 再原样恢复.
// 前提 (run_user): 上下文 (35 个字, 地址不为 0) 和栈顶下方 104 字节归调用者, 互不重叠, 上下文地址和 sp 都是 8 的倍数; 处于 PLV0 且中断已关; 分页已开 (PG = 1, DA = 0); 不在 TLB 重填中 (TLBRERA.IsTLBR = 0); EENTRY 指向 trap_entry 且 ECFG.VS = 0; 没有对 PLV3 打开的直接映射窗口; TLB 重填入口和页表遍历参数已设好 (refill_ready); SAVE7 = 0; 上下文的 prmd 低 3 位全为 1 (PLV3, 开中断), euen 只含硬件支持的单元.
// 前提 (内核态陷入): SAVE7 = 0, 栈下方至少有 280 字节可写, sp 是 8 的倍数, 分页已开, 不在 TLB 重填中, 陷入入口和 TLB 重填入口已设好.
// 前提 (trap_handler 返回时): sp 和 TrapFrame 完好, 只有 era 可以改 (异常表修复用它跳过出错的指令); 处于 PLV0, 中断关; SAVE7 = 0; fixed_csr 中除页表根和 EUEN 以外的 CSR 不变 (EUEN 由返回路径从帧里恢复); CRMD 的分页位不变; 仍在原来的 CPU 上.
// 保证 (用户态往返): run_user 返回时 sp, ra, tp, r21, fp, s0..s8 与调用前相同; 上下文里是陷入时的全部用户寄存器, prmd, era, euen, 并且仍满足上面的前提, 可以再次进入用户态; SAVE7 = 0; 处于 PLV0, 中断关; 页表根, 陷入入口, 直接映射窗口等 CSR (fixed_csr) 和 CRMD 的分页位不变; 除 SAVE7 和 TLB 重填用的 CSR 外, 所有 CSR 都是陷入时的值, 所以 BADV, BADI, ERA 和 ESTAT 的 Ecode 描述的就是用户的这次陷入; 浮点状态是用户陷入时的; 上下文和栈上那 104 字节以外的内存不变.
// 保证 (内核态往返): 满足上面两条前提时, 执行 ertn 之前所有寄存器, prmd, euen 已与陷入时相同, era 是帧里的值; 执行 ertn 之后 PLV 和 IE 也恢复. trap_handler 没有动浮点状态的话, 浮点状态也相同 (kernel_trap_roundtrip). 返回后立刻再次陷入, 内核态陷入的前提仍然成立 (kernel_trap_again).
// 注意: 用户态期间的假设写在 user_ran 里: 用户代码不能改动内核内存和 fixed_csr 中的 CSR, 只能经陷入离开. 它是关于硬件隔离和页表的公理, 没有证明. 隔离靠页表, 所以前提要求分页已开. 用户页表只映射用户可以访问的内存, 这一条也包含在这个公理里. 其余 CSR (ESTAT, BADV, TLBEHI 等) 可以任意改变.
// 保证: 从 run_user 返回后用 fpu_save 保存浮点状态, 之后用 fpu_load 恢复, 就可以带着用户原来的浮点状态再次进入用户态 (run_user_fpu).
// 注意: refill_ready 由 bsp_boot 建立, 之后没有代码改这几个 CSR. 源码没有把它写成 run_user 的前提.
// 注意: 启动时没有代码把 SAVE7 清零. trap_entry 靠 SAVE7 = 0 判断陷入来自内核, 但 bsp_boot.S 和 init_on_cpu 都不写它, 正确性依赖固件留下 0. 反例见 bsp_boot 一节的 save7_uninit. SAVE7 不为 0 时发生内核态陷入, 第一次判断 (看 SAVE7) 当作来自用户态, 第二次判断 (看 PPLV) 当作来自内核态, 结果把 SAVE7 的值当作帧地址写寄存器, 并以它为 sp 运行 trap_handler (save7_misroute).
// 注意: 内核态的帧是 280 字节, 不是 16 的倍数. 陷入时 sp 按 16 对齐的话, 调用 trap_handler 时 sp 就不对齐, 违反 psABI (kernel_trap_misaligned).
// 注意: 返回时 EUEN 是用户的值, 不像 RISC-V 那样清掉 FS. 内核态仍能执行浮点指令, 用户的浮点状态不被破坏只靠软浮点编译目标.
// 注意: run_user 把 sp - 104 (sp 是进入 run_user 时的内核栈指针) 存进上下文第 0 个字 (general.zero), 返回后仍留在那里. 内核投递信号时, handle_pending_signal 用 copy_user_regs_from 把 general.zero 也复制进 ucontext, 再用 write_val 写到用户栈, 用户程序因此能读到内核栈地址. 这条路径是读源码确认的, 没有运行验证.
// 注意: 内核态陷入返回会恢复旧的 r21, 支持多核后与 RISC-V 的 gp 是同一个问题. 从 run_user 写 SAVE7 到 ertn 之间若发生普通异常, 会按上面 SAVE7 不为 0 的情形处理, 此时 trap_handler 的 sp 就是用户上下文的地址; 恢复 prmd, era 到 ertn 之间必须关中断. TLB 重填有自己的入口和 CSR, 可以在这些地方发生.
/// r1, r2, r4, ..., r31 at word offsets equal to their numbers.
pub open spec fn frame_slots() -> Slots {
    Seq::new(30, |i: int| if i < 2 { (i + 1, (i + 1) * 8) } else { (i + 2, (i + 2) * 8) })
}

pub spec const FRAME_SIZE: int = 280;  // 35 words: r0..r31, prmd, era, euen

/// s0..s8, fp, ra, tp, r21 on the kernel stack, words 0..13.
pub open spec fn kstack_slots() -> Slots {
    seq![
        (23int, 0int), (24int, 8int), (25int, 16int), (26int, 24int), (27int, 32int),
        (28int, 40int), (29int, 48int), (30int, 56int), (31int, 64int), (FP, 72int), (RA, 80int),
        (TP, 88int), (R21, 96int),
    ]
}

pub spec const KSAVE: int = 104;

/// `_trap_return` up to and excluding the ertn: sp points at a frame, and
/// everything is loaded from it.
pub open spec fn trap_return(s: Cpu, n: Refills) -> Cpu {
    let f = s.x[SP] as int;
    let t = setx(s, T0, rd64(s.mem, f + 32 * 8));  // LOAD_SP $t0, 32
    let t = setx(t, T1, rd64(s.mem, f + 33 * 8));  // LOAD_SP $t1, 33
    let t = setx(t, T2, rd64(s.mem, f + 34 * 8));  // LOAD_SP $t2, 34
    let t = csrwr(t, T0, PRMD);
    let t = csrwr(t, T1, ERA);
    let t = csrwr(t, T2, EUEN);
    let x = load_regs(t.x, t.mem, f, frame_slots());  // LOAD_SP $r1, 1; $r2, 2; $r4, 4 ... $r31, 31
    refilled(Cpu { x: x.insert(SP, rd64(t.mem, f + 3 * 8)), ..t }, n)  // LOAD_SP $r3, 3
}

/// run_user, up to the first user instruction.
pub open spec fn run_user_asm(s: Cpu, n: Refills, s2: Cpu) -> bool {
    let sp = s.x[SP] - KSAVE;  // addi.d $sp, $sp, -13 * XLENB
    let m = save_regs(s.mem, sp, s.x, kstack_slots());  // STORE_SP $s0, 0 ... $r21, 12
    let ctx = s.x[A0];  // move $t0, $sp; move $sp, $a0
    let m = wr64(m, ctx as int, sp as u64);  // STORE_SP $t0, 0
    let t = Cpu { mem: m, x: s.x.insert(SP, ctx).insert(T0, ctx), ..s };  // move $t0, $sp
    s2 == ertn(trap_return(csrwr(t, T0, SAVE7), n))  // csrwr $t0, SAVE_SCRATCH; ...; ertn
}

/// PRMD says PLV3 with interrupts on; EUEN names only units the CPU has.
pub open spec fn user_ctx_ok(m: Mem, ctx: int, units: u64) -> bool {
    &&& rd64(m, ctx + 256) & 7 == 7
    &&& rd64(m, ctx + 272) & !units == 0
}

pub open spec fn trap_csrs_legal(s: Cpu) -> bool {
    legal(s, CRMD) && legal(s, PRMD) && legal(s, ERA) && legal(s, EUEN) && legal(s, SAVE7)
}

/// Address of trap_entry, fixed at link time.
pub uninterp spec fn trap_entry_va() -> u64;

/// Traps go to trap_entry: EENTRY names it, and ECFG.VS (18:16) is 0, so there
/// is one entry for all of them. init_on_cpu does both.
pub open spec fn trap_ready(s: Cpu) -> bool {
    &&& legal(s, EENTRY) && s.csr[EENTRY] == trap_entry_va()
    &&& legal(s, ECFG) && (s.csr[ECFG] >> 16) & 7 == 0
}

/// No direct-mapped window is open to PLV3 (bit 3), so user accesses all go
/// through the page tables.
pub open spec fn no_user_window(s: Cpu) -> bool {
    &&& legal(s, DMW0) && legal(s, DMW1) && legal(s, DMW2) && legal(s, DMW3)
    &&& s.csr[DMW0] & 8 == 0 && s.csr[DMW1] & 8 == 0 && s.csr[DMW2] & 8 == 0 && s.csr[DMW3] & 8 == 0
}

pub open spec fn run_user_req(s: Cpu, ctx: u64) -> bool {
    let sp = s.x[SP];
    &&& trap_csrs_legal(s)
    &&& paging_on(s)  // otherwise user accesses are not checked at all
    &&& not_refill(s)
    &&& trap_ready(s)
    &&& no_user_window(s)
    &&& s.csr[SAVE7] == 0
    &&& plv0_irq_off(s)
    &&& refill_ready(s)
    &&& sp >= KSAVE
    &&& sp % 8 == 0 && ctx % 8 == 0
    &&& owns(s.mem, sp - KSAVE, KSAVE)
    &&& ctx != 0  // 0 in SAVE7 means "from the kernel"
    &&& ctx + FRAME_SIZE <= u64::MAX
    &&& owns(s.mem, ctx as int, FRAME_SIZE)
    &&& ctx + FRAME_SIZE <= sp - KSAVE || sp <= ctx
    &&& user_ctx_ok(s.mem, ctx as int, s.units)
}

/// CSRs that only kernel software writes. Neither traps, TLB refills nor user
/// code change them.
pub open spec fn fixed_csr(c: int) -> bool {
    ||| c == EUEN || c == ECFG || c == EENTRY || c == TLBRENTRY  // units, interrupt mask, vectors
    ||| c == ASID || c == PGDL || c == PGDH || c == PWCL || c == PWCH || c == STLBPS  // page tables
    ||| c == DMW0 || c == DMW1 || c == DMW2 || c == DMW3
    ||| c == SAVE7
}

/// What user mode may do before it traps: its registers and floating-point
/// state are arbitrary, but kernel memory and `fixed_csr` are untouched. On
/// the trap the hardware saves PLV and IE to PRMD and clears them, and writes
/// ERA, ESTAT, BADV and others; the paging mode stays. An axiom about the ISA
/// and the page tables, not something proved here.
pub open spec fn user_ran(s: Cpu, t: Cpu) -> bool {
    &&& t.mem == s.mem
    &&& t.units == s.units && t.k == s.k
    &&& fpu_wf(t)
    &&& t.csr.dom() == s.csr.dom()
    &&& t.csr[PRMD] & 7 == s.csr[CRMD] & 7
    &&& t.csr[CRMD] & 7 == 0
    &&& crmd_kept(s, t)
    &&& refill_kept(s, t)
    &&& forall|c: int| legal(s, c) && fixed_csr(c) ==> #[trigger] t.csr[c] == s.csr[c]
    &&& forall|r: int| !is_reg(r) ==> #[trigger] t.x[r] == s.x[r]  // there are no such registers
}

/// `_trap_from_user` up to the branch on PPLV. sp is the frame, and SAVE7
/// holds the interrupted sp.
pub open spec fn trap_save(s: Cpu) -> Cpu {
    let f = s.x[SP] as int;
    let m = save_regs(s.mem, f, s.x, frame_slots());  // STORE_SP $r1, 1; $r2, 2; $r4, 4 ... $r31, 31
    let t = csrrd(s, T0, SAVE7);
    let t = csrwr(t, 0, SAVE7);  // csrwr $zero, SAVE_SCRATCH
    let t = csrrd(t, T1, PRMD);
    let t = csrrd(t, T2, ERA);
    let t = csrrd(t, T3, EUEN);
    let m = wr64(m, f + 3 * 8, t.x[T0]);  // STORE_SP $t0, 3
    let m = wr64(m, f + 32 * 8, t.x[T1]);  // STORE_SP $t1, 32
    let m = wr64(m, f + 33 * 8, t.x[T2]);  // STORE_SP $t2, 33
    let m = wr64(m, f + 34 * 8, t.x[T3]);  // STORE_SP $t3, 34
    setx(Cpu { mem: m, ..t }, T1, t.x[T1] & 0x3)  // andi $t1, $t1, 0x3
}

/// `_end_trap_from_user`, up to the `ret` to run_user's caller.
pub open spec fn end_from_user_i(s: Cpu) -> Cpu {
    let sp = rd64(s.mem, s.x[SP] as int);  // LOAD_SP $sp, 0
    let x = load_regs(s.x.insert(SP, sp), s.mem, sp as int, kstack_slots());  // LOAD_SP $s0, 0 ... $r21, 12
    Cpu { x: x.insert(SP, (sp + KSAVE) as u64), ..s }  // addi.d $sp, $sp, 13 * XLENB; ret
}

/// `_end_trap_from_kernel`, up to the jump to trap_handler. `ret` is the
/// address of _trap_return and `hd` that of trap_handler.
pub open spec fn end_from_kernel_i(s: Cpu, ret: u64, hd: u64) -> Cpu {
    let t = setx(s, A0, s.x[SP]);  // move $a0, $sp
    let t = setx(t, RA, ret);  // la.local $ra, _trap_return
    setx(t, T0, hd)  // la.local $t0, trap_handler; jr $t0
}

/// trap_entry, on both paths.
pub open spec fn trap_entry_asm(t: Cpu, ret: u64, hd: u64, n: Refills, s2: Cpu) -> bool {
    let e = csrwr(t, SP, SAVE7);  // csrwr $sp, SAVE_SCRATCH
    let e = if e.x[SP] != 0 {  // bnez $sp, _trap_from_user
        e
    } else {
        let e = csrrd(e, SP, SAVE7);  // csrrd $sp, SAVE_SCRATCH
        setx(e, SP, (e.x[SP] - 35 * 8) as u64)  // addi.d $sp, $sp, -35 * XLENB
    };
    let e = trap_save(e);
    let e = if e.x[T1] != 0 {  // bnez $t1, _end_trap_from_user
        end_from_user_i(e)
    } else {
        end_from_kernel_i(e, ret, hd)
    };
    s2 == refilled(e, n)
}

pub proof fn frame_slots_ok()
    ensures
        slots_ok(frame_slots(), FRAME_SIZE),
        forall|r: int| 1 <= r < 32 && r != 3 ==> #[trigger] in_slots(frame_slots(), r),
        !in_slots(frame_slots(), SP),
        forall|r: int| !is_reg(r) ==> !#[trigger] in_slots(frame_slots(), r),
{
    let l = frame_slots();
    assert forall|r: int| 1 <= r < 32 && r != 3 implies #[trigger] in_slots(l, r) by {
        if r < 3 {
            assert(l[r - 1].0 == r);
        } else {
            assert(l[r - 2].0 == r);
        }
    }
}

pub proof fn kstack_slots_ok()
    ensures
        slots_ok(kstack_slots(), KSAVE),
        !in_slots(kstack_slots(), SP),
        forall|r: int| !is_reg(r) ==> !#[trigger] in_slots(kstack_slots(), r),
        forall|r: int|
            is_reg(r) && r != SP && !caller_saved().contains(r) ==> #[trigger] in_slots(
                kstack_slots(),
                r,
            ),
{
    let l = kstack_slots();
    assert forall|r: int|
        is_reg(r) && r != SP && !caller_saved().contains(r) implies #[trigger] in_slots(l, r) by {
        let i = if r == RA { 10 } else if r == TP { 11 } else if r == R21 { 12 } else if r == FP {
            9
        } else {
            r - 23
        };
        assert(l[i].0 == r);
    }
}

/// Loading a frame gives every register the word with its number.
pub proof fn trap_return_ok(s: Cpu, n: Refills)
    requires
        trap_csrs_legal(s),
    ensures
        ({
            let (f, r) = (s.x[SP] as int, trap_return(s, n));
            &&& r == (Cpu { x: r.x, csr: r.csr, tlb: r.tlb, ..s })
            &&& forall|i: int| 1 <= i < 32 ==> #[trigger] r.x[i] == rd64(s.mem, f + i * 8)
            &&& forall|i: int| !is_reg(i) ==> #[trigger] r.x[i] == s.x[i]
            &&& r.csr[PRMD] == rd64(s.mem, f + 256)
            &&& r.csr[ERA] == rd64(s.mem, f + 264)
            &&& r.csr[EUEN] == rd64(s.mem, f + 272)
            &&& r.csr.dom() == s.csr.dom()
            &&& refill_kept(s, r)
            &&& forall|c: int|
                legal(s, c) && !refill_csr(c) && c != PRMD && c != ERA && c != EUEN
                    ==> #[trigger] r.csr[c] == s.csr[c]
        }),
{
    let f = s.x[SP] as int;
    let r = trap_return(s, n);
    let l = frame_slots();
    frame_slots_ok();
    let t = setx(s, T0, rd64(s.mem, f + 32 * 8));
    let t = setx(t, T1, rd64(s.mem, f + 33 * 8));
    let t = setx(t, T2, rd64(s.mem, f + 34 * 8));
    let t = csrwr(csrwr(csrwr(t, T0, PRMD), T1, ERA), T2, EUEN);
    load_ok(t.x, s.mem, f, l, FRAME_SIZE);
    refilled_ok(t, n);
    assert forall|i: int| 1 <= i < 32 implies #[trigger] r.x[i] == rd64(s.mem, f + i * 8) by {
        if i != 3 {
            assert(in_slots(l, i));
            let j = choose|j: int| 0 <= j < l.len() && (#[trigger] l[j]).0 == i;
            assert(l[j].1 == i * 8);
        }
    }
    assert forall|i: int| !is_reg(i) implies #[trigger] r.x[i] == s.x[i] by {
        assert(!in_slots(l, i));
    }
    assert(r.csr.dom() =~= s.csr.dom());
}

pub proof fn run_user_ok(s: Cpu, n: Refills, s2: Cpu)
    requires
        run_user_req(s, s.x[A0]),
        run_user_asm(s, n, s2),
    ensures
        ({
            let (ctx, sp) = (s.x[A0] as int, s.x[SP] - KSAVE);
            &&& s2.csr[CRMD] & 7 == 7  // PLV3, interrupts on
            &&& crmd_kept(s, s2) && refill_kept(s, s2)
            &&& s2.csr[ERA] == rd64(s.mem, ctx + 264)  // the user pc
            &&& s2.csr[EUEN] == rd64(s.mem, ctx + 272)
            &&& s2.csr[SAVE7] == ctx
            &&& s2 == (Cpu { x: s2.x, csr: s2.csr, mem: s2.mem, tlb: s2.tlb, ..s })
            &&& s2.csr.dom() == s.csr.dom()
            &&& forall|c: int|
                legal(s, c) && fixed_csr(c) && c != EUEN && c != SAVE7 ==> #[trigger] s2.csr[c]
                    == s.csr[c]
            &&& forall|r: int| 1 <= r < 32 ==> #[trigger] s2.x[r] == rd64(s.mem, ctx + r * 8)
            &&& forall|r: int| !is_reg(r) ==> #[trigger] s2.x[r] == s.x[r]
            &&& holds_regs(s2.mem, sp, s.x, kstack_slots())
            &&& rd64(s2.mem, ctx) == sp
            &&& s2.mem.dom() == s.mem.dom()
            &&& forall|i: int|
                !(sp <= i < sp + KSAVE) && !(ctx <= i < ctx + 8) ==> #[trigger] s2.mem[i] == s.mem[i]
        }),
{
    let (ctx, sp) = (s.x[A0] as int, s.x[SP] - KSAVE);
    let l = kstack_slots();
    let m1 = save_regs(s.mem, sp, s.x, l);
    let m = wr64(m1, ctx, sp as u64);
    kstack_slots_ok();
    save_ok(s.mem, sp, s.x, l, KSAVE);
    owns_sub(s.mem, m1, ctx, FRAME_SIZE, ctx, 8);
    wr64_ok(m1, ctx, sp as u64);
    assert forall|i: int| 0 <= i < l.len() implies rd64(m, sp + (#[trigger] l[i]).1)
        == s.x[l[i].0] by {
        rd64_wr64(m1, ctx, sp as u64, sp + l[i].1);
    }
    assert forall|w: int| 1 <= w < 35 implies #[trigger] rd64(m, ctx + w * 8) == rd64(
        s.mem,
        ctx + w * 8,
    ) by {
        rd_eq(s.mem, m, ctx + w * 8, 8);
    }
    assert(rd64(m, ctx + 32 * 8) == rd64(s.mem, ctx + 32 * 8));
    assert(rd64(m, ctx + 33 * 8) == rd64(s.mem, ctx + 33 * 8));
    assert(rd64(m, ctx + 34 * 8) == rd64(s.mem, ctx + 34 * 8));
    let t = Cpu { mem: m, x: s.x.insert(SP, s.x[A0]).insert(T0, s.x[A0]), ..s };
    let t = csrwr(t, T0, SAVE7);
    trap_return_ok(t, n);
    ertn_ok(trap_return(t, n));
    assert(s2.csr.dom() =~= s.csr.dom());
}

/// The frame holds the interrupted registers, prmd, era and euen.
pub open spec fn holds_frame(m: Mem, f: int, x: IMap<int, u64>, prmd: u64, era: u64, euen: u64) -> bool {
    &&& forall|r: int| 1 <= r < 32 ==> rd64(m, f + r * 8) == #[trigger] x[r]
    &&& rd64(m, f + 256) == prmd
    &&& rd64(m, f + 264) == era
    &&& rd64(m, f + 272) == euen
}

pub proof fn trap_save_ok(s: Cpu)
    requires
        owns(s.mem, s.x[SP] as int, FRAME_SIZE),
    ensures
        ({
            let (t, f) = (trap_save(s), s.x[SP] as int);
            let x = s.x.insert(SP, s.csr[SAVE7]);
            &&& holds_frame(t.mem, f, x, s.csr[PRMD], s.csr[ERA], s.csr[EUEN])
            &&& mem_frame(s.mem, t.mem, f, FRAME_SIZE)
            &&& rd64(t.mem, f) == rd64(s.mem, f)  // word 0 is not written
            &&& t == (Cpu { x: t.x, mem: t.mem, csr: s.csr.insert(SAVE7, 0), ..s })
            &&& t.x[T1] == s.csr[PRMD] & 3
            &&& only_regs(s.x, t.x, iset![T0, T1, T2, T3])
        }),
{
    let l = frame_slots();
    frame_slots_ok();
    let f = s.x[SP] as int;
    let (old_sp, pr, ep, eu) = (s.csr[SAVE7], s.csr[PRMD], s.csr[ERA], s.csr[EUEN]);
    let m0 = save_regs(s.mem, f, s.x, l);
    let m1 = wr64(m0, f + 24, old_sp);
    let m2 = wr64(m1, f + 256, pr);
    let m3 = wr64(m2, f + 264, ep);
    let m4 = wr64(m3, f + 272, eu);
    save_ok(s.mem, f, s.x, l, FRAME_SIZE);
    owns_sub(s.mem, m0, f, FRAME_SIZE, f + 24, 8);
    wr64_ok(m0, f + 24, old_sp);
    owns_sub(s.mem, m1, f, FRAME_SIZE, f + 256, 8);
    wr64_ok(m1, f + 256, pr);
    owns_sub(s.mem, m2, f, FRAME_SIZE, f + 264, 8);
    wr64_ok(m2, f + 264, ep);
    owns_sub(s.mem, m3, f, FRAME_SIZE, f + 272, 8);
    wr64_ok(m3, f + 272, eu);
    assert(trap_save(s).mem == m4);
    let x = s.x.insert(SP, old_sp);
    assert forall|r: int| 1 <= r < 32 implies rd64(m4, f + r * 8) == #[trigger] x[r] by {
        rd64_wr64(m0, f + 24, old_sp, f + r * 8);
        rd64_wr64(m1, f + 256, pr, f + r * 8);
        rd64_wr64(m2, f + 264, ep, f + r * 8);
        rd64_wr64(m3, f + 272, eu, f + r * 8);
        if r != 3 {
            assert(in_slots(l, r));
            let i = choose|i: int| 0 <= i < l.len() && (#[trigger] l[i]).0 == r;
            assert(rd64(m0, f + l[i].1) == s.x[l[i].0]);
        }
    }
    rd64_wr64(m2, f + 264, ep, f + 256);
    rd64_wr64(m3, f + 272, eu, f + 256);
    rd64_wr64(m3, f + 272, eu, f + 264);
    // word 0: no slot covers it
    save_above(s.mem, f, s.x, l, 8);
    rd_eq(s.mem, m4, f, 8);
}

/// Saves at offsets >= `lo` leave the bytes below `base + lo` alone.
pub proof fn save_above(m: Mem, base: int, x: IMap<int, u64>, l: Slots, lo: int)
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
        save_above(m, base, x, p, lo);
        let last = l[l.len() - 1];
        wr_at(save_regs(m, base, x, p), base + last.1, 8, x[last.0] as nat);
    }
}

/// a0..a7, t0..t8: what a C function may change.
pub open spec fn caller_saved() -> ISet<int> {
    ISet::new(|r: int| 4 <= r <= 20)
}

/// run_user as its Rust caller sees it: enter user mode, run anything there,
/// trap back. `t` is the state at the trap.
pub open spec fn run_user_ens(s: Cpu, ctx: u64, t: Cpu, s2: Cpu) -> bool {
    &&& s2.csr[SAVE7] == 0
    &&& plv0_irq_off(s2)
    &&& s2.csr[EUEN] == rd64(s.mem, ctx + 272)  // still the user's
    &&& s2.csr.dom() == s.csr.dom()
    &&& forall|c: int|
        legal(s, c) && fixed_csr(c) && c != EUEN ==> #[trigger] s2.csr[c] == s.csr[c]
    &&& crmd_kept(s, s2) && refill_kept(s, s2)
    // the CSRs that describe the trap are the user's: ERA, BADV, BADI, ...
    &&& forall|c: int|
        legal(t, c) && !refill_csr(c) && c != SAVE7 ==> #[trigger] s2.csr[c] == t.csr[c]
    &&& s2.ecode == t.ecode
    &&& only_regs(s.x, s2.x, caller_saved())
    &&& s2.f == t.f && s2.fcc == t.fcc && s2.fcsr == t.fcsr  // still the user's
    &&& s2.units == s.units && s2.k == s.k && fpu_wf(s2)  // ready for fpu_save
    &&& refill_ready(s2)
    &&& holds_frame(s2.mem, ctx as int, t.x, t.csr[PRMD], t.csr[ERA], t.csr[EUEN])
    &&& user_ctx_ok(s2.mem, ctx as int, s.units)
    &&& rd64(s2.mem, ctx as int) == s.x[SP] - KSAVE  // a kernel address left in general.zero
    &&& s2.mem.dom() == s.mem.dom()
    &&& forall|i: int|
        !(s.x[SP] - KSAVE <= i < s.x[SP]) && !(ctx <= i < ctx + FRAME_SIZE)
            ==> #[trigger] s2.mem[i] == s.mem[i]
}

pub proof fn trap_ok(s: Cpu, n: Refills, u: Cpu, t: Cpu, ret: u64, hd: u64, n2: Refills, s2: Cpu)
    requires
        run_user_req(s, s.x[A0]),
        run_user_asm(s, n, u),
        user_ran(u, t),
        trap_entry_asm(t, ret, hd, n2, s2),
    ensures
        run_user_ens(s, s.x[A0], t, s2),
{
    let (ctx, sp) = (s.x[A0], s.x[SP] - KSAVE);
    let l = kstack_slots();
    run_user_ok(s, n, u);
    kstack_slots_ok();
    assert(fixed_csr(SAVE7) && fixed_csr(EUEN));
    let s1 = csrwr(t, SP, SAVE7);
    assert(s1.x[SP] == ctx && s1.csr[SAVE7] == t.x[SP]);
    owns_sub(s.mem, t.mem, ctx as int, FRAME_SIZE, ctx as int, FRAME_SIZE);
    trap_save_ok(s1);
    let s3 = trap_save(s1);
    assert(s3.x[SP] == ctx);
    assert(rd64(s3.mem, ctx as int) == sp);
    let v = t.csr[PRMD];
    assert(v & 7 == 7 ==> v & 3 == 3) by (bit_vector);
    let x0 = s3.x.insert(SP, sp as u64);
    load_ok(x0, s3.mem, sp, l, KSAVE);
    assert forall|i: int| 0 <= i < 13 implies s2.x[(#[trigger] l[i]).0] == s.x[l[i].0] by {
        rd_eq(u.mem, s3.mem, sp + l[i].1, 8);
        assert(in_slots(l, l[i].0));
    }
    assert forall|r: int| !caller_saved().contains(r) implies #[trigger] s2.x[r] == s.x[r] by {
        if is_reg(r) && r != SP {
            assert(in_slots(l, r));
            let i = choose|i: int| 0 <= i < l.len() && (#[trigger] l[i]).0 == r;
            assert(s2.x[l[i].0] == s.x[l[i].0]);
        } else if r != SP {
            assert(!in_slots(l, r));
            assert(u.x[r] == s.x[r] && t.x[r] == u.x[r]);
        }
    }
    assert forall|r: int| 1 <= r < 32 implies rd64(s2.mem, ctx + r * 8) == #[trigger] t.x[r] by {
        assert(s1.x.insert(SP, t.x[SP])[r] == t.x[r]);
    }
    assert(s2.csr.dom() =~= s.csr.dom());
    assert(fixed_csr(TLBRENTRY) && fixed_csr(PWCL) && fixed_csr(PWCH));
    assert(t.csr[PRMD] & 3 != 0) by {
        assert(v & 7 == 7 ==> v & 3 == 3) by (bit_vector);
    }
    refilled_ok(end_from_user_i(s3), n2);
}

/// The kernel runs with paging on, and a trap would go to trap_entry and be
/// recognised as one from the kernel.
pub open spec fn kernel_ready(s: Cpu) -> bool {
    &&& trap_csrs_legal(s)
    &&& trap_ready(s)
    &&& paging_on(s)
    &&& not_refill(s)
    &&& refill_ready(s)
    &&& plv0(s)
    &&& s.csr[SAVE7] == 0
}

pub open spec fn trap_from_kernel_req(t: Cpu) -> bool {
    &&& kernel_ready(t)
    &&& plv0_irq_off(t)  // the hardware did this on the trap
    &&& t.csr[PRMD] & 3 == 0
    &&& t.x[SP] >= FRAME_SIZE && t.x[SP] % 8 == 0
    &&& owns(t.mem, t.x[SP] - FRAME_SIZE, FRAME_SIZE)
}

/// What the hardware does on a trap other than a TLB refill or machine error.
/// It also writes ERA, BADV and others, so those are left open.
pub open spec fn hw_trap(e: Cpu, t: Cpu) -> bool {
    &&& t == (Cpu { csr: t.csr, ecode: t.ecode, tlb: t.tlb, ..e })
    &&& t.csr.dom() == e.csr.dom()
    &&& t.csr[PRMD] & 7 == e.csr[CRMD] & 7
    &&& t.csr[CRMD] & 7 == 0
    &&& crmd_kept(e, t)
    &&& refill_kept(e, t)
    &&& forall|c: int| legal(e, c) && fixed_csr(c) ==> #[trigger] t.csr[c] == e.csr[c]
}

/// What trap_handler finds.
pub open spec fn trap_from_kernel_ens(t: Cpu, ret: u64, h: Cpu) -> bool {
    let f = t.x[SP] - FRAME_SIZE;
    &&& h.x[SP] == f && h.x[A0] == f && h.x[RA] == ret
    &&& h == (Cpu { x: h.x, mem: h.mem, csr: h.csr, tlb: h.tlb, ..t })
    &&& same_csr(t, h)
    &&& only_regs(t.x, h.x, iset![RA, SP, A0, T0, T1, T2, T3])  // all in the frame
    &&& mem_frame(t.mem, h.mem, f, FRAME_SIZE)
    &&& holds_frame(h.mem, f, t.x, t.csr[PRMD], t.csr[ERA], t.csr[EUEN])
}

pub proof fn trap_from_kernel_ok(t: Cpu, ret: u64, hd: u64, n: Refills, h: Cpu)
    requires
        trap_from_kernel_req(t),
        trap_entry_asm(t, ret, hd, n, h),
    ensures
        trap_from_kernel_ens(t, ret, h),
        h.x[T0] == hd,  // the next pc
{
    let f = t.x[SP] - FRAME_SIZE;
    let s1 = csrwr(t, SP, SAVE7);
    let s2 = csrrd(s1, SP, SAVE7);
    let s2 = setx(s2, SP, (s2.x[SP] - 35 * 8) as u64);
    assert(s2.x[SP] == f && s2.csr[SAVE7] == t.x[SP]);
    trap_save_ok(s2);
    assert forall|r: int| 1 <= r < 32 implies rd64(h.mem, f + r * 8) == #[trigger] t.x[r] by {
        assert(s2.x.insert(SP, t.x[SP])[r] == t.x[r]);
    }
    assert(h.csr.dom() =~= t.csr.dom());
    refilled_ok(end_from_kernel_i(trap_save(s2), ret, hd), n);
}

/// The state `r` in which trap_handler returns, having been entered in `h`, on
/// the same CPU: the r21 in the frame is that of the CPU that trapped. It may
/// have slept, so other tasks may have become resumable. It may have changed the page-table roots, EUEN and the era in the frame.
pub open spec fn handler_ok(h: Cpu, r: Cpu) -> bool {
    let f = h.x[SP] as int;
    &&& plv0_irq_off(r)
    &&& r.x[SP] == f
    &&& r.k == (Env { resumable: r.k.resumable, ..h.k })
    &&& r.mem.dom() == h.mem.dom()
    &&& forall|i: int|
        f <= i < f + FRAME_SIZE && !(f + 264 <= i < f + 272) ==> #[trigger] r.mem[i] == h.mem[i]
    &&& r.csr.dom() == h.csr.dom()
    &&& forall|c: int|
        legal(h, c) && fixed_csr(c) && c != PGDL && c != PGDH && c != EUEN
            ==> #[trigger] r.csr[c] == h.csr[c]  // SAVE7 included
    &&& crmd_kept(h, r) && refill_kept(h, r)
}

/// A kernel trap is invisible to the interrupted code if the handler returns
/// as `handler_ok` says. `p` is the state just before the ertn, `e` the one
/// after it.
pub proof fn kernel_trap_roundtrip(t: Cpu, ret: u64, hd: u64, n: Refills, h: Cpu, r: Cpu, n2: Refills)
    requires
        trap_from_kernel_req(t),
        trap_entry_asm(t, ret, hd, n, h),
        handler_ok(h, r),
    ensures
        rd64(h.mem, h.x[SP] + 264) == t.csr[ERA],
        ({
            let p = trap_return(r, n2);
            let e = ertn(p);
            &&& p == (Cpu { x: p.x, csr: p.csr, tlb: p.tlb, ..r })
            &&& forall|i: int| 1 <= i < 32 ==> #[trigger] p.x[i] == t.x[i]
            // where execution resumes: the trapped pc, unless the handler changed it
            &&& p.csr[ERA] == rd64(r.mem, h.x[SP] + 264)
            &&& p.csr[PRMD] == t.csr[PRMD]
            &&& p.csr[EUEN] == t.csr[EUEN]
            &&& plv0_irq_off(p)  // so nothing overwrites ERA and PRMD before the ertn
            &&& not_refill(p)  // so the ertn uses them
            &&& e == (Cpu { csr: e.csr, ..p })
            &&& e.csr[CRMD] & 7 == t.csr[PRMD] & 7  // PLV and IE before the trap
            &&& crmd_kept(t, e)
            &&& r.f == h.f && r.fcc == h.fcc && r.fcsr == h.fcsr ==> e.f == t.f && e.fcc == t.fcc
                && e.fcsr == t.fcsr
            &&& kernel_ready(e)
            &&& get_base_req(t) ==> get_base_req(e)  // the r21 invariant
            &&& e.mem.dom() == t.mem.dom()
        }),
{
    let f = t.x[SP] - FRAME_SIZE;
    trap_from_kernel_ok(t, ret, hd, n, h);
    assert(fixed_csr(EENTRY) && fixed_csr(ECFG) && fixed_csr(SAVE7));
    assert(fixed_csr(TLBRENTRY) && fixed_csr(PWCL) && fixed_csr(PWCH));
    trap_return_ok(r, n2);
    let p = trap_return(r, n2);
    ertn_ok(p);
    assert forall|w: int| 1 <= w < 35 && w != 33 implies #[trigger] rd64(r.mem, f + w * 8) == rd64(
        h.mem,
        f + w * 8,
    ) by {
        rd_eq(h.mem, r.mem, f + w * 8, 8);
    }
    assert(rd64(r.mem, f + 32 * 8) == rd64(h.mem, f + 32 * 8));
    assert(rd64(r.mem, f + 34 * 8) == rd64(h.mem, f + 34 * 8));
    assert forall|i: int| 1 <= i < 32 implies #[trigger] p.x[i] == t.x[i] by {
        assert(rd64(r.mem, f + i * 8) == rd64(h.mem, f + i * 8));
    }
    let (c, d, q) = (t.csr[CRMD], ertn(p).csr[CRMD], t.csr[PRMD]);
    assert(c & 0x18 == 0x10 && d & 0x1f8 == c & 0x1f8 ==> d & 0x18 == 0x10) by (bit_vector);
    assert(q & 3 == 0 && d & 7 == q & 7 ==> d & 3 == 0) by (bit_vector);
}

/// The interrupted code can trap again right after such a return.
pub proof fn kernel_trap_again(t: Cpu, ret: u64, hd: u64, n: Refills, h: Cpu, r: Cpu, n2: Refills, t2: Cpu)
    requires
        trap_from_kernel_req(t),
        trap_entry_asm(t, ret, hd, n, h),
        handler_ok(h, r),
        hw_trap(ertn(trap_return(r, n2)), t2),
    ensures
        trap_from_kernel_req(t2),
{
    kernel_trap_roundtrip(t, ret, hd, n, h, r, n2);
    let e = ertn(trap_return(r, n2));
    assert(fixed_csr(EENTRY) && fixed_csr(ECFG) && fixed_csr(SAVE7));
    assert(fixed_csr(TLBRENTRY) && fixed_csr(PWCL) && fixed_csr(PWCH));
    let (c, d, q) = (e.csr[CRMD], t2.csr[CRMD], t2.csr[PRMD]);
    assert(c & 0x18 == 0x10 && d & 0x1f8 == c & 0x1f8 ==> d & 0x18 == 0x10) by (bit_vector);
    assert(c & 3 == 0 && q & 7 == c & 7 ==> q & 3 == 0) by (bit_vector);
    assert(d & 7 == 0 ==> d & 3 == 0) by (bit_vector);
    assert(t2.x[SP] == t.x[SP]);
}

/// A trap from the kernel while SAVE7 is not 0: the first branch takes it for
/// a user trap, the second for a kernel one, and trap_handler runs with the
/// value of SAVE7 as its stack pointer and frame.
pub proof fn save7_misroute(t: Cpu, ret: u64, hd: u64, n: Refills, h: Cpu)
    requires
        t.csr[SAVE7] != 0,
        t.csr[PRMD] & 3 == 0,
        trap_entry_asm(t, ret, hd, n, h),
    ensures
        h.x[SP] == t.csr[SAVE7] && h.x[A0] == t.csr[SAVE7] && h.x[RA] == ret,
{
}

/// The psABI wants sp to be a multiple of 16 at a call. trap_handler never
/// gets that when the interrupted code had it.
pub proof fn kernel_trap_misaligned(t: Cpu, ret: u64, hd: u64, n: Refills, h: Cpu)
    requires
        trap_from_kernel_req(t),
        trap_entry_asm(t, ret, hd, n, h),
        t.x[SP] % 16 == 0,
    ensures
        h.x[SP] % 16 == 8,
{
    trap_from_kernel_ok(t, ret, hd, n, h);
}

/// Both preconditions can be met.
pub proof fn trap_sat() -> (s: Cpu)
    ensures
        run_user_req(s, 0x1000),
        trap_from_kernel_req(s),
{
    let z = cpu0();
    let m = wr64(z.mem, 0x1100, 7);
    let s = Cpu {
        x: z.x.insert(SP, 0x9000),
        mem: m,
        csr: z.csr.insert(EENTRY, trap_entry_va()).insert(CRMD, 0x10),
        ..z
    };
    assert(0u64 & 8 == 0 && (0u64 >> 16) & 7 == 0) by (bit_vector);
    assert(0x10u64 & 0x18 == 0x10 && 0x10u64 & 7 == 0 && 0x10u64 & 3 == 0 && 0u64 & 1 == 0)
        by (bit_vector);
    cpu0_refill();
    wr64_ok(z.mem, 0x1100, 7);
    rd64_wr64(z.mem, 0x1100, 7, 0x1110);
    zero_word(z.mem, 0x1110);
    assert(7u64 & 7 == 7 && 0u64 & !7u64 == 0 && 0u64 & 7 == 0 && 0u64 & 3 == 0) by (bit_vector);
    s
}

/// The contracts compose: run_user, save the user's floating-point state, do
/// other things (`b`), load it, and run_user can be entered again with the
/// state the user had. `fp` is an FpuContext apart from the user context.
pub proof fn run_user_fpu(s: Cpu, ctx: u64, t: Cpu, s2: Cpu, fp: u64, s3: Cpu, b: Cpu, b2: Cpu)
    requires
        run_user_req(s, ctx),
        run_user_ens(s, ctx, t, s2),
        owns(s.mem, fp as int, FPU_SIZE),
        fp % 32 == 0 && fp + FPU_SIZE <= u64::MAX,
        apart(fp as int, FPU_SIZE, ctx as int, FRAME_SIZE),
        s.units & FPE != 0,
        fpu_save_ens(s2, fp, s2.units, s3),
        // what happens in between leaves these alone
        b.units == s3.units && b.mem == s3.mem && b.csr == s3.csr,
        b.k == (Env { resumable: b.k.resumable, ..s3.k }),
        b.x[SP] == s3.x[SP],
        fpu_load_ens(b, fp, b.units, b2),
    ensures
        fpu_req(s2, fp, s2.units),  // the save may be called
        b2.f == t.f && b2.fcc == t.fcc && b2.fcsr == t.fcsr,
        b2.x[SP] == s.x[SP],
        user_ctx_ok(b2.mem, ctx as int, b2.units),
        run_user_req(b2, ctx),
{
    let u = s.units;
    assert(u & !u == 0) by (bit_vector);
    let (c, d) = (s.csr[CRMD], s2.csr[CRMD]);
    assert(c & 0x18 == 0x10 && d & 0x1f8 == c & 0x1f8 ==> d & 0x18 == 0x10) by (bit_vector);
    assert(fixed_csr(EENTRY) && fixed_csr(ECFG) && fixed_csr(DMW0) && fixed_csr(DMW1) && fixed_csr(
        DMW2,
    ) && fixed_csr(DMW3) && fixed_csr(TLBRENTRY) && fixed_csr(PWCL) && fixed_csr(PWCH));
    fpu_roundtrip(s2, s3, b, b2, fp);
    owns_sub(s.mem, s2.mem, fp as int, FPU_SIZE, fp as int, FPU_SIZE);
    owns_sub(s.mem, b2.mem, ctx as int, FRAME_SIZE, ctx as int, FRAME_SIZE);
    owns_sub(s.mem, b2.mem, s.x[SP] - KSAVE, KSAVE, s.x[SP] - KSAVE, KSAVE);
    rd_eq(s2.mem, s3.mem, ctx + 256, 8);
    rd_eq(s2.mem, s3.mem, ctx + 272, 8);
}

/// Runs the user task until it traps. The user's behaviour is the ghost `t`.
#[verifier::external_body]
pub unsafe fn run_user(ctx: *mut u8, Tracked(h): Tracked<&mut CpuTok>) -> (t: Ghost<Cpu>)
    requires
        run_user_req(old(h)@, ctx as usize as u64),
    ensures
        run_user_ens(old(h)@, ctx as usize as u64, t@, final(h)@),
{
    unimplemented!()
}

// ============================================================ boot
pub spec const KOFF: u64 = 0x9000_0000_0000_0000;  // KERNEL_VMA_OFFSET

pub spec const KERNEL_LMA: u64 = 0x20_0000;  // loongarch64.ld.template

/// Addresses used by bsp_boot.S, and what the firmware passes. Physical, except
/// the `_va` ones.
pub ghost struct BootSyms {
    pub start: u64,  // _start as loaded
    pub pc: u64,  // where the firmware jumps to
    pub efi_boot: u64,  // 1 if booted by UEFI
    pub cmdline: u64,  // command line
    pub systab: u64,  // EFI system table
    pub bss: u64,
    pub bss_len: nat,
    pub l4: u64,  // boot_l4pt
    pub refill: u64,  // _handle_tlb_refill - KERNEL_VMA_OFFSET
    pub stack_top: u64,  // boot_stack_top
    pub start_virt: u64,  // _start_virt - KERNEL_VMA_OFFSET
    pub cpu_local_va: u64,  // __cpu_local_start
    pub entry_va: u64,  // loongarch_boot
}

pub open spec fn boot_syms_ok(y: BootSyms) -> bool {
    &&& y.l4 % 4096 == 0 && y.l4 < 0x1_0000_0000_0000
    &&& y.refill % 4096 == 0 && y.refill < 0x1_0000_0000_0000
    &&& y.stack_top % 4096 == 0 && y.stack_top < 0x1_0000_0000_0000
    &&& y.start_virt < 0x1_0000_0000_0000
}

/// Instructions at the physical address `pc` can be fetched, and still can
/// after bsp_boot rewrites DMW0: direct mode, or an identity window in DMW1 or
/// DMW2. With only one in DMW0 the first csrwr would unmap the code.
pub open spec fn fetches_low(s: Cpu, pc: u64) -> bool {
    &&& pc >> 60 == 0
    &&& s.csr[CRMD] & 0x18 == 8 || s.csr[CRMD] & 0x18 == 0x10 && (window(s.csr[DMW1], pc, 0)
        || window(s.csr[DMW2], pc, 0))
}

/// The direct-mapped window `d` covers `va` at privilege level `plv`.
/// Bits 3:0 enable PLV0..PLV3, 5:4 are the memory type, 63:60 the segment.
pub open spec fn window(d: u64, va: u64, plv: u64) -> bool {
    (d >> plv) & 1 == 1 && d >> 60 == va >> 60
}

pub open spec fn mat(d: u64) -> u64 {
    (d >> 4) & 3
}

/// The kernel's address map outside page tables: 0x9000.. cached and 0x8000..
/// uncached, both for PLV0 only, and nothing else.
pub open spec fn windows_ok(s: Cpu) -> bool {
    &&& forall|va: u64, plv: u64|
        plv <= 3 ==> (#[trigger] window(s.csr[DMW0], va, plv) <==> plv == 0 && va >> 60 == 9)
    &&& forall|va: u64, plv: u64| plv <= 3 ==> !#[trigger] window(s.csr[DMW1], va, plv)
    &&& forall|va: u64, plv: u64|
        plv <= 3 ==> (#[trigger] window(s.csr[DMW2], va, plv) <==> plv == 0 && va >> 60 == 8)
    &&& forall|va: u64, plv: u64| plv <= 3 ==> !#[trigger] window(s.csr[DMW3], va, plv)
    &&& mat(s.csr[DMW0]) == 1  // coherent cached
    &&& mat(s.csr[DMW2]) == 0  // strongly-ordered uncached
}

pub open spec fn boot_csrs() -> ISet<int> {
    iset![
        DMW0, DMW1, DMW2, EUEN, STLBPS, TLBREHI, PWCL, PWCH, PGDL, PGDH, CRMD, PRMD, TLBRENTRY
    ]
}

/// The software page table, 4 levels of 512 entries. Bit 0 of a directory
/// entry says it is present; without it the lookup gives the zero PTE.
pub open spec fn pt_idx(va: u64, shift: u64) -> int {
    ((va >> shift) & 0x1ff) as int
}

pub open spec fn pt_dir(pm: Mem, base: u64, va: u64, shift: u64) -> Option<u64> {
    let e = rd64(pm, base + pt_idx(va, shift) * 8);
    if e & 1 == 0 { None } else { Some(e & !1u64) }
}

/// The last-level table that covers `va`.
pub open spec fn pt_table(pm: Mem, root: u64, va: u64) -> Option<u64> {
    match pt_dir(pm, root, va, 39) {
        None => None,
        Some(a) => match pt_dir(pm, a, va, 30) {
            None => None,
            Some(b) => pt_dir(pm, b, va, 21),
        },
    }
}

pub open spec fn pt_pte(pm: Mem, root: u64, va: u64) -> u64 {
    match pt_table(pm, root, va) {
        None => 0,
        Some(t) => rd64(pm, t + pt_idx(va, 12) * 8),
    }
}

/// The walk parameters bsp_boot sets: 9 index bits each at 12, 21, 30 and 39,
/// 8-byte entries, 4 KiB pages.
pub open spec fn walk_regs_ok(s: Cpu) -> bool {
    &&& s.csr[PWCL] == 0x13e4_d52c
    &&& s.csr[PWCH] == 0x267
    &&& s.csr[TLBREHI] & 0x3f == 12
}

// @site src/arch/loongarch/boot/mod.rs:22 level=derived name=bsp_boot
// 作用: 启动 CPU 的入口. 设好直接映射窗口, 关掉浮点单元, 设好页表遍历的参数, 把空的 boot_l4pt 设为根页表, 清空 TLB, 打开地址翻译, 设 TLB 重填入口, 切到高地址和启动栈, 撤掉临时的恒等窗口, 设 r21, 跳到 loongarch_boot. 文件里还有 TLB 重填处理程序 _handle_tlb_refill.
// 前提: 固件约定: PLV0, 中断关; a0 说明是否由 UEFI 启动, a1 是命令行的物理地址, a2 是 EFI 系统表的物理地址; PC 是 _start 的物理地址, 而且能取指 (fetches_low: 处于直接地址模式, 或者 DMW1, DMW2 之一是恒等窗口); 镜像装在链接地址 0x200000. boot_l4pt 全 0 (静态数据), .bss 已由加载器清零. 链接给出的 CPU-local 起始地址和重填入口就是 s.k.base 和 s.k.refill. DMW3 没有打开任何特权级. TLBRERA.IsTLBR = 0 (复位值).
// 前提 (TLB 重填): 页表遍历的参数是 bsp_boot 设的值; PGDL 和 PGDH 指向同一个根; 途中每一级页表都按 4 KiB 对齐并且可读 (walk_ok); 处于硬件进入重填时的状态 (TLBRERA.IsTLBR = 1, 直接地址模式).
// 保证: 到达 loongarch_boot 时 a0, a1, a2 不变, sp 是启动栈顶的高地址, 按 16 对齐, r21 是启动 CPU 的 CPU-local 基址, 所以 get_base 的前提从这时起成立; TLB 重填入口和页表遍历参数已设好 (refill_ready); 0x9000 窗口可缓存, 0x8000 窗口不可缓存, 两者只对 PLV0 有效, 没有别的窗口; 根页表里什么都没有映射; TLB 里没有有效的翻译; 分页已开, 不在 TLB 重填中, 中断关, 浮点关. 内存不变, boot_csrs 以外的 CSR 不变.
// 保证 (TLB 重填): 处理程序按 4 级页表查出缺失地址所在的一对页, 把两个页表项填进 TLB; 某一级目录不存在时填入 0, 之后的访问会触发普通缺页. 通用寄存器和内存全部不变 (bsp_boot_refill_ok).
// 注意: 恒等窗口若只在 DMW0 里, 第一条写 DMW0 的 csrwr 就会撤掉它, 下一条指令取不到. 汇编没有写出这个要求. 固件实际用哪种方式没有核实.
// 注意: a1 和 a2 指向的内容 (字符串以 0 结尾, 系统表格式正确) 是 loongarch_boot 用到的, 汇编不看, 这里只写出地址.
// 注意: 汇编没有写 DMW3. 固件若留下对 PLV3 有效的窗口, 用户程序就能绕过页表访问物理内存, 所以前提里要求它没有打开. 复位时 DMW 对各特权级都关闭 (手册 6.4), 所以只有固件会打开它. 固件的实际做法没有核实.
// 注意: 汇编也没有写 SAVE7, 而 trap_entry 要求它为 0. 按手册 6.4, SAVE 寄存器复位后的值不确定. save7_uninit 给出一个满足这里全部前提, 到达 Rust 时 SAVE7 却不为 0 的状态.
// 注意: CRMD 写成 0x10, DATF 和 DATM 为 0. 手册 7.4.1 要求, 用软件处理 TLB 重填时, 把 PG 置 1 的同时要把 DATF 和 DATM 设成 0b01. 所以这是一处缺陷, 应写 0xb0. 重填时硬件切到直接地址模式, 这两个字段决定取指和读页表的存储类型, 0 表示强序不可缓存, 可能看不到还在缓存里的页表项. 在真实硬件上的影响没有确认. 模型里没有缓存, 规约只如实写出 0x10.
// 注意: 重填处理程序只清掉目录项的第 0 位就当作物理地址用. 目录项还可能有别的标志位 (new_pt 可以设第 10, 11 位, boot_pt 用 AVAIL1 标记固件的页表). 手册 5.4.5 说 lddir 和 ldpte 忽略没有定义的位, 照此不会出错; QEMU 会保留这些位, 地址就错了. 现在根页表是空的, 正式页表的目录项不带标志, 所以不触发. 前提 walk_ok 按较严的要求写, 不许有别的标志位. 大页也不支持.
// 注意: 汇编不检查装载地址, 链接脚本的注释也写明还不支持别的地址, 所以装载地址和 .bss 清零都写成前提. RISC-V 的启动代码自己做这两件事.
// 注意: lddir, ldpte, tlbfill 的语义, DMW, PWCL, PWCH, TLBRELO 的字段是按我对手册的理解写的. 写 CSR 之后不需要屏障 (手册 7.3). 重填末尾的 ertn 用 TLBRERA 和 TLBRPRMD 返回, 没有建模.
// 注意: STLBPS 那一行的注释说是 "根页表大小", 实际是 STLB 的页大小.
/// _start, up to the jump to _start_virt.
pub open spec fn boot_phys_i(s: Cpu, y: BootSyms) -> Cpu {
    let t = csrwr(setx(s, T0, 0x9000_0000_0000_0011), T0, DMW0);
    let t = csrwr(setx(t, T0, 0x0000_0000_0000_0011), T0, DMW1);
    let t = csrwr(setx(t, T0, 0x8000_0000_0000_0001), T0, DMW2);
    let t = csrwr(setx(t, T0, 0x0), T0, EUEN);
    let t = csrwr(setx(t, T0, 0xc), T0, STLBPS);
    let t = csrwr(setx(t, T0, 0xc), T0, TLBREHI);
    let pwcl = 12u64 | 9u64 << 5 | 21u64 << 10 | 9u64 << 15 | 30u64 << 20 | 9u64 << 25;
    let t = csrwr(setx(t, T0, pwcl), T0, PWCL);
    let pwch = 39u64 | 9u64 << 6;
    let t = csrwr(setx(t, T0, pwch), T0, PWCH);
    let t = csrwr(setx(t, T0, y.l4), T0, PGDL);  // la.local $t0, boot_l4pt
    let t = csrwr(setx(t, T0, y.l4), T0, PGDH);
    let t = invtlb(t, 0, gx(t, 0), gx(t, 0));  // invtlb 0, $zero, $zero
    let t = csrwr(setx(t, T0, 0x10), T0, CRMD);
    let t = csrwr(setx(t, T0, 0x0), T0, PRMD);
    let t = csrwr(setx(t, T0, y.refill), T0, TLBRENTRY);
    let t = setx(t, T1, KOFF);  // li.d $t1, KERNEL_VMA_OFFSET
    let t = setx(t, SP, y.stack_top);  // la.local $sp, boot_stack_top
    let t = setx(t, SP, (t.x[SP] + t.x[T1]) as u64);  // add.d $sp, $sp, $t1
    let t = setx(t, T0, y.start_virt);
    setx(t, T0, (t.x[T0] + t.x[T1]) as u64)  // add.d $t0, $t0, $t1; jr $t0
}

/// Everything from _start to the jump to loongarch_boot.
pub open spec fn boot_code_i(s: Cpu, y: BootSyms) -> Cpu {
    let t = boot_phys_i(s, y);
    let t = csrwr(t, 0, DMW1);  // _start_virt: csrwr $zero, DMW1
    let t = setx(t, R21, y.cpu_local_va);  // la.local $r21, __cpu_local_start
    setx(t, T0, y.entry_va)  // la.local $t0, loongarch_boot; jr $t0
}

/// `tlb` is the TLB on arrival. Paging is on by then, so the hardware may have
/// cached what the root table gives, which is only the zero entry.
pub open spec fn bsp_boot_asm(s: Cpu, y: BootSyms, tlb: ISet<TlbEnt>, s2: Cpu) -> bool {
    let t = boot_code_i(s, y);
    &&& forall|e: TlbEnt| #[trigger] tlb.contains(e) ==> t.tlb.contains(e) || e.elo == 0
    &&& s2 == (Cpu { tlb: tlb, ..t })
}

/// `pm` is physical memory.
pub open spec fn bsp_boot_req(s: Cpu, pm: Mem, y: BootSyms) -> bool {
    &&& y.start == KERNEL_LMA && y.pc == y.start && fetches_low(s, y.pc)
    &&& s.x[A0] == y.efi_boot && s.x[A1] == y.cmdline && s.x[A2] == y.systab
    &&& y.cpu_local_va == s.k.base && y.refill == s.k.refill
    &&& forall|i: int| y.bss <= i < y.bss + y.bss_len ==> #[trigger] pm[i] == 0
    &&& forall|c: int| #[trigger] boot_csrs().contains(c) ==> legal(s, c)
    &&& legal(s, DMW3) && s.csr[DMW3] & 0xf == 0
    &&& not_refill(s)
    &&& plv0_irq_off(s)
    &&& boot_syms_ok(y)
    &&& forall|i: int| y.l4 <= i < y.l4 + 4096 ==> #[trigger] pm[i] == 0
}

pub open spec fn bsp_boot_ens(s: Cpu, pm: Mem, y: BootSyms, s2: Cpu) -> bool {
    &&& s2 == (Cpu { x: s2.x, csr: s2.csr, tlb: s2.tlb, ..s })
    &&& forall|e: TlbEnt| #[trigger] s2.tlb.contains(e) ==> e.elo == 0  // no valid translation
    &&& only_regs(s.x, s2.x, iset![SP, R21, T0, T1])
    &&& s2.x[A0] == y.efi_boot && s2.x[A1] == y.cmdline && s2.x[A2] == y.systab
    &&& s2.x[SP] == y.stack_top + KOFF && s2.x[SP] % 16 == 0
    &&& s2.x[R21] == y.cpu_local_va && get_base_req(s2)
    &&& s2.x[T0] == y.entry_va  // the next pc
    &&& windows_ok(s2) && no_user_window(s2)
    &&& s2.csr[PGDL] == y.l4 && s2.csr[PGDH] == y.l4
    &&& forall|va: u64| #[trigger] pt_pte(pm, y.l4, va) == 0
    &&& walk_regs_ok(s2)
    &&& s2.csr[TLBRENTRY] == y.refill && refill_ready(s2)
    &&& s2.csr[STLBPS] == 12
    &&& s2.csr[CRMD] == 0x10  // PG = 1, DA = 0, PLV0, IE = 0, DATF = DATM = 0
    &&& paging_on(s2) && not_refill(s2)
    &&& s2.csr[PRMD] == 0
    &&& s2.csr[EUEN] == 0
    &&& s2.csr.dom() == s.csr.dom()
    &&& forall|c: int| !boot_csrs().contains(c) ==> #[trigger] s2.csr[c] == s.csr[c]
}

pub proof fn boot_windows_ok(s2: Cpu)
    requires
        legal(s2, DMW0) && legal(s2, DMW1) && legal(s2, DMW2) && legal(s2, DMW3),
        s2.csr[DMW0] == 0x9000_0000_0000_0011,
        s2.csr[DMW1] == 0,
        s2.csr[DMW2] == 0x8000_0000_0000_0001,
        s2.csr[DMW3] & 0xf == 0,
    ensures
        windows_ok(s2) && no_user_window(s2),
{
    let d3 = s2.csr[DMW3];
    assert(d3 & 0xf == 0 ==> d3 & 8 == 0) by (bit_vector);
    assert(0x9000_0000_0000_0011u64 & 8 == 0 && 0x8000_0000_0000_0001u64 & 8 == 0 && 0u64 & 8 == 0)
        by (bit_vector);
    assert forall|va: u64, plv: u64| plv <= 3 implies (#[trigger] window(s2.csr[DMW0], va, plv)
        <==> plv == 0 && va >> 60 == 9) by {
        assert(plv <= 3 ==> ((0x9000_0000_0000_0011u64 >> plv) & 1 == 1 <==> plv == 0))
            by (bit_vector);
        assert(0x9000_0000_0000_0011u64 >> 60 == 9) by (bit_vector);
    }
    assert forall|va: u64, plv: u64| plv <= 3 implies !#[trigger] window(s2.csr[DMW1], va, plv) by {
        assert((0u64 >> plv) & 1 == 0) by (bit_vector);
    }
    assert forall|va: u64, plv: u64| plv <= 3 implies (#[trigger] window(s2.csr[DMW2], va, plv)
        <==> plv == 0 && va >> 60 == 8) by {
        assert(plv <= 3 ==> ((0x8000_0000_0000_0001u64 >> plv) & 1 == 1 <==> plv == 0))
            by (bit_vector);
        assert(0x8000_0000_0000_0001u64 >> 60 == 8) by (bit_vector);
    }
    assert forall|va: u64, plv: u64| plv <= 3 implies !#[trigger] window(s2.csr[DMW3], va, plv) by {
        assert(plv <= 3 && d3 & 0xf == 0 ==> (d3 >> plv) & 1 == 0) by (bit_vector);
    }
    assert((0x9000_0000_0000_0011u64 >> 4) & 3 == 1) by (bit_vector);
    assert((0x8000_0000_0000_0001u64 >> 4) & 3 == 0) by (bit_vector);
}

pub proof fn bsp_boot_ok(s: Cpu, pm: Mem, y: BootSyms, tlb: ISet<TlbEnt>, s2: Cpu)
    requires
        bsp_boot_req(s, pm, y),
        bsp_boot_asm(s, y, tlb, s2),
    ensures
        bsp_boot_ens(s, pm, y, s2),
        boot_phys_i(s, y).x[T0] == y.start_virt + KOFF,  // jumps to _start_virt, high address
        // the code stays mapped after the first CSR write
        fetches_low(csrwr(setx(s, T0, 0x9000_0000_0000_0011), T0, DMW0), y.pc),
        // from the second write on the PC is physical, and this window keeps it mapped
        forall|pa: u64|
            pa >> 60 == 0 ==> #[trigger] window(boot_phys_i(s, y).csr[DMW1], pa, 0),
{
    assert(boot_code_i(s, y).tlb =~= ISet::empty());
    let b = boot_csrs();
    assert(b.contains(DMW0) && b.contains(DMW1) && b.contains(DMW2) && b.contains(EUEN)
        && b.contains(STLBPS) && b.contains(TLBREHI) && b.contains(PWCL) && b.contains(PWCH)
        && b.contains(PGDL) && b.contains(PGDH) && b.contains(CRMD) && b.contains(PRMD)
        && b.contains(TLBRENTRY));
    assert(s2.csr.dom() =~= s.csr.dom());
    assert(12u64 | 9u64 << 5 | 21u64 << 10 | 9u64 << 15 | 30u64 << 20 | 9u64 << 25 == 0x13e4_d52c)
        by (bit_vector);
    assert(39u64 | 9u64 << 6 == 0x267) by (bit_vector);
    assert(0xcu64 & 0x3f == 12 && 0x10u64 & 0x18 == 0x10) by (bit_vector);
    boot_windows_ok(s2);
    assert((0x11u64 >> 0) & 1 == 1 && 0x11u64 >> 60 == 0) by (bit_vector);
    assert forall|va: u64| #[trigger] pt_pte(pm, y.l4, va) == 0 by {
        let i = pt_idx(va, 39);
        assert((va >> 39) & 0x1ff <= 0x1ff) by (bit_vector);
        zero_word(pm, y.l4 + i * 8);
        assert(0u64 & 1 == 0) by (bit_vector);
    }
}

pub proof fn zero_word(m: Mem, a: int)
    requires
        forall|i: int| a <= i < a + 8 ==> #[trigger] m[i] == 0,
    ensures
        rd64(m, a) == 0,
{
    reveal_with_fuel(rd, 9);
}

/// Through the 0x9000.. window, `pa + KERNEL_VMA_OFFSET` means `pa`.
pub proof fn linear_map(pa: u64)
    requires
        pa < 0x1_0000_0000_0000,
    ensures
        ((pa + KOFF) as u64) >> 60 == 9,
        ((pa + KOFF) as u64) & 0xffff_ffff_ffff == pa,
{
    let va = (pa + KOFF) as u64;
    assert(pa < 0x1_0000_0000_0000 && va == add(pa, 0x9000_0000_0000_0000) ==> va >> 60 == 9 && va
        & 0xffff_ffff_ffff == pa) by (bit_vector);
}

pub open spec fn boot_syms0() -> BootSyms {
    BootSyms {
        start: 0x20_0000,
        pc: 0x20_0000,
        efi_boot: 0,
        cmdline: 0,
        systab: 0,
        bss: 0x90_0000,
        bss_len: 0x1000,
        l4: 0x20_1000,
        refill: 0x24_4000,
        stack_top: 0x24_2000,
        start_virt: 0x24_3000,
        cpu_local_va: 0x9000_0000_0080_0000,
        entry_va: 0x9000_0000_0030_0000,
    }
}

/// As the firmware may leave it: direct address mode.
pub open spec fn boot_cpu0() -> Cpu {
    let (z, y) = (cpu0(), boot_syms0());
    Cpu { csr: z.csr.insert(CRMD, 8), k: Env { base: y.cpu_local_va, refill: y.refill, ..z.k }, ..z }
}

pub proof fn boot_cpu0_ok()
    ensures
        fetches_low(boot_cpu0(), 0x20_0000),
        plv0_irq_off(boot_cpu0()),
{
    assert(0x20_0000u64 >> 60 == 0 && 8u64 & 0x18 == 8 && 8u64 & 7 == 0) by (bit_vector);
}

pub proof fn bsp_boot_sat() -> (r: (Cpu, Mem, BootSyms))
    ensures
        bsp_boot_req(r.0, r.1, r.2),
{
    assert(0u64 & 0xf == 0 && 0u64 & 7 == 0 && 0u64 & 1 == 0) by (bit_vector);
    boot_cpu0_ok();
    (boot_cpu0(), cpu0().mem, boot_syms0())
}

/// Counterexample: nothing in the boot code establishes SAVE7 == 0, which
/// trap_entry relies on to recognise a trap from the kernel.
pub proof fn save7_uninit() -> (r: (Cpu, Mem, BootSyms, Cpu))
    ensures
        bsp_boot_req(r.0, r.1, r.2),
        bsp_boot_asm(r.0, r.2, ISet::empty(), r.3),
        r.3.csr[SAVE7] != 0,
        // whatever else is set up later, a kernel trap with this SAVE7 goes wrong
        forall|t: Cpu| t.csr[SAVE7] == r.3.csr[SAVE7] ==> !#[trigger] trap_from_kernel_req(t),
{
    let s = csrw(boot_cpu0(), SAVE7, 0x1234);
    boot_cpu0_ok();
    assert(0u64 & 0xf == 0 && 0u64 & 7 == 0 && 0u64 & 1 == 0) by (bit_vector);
    let t = boot_code_i(s, boot_syms0());
    assert(t.tlb =~= ISet::empty());
    (s, s.mem, boot_syms0(), Cpu { tlb: ISet::empty(), ..t })
}

// ---- the TLB refill handler ----

/// First VA bit and number of index bits of directory level 1, 2 or 3.
pub open spec fn dir_field_i(s: Cpu, level: int) -> (u64, u64) {
    let (l, h) = (s.csr[PWCL], s.csr[PWCH]);
    if level == 1 {
        ((l >> 10) & 0x1f, (l >> 15) & 0x1f)
    } else if level == 2 {
        ((l >> 20) & 0x1f, (l >> 25) & 0x1f)
    } else {
        (h & 0x3f, (h >> 6) & 0x3f)
    }
}

pub open spec fn low_mask(w: u64) -> u64 {
    ((1u64 << w) - 1) as u64
}

/// `lddir rd, rj, level` when bit 6 of `base` is 0 (not a huge page): the
/// entry of the table at `base` for the faulting address.
pub open spec fn lddir_i(s: Cpu, pm: Mem, base: u64, level: int) -> u64 {
    let (b, w) = dir_field_i(s, level);
    rd64(pm, base + ((s.csr[TLBRBADV] >> b) & low_mask(w)) * 8)
}

/// Bits a PTE keeps in TLBRELO: V, D, PLV, MAT, G; the frame; NR, NX, RPLV.
pub open spec fn elo(pte: u64) -> u64 {
    pte & 0xe000_ffff_ffff_f07f
}

/// `ldpte rj, seq` when bit 6 of `base` is 0: the even (0) or odd (1) PTE.
pub open spec fn ldpte_i(s: Cpu, pm: Mem, base: u64, seq: int) -> u64 {
    let (b, w) = (s.csr[PWCL] & 0x1f, (s.csr[PWCL] >> 5) & 0x1f);
    let pair = (s.csr[TLBRBADV] >> ((b + 1) as u64)) & low_mask((w - 1) as u64);
    elo(rd64(pm, base + pair * 16 + seq * 8))
}

/// csrrd rd, PGD: selected by the top bit of the faulting address.
pub open spec fn pgd(s: Cpu) -> u64 {
    if (s.csr[TLBRBADV] >> 47) & 1 == 0 { s.csr[PGDL] } else { s.csr[PGDH] }
}

/// One level of the walk. It ends with $t1 == 0 if the handler branched to
/// _invalid_pte, else with $t1 == 1.
pub open spec fn refill_level_i(s: Cpu, pm: Mem, level: int) -> Cpu {
    let t = setx(s, T0, lddir_i(s, pm, s.x[T0], level));  // lddir $t0, $t0, level
    let t = setx(t, T1, t.x[T0] & 0x1);  // andi $t1, $t0, 0x1
    if t.x[T1] == 0 {  // beqz $t1, _invalid_pte
        t
    } else {
        let t = setx(t, T1, 0x1);  // li.d $t1, 0x1
        setx(t, T0, t.x[T0] & !t.x[T1])  // andn $t0, $t0, $t1
    }
}

/// The entries `tlbfill` writes, from TLBREHI, TLBRELO0/1 and ASID.
pub open spec fn fill_ent(s: Cpu, odd: bool) -> TlbEnt {
    let (e0, e1) = (s.csr[TLBRELO0], s.csr[TLBRELO1]);
    TlbEnt {
        g: e0 & 0x40 != 0 && e1 & 0x40 != 0,
        asid: s.csr[ASID] & 0x3ff,
        vpn: ((s.csr[TLBREHI] >> 13) & 0x7_ffff_ffff) * 2 + if odd { 1int } else { 0int },
        elo: if odd { e1 } else { e0 },
    }
}

/// `kept` is what the hardware did not evict.
pub open spec fn bsp_boot_refill_asm(s: Cpu, pm: Mem, kept: ISet<TlbEnt>, s2: Cpu) -> bool {
    let t = csrwr(s, T0, TLBRSAVE);
    let t = csrwr(t, T1, SAVE0);
    let t = setx(t, T0, pgd(t));  // csrrd $t0, PGD
    let a = refill_level_i(t, pm, 3);
    let b = refill_level_i(a, pm, 2);
    let c = refill_level_i(b, pm, 1);
    let e = if a.x[T1] == 0 { a } else if b.x[T1] == 0 { b } else { c };
    let e = if e.x[T1] == 0 {
        csrwr(csrwr(e, 0, TLBRELO0), 0, TLBRELO1)  // _invalid_pte
    } else {
        let e = csrw(e, TLBRELO0, ldpte_i(e, pm, e.x[T0], 0));  // ldpte $t0, 0
        csrw(e, TLBRELO1, ldpte_i(e, pm, e.x[T0], 1))  // ldpte $t0, 1
    };
    let e = Cpu { tlb: kept.insert(fill_ent(e, false)).insert(fill_ent(e, true)), ..e };  // tlbfill
    let e = csrrd(e, T0, TLBRSAVE);
    &&& kept.subset_of(s.tlb)
    &&& s2 == csrrd(e, T1, SAVE0)  // ertn follows
}

pub open spec fn table_ok(pm: Mem, t: u64) -> bool {
    t % 4096 == 0 && t < 0x1_0000_0000_0000 && owns(pm, t as int, 4096)
}

/// Every table on the way to `va` is an aligned table we own. In particular a
/// directory entry has no flag but bit 0.
pub open spec fn walk_ok(pm: Mem, root: u64, va: u64) -> bool {
    &&& table_ok(pm, root)
    &&& pt_dir(pm, root, va, 39) matches Some(a) ==> {
        &&& table_ok(pm, a)
        &&& pt_dir(pm, a, va, 30) matches Some(b) ==> {
            &&& table_ok(pm, b)
            &&& pt_dir(pm, b, va, 21) matches Some(c) ==> table_ok(pm, c)
        }
    }
}

/// A refill exception for `va`, with `root` as the root of both halves.
pub open spec fn bsp_boot_refill_req(s: Cpu, pm: Mem, root: u64, va: u64) -> bool {
    &&& legal(s, TLBRERA) && s.csr[TLBRERA] & 1 == 1  // set by the hardware
    &&& legal(s, CRMD) && s.csr[CRMD] & 0x1f == 8  // PLV0, IE = 0, DA = 1, PG = 0
    &&& walk_regs_ok(s)
    &&& legal(s, TLBRSAVE) && legal(s, SAVE0) && legal(s, TLBRELO0) && legal(s, TLBRELO1)
    &&& s.csr[PGDL] == root && s.csr[PGDH] == root
    &&& s.csr[TLBRBADV] == va
    &&& (s.csr[TLBREHI] >> 13) & 0x7_ffff_ffff == (va >> 13) & 0x7_ffff_ffff  // set by the hardware
    &&& walk_ok(pm, root, va)
}

/// The page that shares a TLB entry with that of `va`.
pub open spec fn buddy(va: u64) -> u64 {
    va ^ 0x1000
}

/// The translation of `va` as the page table has it, V bit included.
/// `asid` is CSR.ASID.
pub open spec fn pt_ent(asid: u64, pm: Mem, root: u64, va: u64) -> TlbEnt {
    TlbEnt {
        g: pt_pte(pm, root, va) & 0x40 != 0 && pt_pte(pm, root, buddy(va)) & 0x40 != 0,
        asid: asid & 0x3ff,
        vpn: vpn_of(va),
        elo: elo(pt_pte(pm, root, va)),
    }
}

pub open spec fn bsp_boot_refill_ens(s: Cpu, pm: Mem, root: u64, va: u64, s2: Cpu) -> bool {
    let asid = s.csr[ASID];
    let (e, o) = (pt_ent(asid, pm, root, va), pt_ent(asid, pm, root, buddy(va)));
    &&& s2 == (Cpu { x: s2.x, csr: s2.csr, tlb: s2.tlb, ..s })
    &&& only_regs(s.x, s2.x, iset![])  // no register is lost
    &&& same_csr(s, s2)
    &&& s2.tlb.contains(e) && s2.tlb.contains(o)
    &&& forall|i: TlbEnt| #[trigger] s2.tlb.contains(i) ==> s.tlb.contains(i) || i == e || i == o
}

/// The fields bsp_boot programs, and the resulting index of each level.
pub proof fn walk_fields(s: Cpu)
    requires
        walk_regs_ok(s),
    ensures
        dir_field_i(s, 3) == (39u64, 9u64),
        dir_field_i(s, 2) == (30u64, 9u64),
        dir_field_i(s, 1) == (21u64, 9u64),
        s.csr[PWCL] & 0x1f == 12,
        (s.csr[PWCL] >> 5) & 0x1f == 9,
        low_mask(9) == 0x1ff,
        low_mask(8) == 0xff,
{
    assert((0x13e4_d52cu64 >> 10) & 0x1f == 21 && (0x13e4_d52cu64 >> 15) & 0x1f == 9) by (bit_vector);
    assert((0x13e4_d52cu64 >> 20) & 0x1f == 30 && (0x13e4_d52cu64 >> 25) & 0x1f == 9) by (bit_vector);
    assert(0x267u64 & 0x3f == 39 && (0x267u64 >> 6) & 0x3f == 9) by (bit_vector);
    assert(0x13e4_d52cu64 & 0x1f == 12 && (0x13e4_d52cu64 >> 5) & 0x1f == 9) by (bit_vector);
    assert(1u64 << 9 == 0x200 && 1u64 << 8 == 0x100) by (bit_vector);
}

/// One transcribed level is one level of the page table.
pub proof fn refill_level_ok(s: Cpu, pm: Mem, level: int, shift: u64)
    requires
        walk_regs_ok(s),
        level == 3 && shift == 39 || level == 2 && shift == 30 || level == 1 && shift == 21,
    ensures
        ({
            let r = refill_level_i(s, pm, level);
            &&& r == (Cpu { x: r.x, ..s })
            &&& only_regs(s.x, r.x, iset![T0, T1])
            &&& match pt_dir(pm, s.x[T0], s.csr[TLBRBADV], shift) {
                None => r.x[T1] == 0,
                Some(t) => r.x[T1] == 1 && r.x[T0] == t,
            }
        }),
{
    walk_fields(s);
}

/// The pair index and the page number, split into pair and half.
pub proof fn halves(va: u64)
    ensures
        ({
            let b = buddy(va);
            let pair = (va >> 13) & 0xff;
            let vppn = (va >> 13) & 0x7_ffff_ffff;
            let odd = (va >> 12) & 1;
            &&& odd == 0 || odd == 1
            &&& pt_idx(va, 12) == pair * 2 + odd
            &&& pt_idx(b, 12) == pair * 2 + (1 - odd)
            &&& vpn_of(va) == vppn * 2 + odd
            &&& vpn_of(b) == vppn * 2 + (1 - odd)
            &&& pt_idx(b, 39) == pt_idx(va, 39)
            &&& pt_idx(b, 30) == pt_idx(va, 30)
            &&& pt_idx(b, 21) == pt_idx(va, 21)
            &&& buddy(b) == va
        }),
{
    let b = va ^ 0x1000;
    let odd = (va >> 12) & 1;
    assert(odd == (va >> 12) & 1 ==> odd == 0 || odd == 1) by (bit_vector);
    assert((va >> 13) & 0xff <= 0xff && (va >> 13) & 0x7_ffff_ffff <= 0x7_ffff_ffff) by (bit_vector);
    assert((va >> 12) & 0x1ff == add(mul((va >> 13) & 0xff, 2), (va >> 12) & 1)) by (bit_vector);
    assert(b == va ^ 0x1000 ==> (b >> 12) & 0x1ff == add(
        mul((va >> 13) & 0xff, 2),
        sub(1, (va >> 12) & 1),
    )) by (bit_vector);
    assert((va >> 12) & 0xf_ffff_ffff == add(mul((va >> 13) & 0x7_ffff_ffff, 2), (va >> 12) & 1))
        by (bit_vector);
    assert(b == va ^ 0x1000 ==> (b >> 12) & 0xf_ffff_ffff == add(
        mul((va >> 13) & 0x7_ffff_ffff, 2),
        sub(1, (va >> 12) & 1),
    )) by (bit_vector);
    assert(b == va ^ 0x1000 ==> (b >> 39) & 0x1ff == (va >> 39) & 0x1ff && (b >> 30) & 0x1ff == (va
        >> 30) & 0x1ff && (b >> 21) & 0x1ff == (va >> 21) & 0x1ff && b ^ 0x1000 == va)
        by (bit_vector);
}

pub proof fn bsp_boot_refill_ok(s: Cpu, pm: Mem, root: u64, va: u64, kept: ISet<TlbEnt>, s2: Cpu)
    requires
        bsp_boot_refill_req(s, pm, root, va),
        bsp_boot_refill_asm(s, pm, kept, s2),
    ensures
        bsp_boot_refill_ens(s, pm, root, va, s2),
{
    let t = csrwr(csrwr(s, T0, TLBRSAVE), T1, SAVE0);
    let t = setx(t, T0, pgd(t));
    assert(t.x[T0] == root);
    let a = refill_level_i(t, pm, 3);
    let b = refill_level_i(a, pm, 2);
    let c = refill_level_i(b, pm, 1);
    refill_level_ok(t, pm, 3, 39);
    refill_level_ok(a, pm, 2, 30);
    refill_level_ok(b, pm, 1, 21);
    walk_fields(t);
    halves(va);
    let bd = buddy(va);
    let odd = (va >> 12) & 1;
    assert(pt_table(pm, root, bd) == pt_table(pm, root, va));
    let (p, q) = (pt_pte(pm, root, va), pt_pte(pm, root, bd));
    let (e0, e1) = if odd == 0 { (elo(p), elo(q)) } else { (elo(q), elo(p)) };
    assert(0u64 & 0xe000_ffff_ffff_f07f == 0) by (bit_vector);
    assert(s2.csr[TLBRELO0] == e0 && s2.csr[TLBRELO1] == e1);
    assert((p & 0xe000_ffff_ffff_f07f) & 0x40 == p & 0x40) by (bit_vector);
    assert((q & 0xe000_ffff_ffff_f07f) & 0x40 == q & 0x40) by (bit_vector);
    let (f0, f1) = (fill_ent(s2, false), fill_ent(s2, true));
    assert(s2.tlb == kept.insert(f0).insert(f1));
    if odd == 0 {
        assert(f0 == pt_ent(s.csr[ASID], pm, root, va) && f1 == pt_ent(s.csr[ASID], pm, root, bd));
    } else {
        assert(f1 == pt_ent(s.csr[ASID], pm, root, va) && f0 == pt_ent(s.csr[ASID], pm, root, bd));
    }
    assert(s2.csr.dom() =~= s.csr.dom());
}

/// A refill adds only what `walkable` has, which is what `settled` assumes.
pub proof fn refill_walkable(s: Cpu, mem: Mem, va: u64, s2: Cpu)
    requires
        bsp_boot_refill_ens(s, phys(mem), root_of(s.csr, va), va, s2),
    ensures
        forall|e: TlbEnt| #[trigger]
            s2.tlb.contains(e) ==> s.tlb.contains(e) || walkable(s.csr, mem).contains(e),
{
    let b = buddy(va);
    assert((va ^ 0x1000) >> 47 == va >> 47) by (bit_vector);
    let (pm, asid) = (phys(mem), s.csr[ASID]);
    let (e, o) = (pt_ent(asid, pm, root_of(s.csr, va), va), pt_ent(asid, pm, root_of(s.csr, b), b));
    assert(walkable(s.csr, mem).contains(e) && walkable(s.csr, mem).contains(o));
}

/// A refill on the boot page table: the precondition holds and the PTE is 0,
/// so the access that follows page-faults instead of refilling forever.
pub proof fn bsp_boot_refill_sat() -> (r: (Cpu, Mem))
    ensures
        bsp_boot_refill_req(r.0, r.1, 0x20_1000, 0x1234_5000),
        pt_pte(r.1, 0x20_1000, 0x1234_5000) == 0,
{
    let z = cpu0();
    let va = 0x1234_5000u64;
    let ehi = 0x1234_400cu64;
    let s = Cpu {
        csr: z.csr.insert(PWCL, 0x13e4_d52c).insert(PWCH, 0x267).insert(TLBREHI, ehi).insert(
            PGDL,
            0x20_1000,
        ).insert(PGDH, 0x20_1000).insert(TLBRBADV, va).insert(TLBRERA, 1).insert(CRMD, 8),
        ..z
    };
    assert(0x1234_400cu64 & 0x3f == 12 && 1u64 & 1 == 1 && 8u64 & 0x1f == 8) by (bit_vector);
    assert((0x1234_400cu64 >> 13) & 0x7_ffff_ffff == (0x1234_5000u64 >> 13) & 0x7_ffff_ffff)
        by (bit_vector);
    zero_word(z.mem, 0x20_1000 + pt_idx(va, 39) * 8);
    assert(0u64 & 1 == 0) by (bit_vector);
    (s, z.mem)
}

} // verus!
