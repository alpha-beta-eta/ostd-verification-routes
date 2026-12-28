// SPDX-License-Identifier: MPL-2.0
//! RISC-V `run_user`, specified on Rust's own state: the context is a Rust value
//! behind `&mut`, and the token keeps only what the compiler never touches.
//! `run_user_sound` derives this contract from the machine-level one.
use vstd::prelude::*;

use crate::common::*;
use crate::riscv::*;

verus! {

global size_of usize == 8;

/// ostd/src/arch/riscv/cpu/context.rs `GeneralRegs`.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct GeneralRegs {
    pub zero: usize, pub ra: usize, pub sp: usize, pub gp: usize,
    pub tp: usize, pub t0: usize, pub t1: usize, pub t2: usize,
    pub s0: usize, pub s1: usize, pub a0: usize, pub a1: usize,
    pub a2: usize, pub a3: usize, pub a4: usize, pub a5: usize,
    pub a6: usize, pub a7: usize, pub s2: usize, pub s3: usize,
    pub s4: usize, pub s5: usize, pub s6: usize, pub s7: usize,
    pub s8: usize, pub s9: usize, pub s10: usize, pub s11: usize,
    pub t3: usize, pub t4: usize, pub t5: usize, pub t6: usize,
}

/// ostd/src/arch/riscv/trap/trap.rs `RawUserContext`.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct RawUserContext {
    pub general: GeneralRegs,
    pub sstatus: usize,
    pub sepc: usize,
}

// ---- the part of a hart that Rust code cannot change behind our back ----

/// No general registers (the compiler moves sp and reuses the others) and no
/// memory (Rust's own references and `PointsTo` describe it). gp stays: the
/// compiler reserves it.
pub ghost struct KHart {
    pub csr: IMap<int, u64>,
    pub f: IMap<int, nat>,
    pub fcsr: u64,
    pub gp: u64,
    pub k: Env,
}

pub type KTok = Token<KHart>;

pub open spec fn view_of(s: Hart) -> KHart {
    KHart { csr: s.csr, f: s.f, fcsr: s.fcsr, gp: s.x[GP], k: s.k }
}

/// Lets the predicates of riscv.rs that read only `csr`, `f`, `fcsr` and `k` be reused.
pub open spec fn up(c: KHart) -> Hart {
    Hart { csr: c.csr, f: c.f, fcsr: c.fcsr, k: c.k, ..hart0() }
}

// ---- layout ----

/// The 34 words of a context in `repr(C)` order.
pub open spec fn words(v: RawUserContext) -> Seq<usize> {
    let g = v.general;
    seq![
        g.zero, g.ra, g.sp, g.gp, g.tp, g.t0, g.t1, g.t2,
        g.s0, g.s1, g.a0, g.a1, g.a2, g.a3, g.a4, g.a5,
        g.a6, g.a7, g.s2, g.s3, g.s4, g.s5, g.s6, g.s7,
        g.s8, g.s9, g.s10, g.s11, g.t3, g.t4, g.t5, g.t6,
        v.sstatus, v.sepc,
    ]
}

/// The bytes at `p` are the Rust value `v`.
pub open spec fn holds_ctx(m: Mem, p: int, v: RawUserContext) -> bool {
    forall|i: int| 0 <= i < 34 ==> rd64(m, p + i * 8) == #[trigger] words(v)[i] as u64
}

pub open spec fn ctx_of(m: Mem, p: int) -> RawUserContext {
    let w = |i: int| rd64(m, p + i * 8) as usize;
    RawUserContext {
        general: GeneralRegs {
            zero: w(0), ra: w(1), sp: w(2), gp: w(3), tp: w(4), t0: w(5), t1: w(6), t2: w(7),
            s0: w(8), s1: w(9), a0: w(10), a1: w(11), a2: w(12), a3: w(13), a4: w(14), a5: w(15),
            a6: w(16), a7: w(17), s2: w(18), s3: w(19), s4: w(20), s5: w(21), s6: w(22), s7: w(23),
            s8: w(24), s9: w(25), s10: w(26), s11: w(27), t3: w(28), t4: w(29), t5: w(30), t6: w(31),
        },
        sstatus: w(32),
        sepc: w(33),
    }
}

pub proof fn ctx_of_ok(m: Mem, p: int)
    ensures
        holds_ctx(m, p, ctx_of(m, p)),
{
}

// ---- the contract Rust callers see ----

pub open spec fn rust_req(c: KHart, v: RawUserContext) -> bool {
    &&& legal(up(c), SSTATUS) && legal(up(c), SEPC) && legal(up(c), SSCRATCH)
    &&& traps_ready(up(c))
    &&& irq_off(up(c))
    &&& spv_off(up(c))
    &&& c.csr[SATP] >> 60 != 0
    &&& v.sstatus as u64 & SPP == 0
    &&& v.sstatus as u64 & SIE == 0
}

/// `v2` is what the user left in its registers. Nothing is said about
/// `v2.general.zero`: run_user keeps the kernel's sp there.
pub open spec fn rust_ens(c: KHart, c2: KHart, v2: RawUserContext) -> bool {
    &&& c2.csr.dom() == c.csr.dom()
    &&& c2.k == c.k && c2.gp == c.gp
    &&& c2.csr[STVEC] == c.csr[STVEC] && c2.csr[SATP] == c.csr[SATP]
    &&& c2.csr[SSCRATCH] == 0
    &&& irq_off(up(c2)) && spv_off(up(c2))
    &&& c2.csr[SSTATUS] & (FS | SUM) == 0
    &&& fpu_wf(up(c2))
    &&& c2.csr[SEPC] == v2.sepc as u64
    &&& v2.sstatus as u64 & SPP == 0
    &&& v2.sstatus as u64 & SIE == 0
}

// ---- from the machine to the contract ----

/// What the compiler and the stack provide at `call run_user` with `regs` at
/// `p`. Not provable in Verus: it is the C ABI, the layout of `v`, and enough
/// stack. The sp is the one at the call, whatever it was before.
pub open spec fn call_site(s: Hart, p: u64, v: RawUserContext) -> bool {
    let sp = s.x[SP];
    &&& s.x[A0] == p
    &&& p != 0 && p % 8 == 0
    &&& sp % 8 == 0 && sp >= KSAVE
    &&& owns(s.mem, sp - KSAVE, KSAVE)
    &&& owns(s.mem, p as int, FRAME_SIZE)
    &&& p + FRAME_SIZE <= sp - KSAVE || sp <= p
    &&& holds_ctx(s.mem, p as int, v)
}

/// Every machine execution from a call site meets the Rust contract, returns as
/// the ABI demands, and leaves all memory but the context and the area below sp.
pub proof fn run_user_sound(s: Hart, p: u64, v: RawUserContext, u: Hart, t: Hart, s2: Hart) -> (v2: RawUserContext)
    requires
        rust_req(view_of(s), v),
        call_site(s, p, v),
        run_user_asm(s, u),
        user_ran(u, t),
        trap_from_user_asm(t, s2),
    ensures
        holds_ctx(s2.mem, p as int, v2),
        rust_ens(view_of(s), view_of(s2), v2),
        // the ABI, except tp, which the kernel does not use
        forall|r: int| callee_saved(r) && r != 4 ==> #[trigger] s2.x[r] == s.x[r],
        s2.x[RA] == s.x[RA],
        s2.mem.dom() == s.mem.dom(),
        forall|i: int|
            !(s.x[SP] - KSAVE <= i < s.x[SP]) && !(p <= i < p + FRAME_SIZE) ==> #[trigger] s2.mem[i]
                == s.mem[i],
{
    assert(words(v)[32] == v.sstatus);
    assert(rd64(s.mem, p + 32 * 8) == v.sstatus as u64);
    assert(run_user_req(s, p));
    trap_ok(s, u, t, s2);
    let v2 = ctx_of(s2.mem, p as int);
    ctx_of_ok(s2.mem, p as int);
    assert(words(v2)[32] == v2.sstatus && words(v2)[33] == v2.sepc);
    assert(rd64(s2.mem, p + 32 * 8) == v2.sstatus as u64);
    assert(rd64(s2.mem, p + 33 * 8) == v2.sepc as u64);
    let l = kstack_slots();
    assert forall|r: int| callee_saved(r) && r != 4 implies #[trigger] s2.x[r] == s.x[r] by {
        if r != SP {
            let i = if r == GP { 13int } else if r <= 9 { r - 8 } else { r - 16 };
            assert(l[i].0 == r);
        }
    }
    assert(l[12].0 == RA);
    assert(l[13].0 == GP);
    v2
}

/// The hypotheses of `run_user_sound` can hold together.
pub proof fn call_site_sat() -> (r: (Hart, RawUserContext))
    ensures
        rust_req(view_of(r.0), r.1),
        call_site(r.0, 0x1000, r.1),
{
    let s = Hart { x: hart0().x.insert(A0, 0x1000).insert(SP, 0x9000), ..witness_hart() };
    witness_ok();
    let v = ctx_of(s.mem, 0x1000);
    ctx_of_ok(s.mem, 0x1000);
    assert(words(v)[32] == v.sstatus);
    (s, v)
}

pub open spec fn witness_hart() -> Hart {
    Hart { csr: hart0().csr.insert(SATP, 0x8000_0000_0000_0000), ..hart0() }
}

proof fn witness_ok()
    ensures
        rd64(witness_hart().mem, 0x1000int + 32 * 8) == 0,
        0x8000_0000_0000_0000u64 >> 60 != 0,
        0u64 & SPP == 0 && 0u64 & SIE == 0 && 0u64 & SPV == 0,
{
    reveal_with_fuel(rd, 9);
    assert(0x8000_0000_0000_0000u64 >> 60 != 0) by (bit_vector);
    assert(0u64 & 0x100 == 0 && 0u64 & 0x2 == 0 && 0u64 & 0x80 == 0) by (bit_vector);
}

/// The trusted stub. Its contract is the conclusion of `run_user_sound`.
#[verifier::external_body]
pub unsafe fn run_user_rs(regs: &mut RawUserContext, Tracked(h): Tracked<&mut KTok>)
    requires
        rust_req(old(h)@, *old(regs)),
    ensures
        rust_ens(old(h)@, final(h)@, *final(regs)),
{
    unimplemented!()
}

// ---- callers ----

impl RawUserContext {
    /// trap.rs `RawUserContext::run`, with the token in place of the IRQ guard.
    pub fn run(&mut self, Tracked(h): Tracked<&mut KTok>)
        requires
            rust_req(old(h)@, *old(self)),
        ensures
            rust_ens(old(h)@, final(h)@, *final(self)),
    {
        unsafe { run_user_rs(self, Tracked(h)) };
    }
}

/// The syscall loop: Rust edits the context between two runs, and the verifier
/// sees the edits. `sepc += 4` in the source; see the case `sepc-overflow`.
pub fn syscall_loop(ctx: &mut RawUserContext, n: u32, Tracked(h): Tracked<&mut KTok>)
    requires
        rust_req(old(h)@, *old(ctx)),
    ensures
        rust_req(final(h)@, *final(ctx)),
        final(h)@.gp == old(h)@.gp,
{
    let mut i = 0;
    while i < n
        invariant
            rust_req(h@, *ctx),
            h@.gp == old(h)@.gp,
        decreases n - i,
    {
        ctx.run(Tracked(h));
        ctx.sepc = ctx.sepc.wrapping_add(4);
        ctx.general.a0 = 0;
        i += 1;
    }
}

} // verus!
