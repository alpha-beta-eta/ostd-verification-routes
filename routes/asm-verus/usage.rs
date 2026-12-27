// SPDX-License-Identifier: MPL-2.0
//! What the specs are for: OSTD-style Rust callers, verified against the stubs.
//! The bodies follow the OSTD function named in each comment, rewritten by
//! hand with the `asm!` replaced by its stub.
use vstd::prelude::*;

use crate::common::*;
use crate::loongarch as la;
use crate::riscv::*;

verus! {

/// riscv/trap/trap.rs `init_on_cpu`: afterwards traps from the kernel enter
/// `trap_entry` and are recognized as kernel traps (sscratch == 0).
pub unsafe fn init_on_cpu(trap_entry: u64, Tracked(h): Tracked<&mut HartTok>)
    requires
        legal(old(h)@, SSCRATCH) && legal(old(h)@, STVEC),
        irq_off(old(h)@),
        trap_entry % 4 == 0,
        old(h)@.k.entries.contains(trap_entry),
    ensures
        trap_entry == trap_entry_addr() ==> traps_ready(final(h)@),
        final(h)@ == csrw(csrw(old(h)@, SSCRATCH, 0), STVEC, trap_entry),
{
    clear_sscratch(Tracked(h));
    // Swapping these two calls is rejected: set_stvec needs sscratch == 0.
    set_stvec(trap_entry, Tracked(h));
}

/// riscv/mod.rs `read_random`'s closure: at most `retries` polls; a returned
/// value fits in 16 bits. (`status` decoding is the Rust code's own logic.)
pub unsafe fn read_entropy(retries: u32, Tracked(h): Tracked<&mut HartTok>) -> (r: Option<u16>)
    requires
        legal(old(h)@, SEED),
    ensures
        same_but_x(old(h)@, final(h)@),
{
    let mut i = 0;
    while i < retries
        invariant
            legal(h@, SEED),
            same_but_x(old(h)@, h@),
        decreases retries - i,
    {
        let seed = read_seed(Tracked(h));
        let status = (seed >> 30) & 3;
        if status == 2 {
            return Some((seed & 0xffff) as u16);
        } else if status == 3 {
            return None;
        }
        i += 1;
    }
    None
}

/// Kernel-to-kernel use of `__memcpy_fallible`: it cannot fail and copies
/// everything, so the caller needs no error path.
pub unsafe fn copy_kernel(dst: *mut u8, src: *const u8, n: usize, Tracked(h): Tracked<&mut HartTok>)
    requires
        fallible_req(old(h)@),
        dst as usize + n <= u64::MAX,
        src as usize + n <= u64::MAX,
        dst as usize >= max_user() && src as usize >= max_user(),
        owns(old(h)@.mem, dst as usize as int, n as int),
        owns(old(h)@.mem, src as usize as int, n as int),
        disjoint(dst as usize as int, src as usize as int, n as int),
    ensures
        forall|j: int|
            0 <= j < n ==> #[trigger] final(h)@.mem[dst as usize + j] == old(h)@.mem[src as usize
                + j],
        mem_frame(old(h)@.mem, final(h)@.mem, dst as usize as int, n as int),
{
    let left = memcpy_fallible(dst, src, n, Tracked(h));
    assert(left == 0);
}

/// Run a user task twice in a row: the first return re-establishes exactly
/// what the second entry requires. This is the invariant OSTD's user-mode loop
/// relies on; nothing in the Rust source states it.
pub unsafe fn run_user_twice(ctx: *mut u8, Tracked(h): Tracked<&mut HartTok>)
    requires
        run_user_req(old(h)@, ctx as usize as u64),
    ensures
        final(h)@.x[SP] == old(h)@.x[SP],
        final(h)@.csr[SSCRATCH] == 0,
{
    let ghost s = h@;
    let t = run_user(ctx, Tracked(h));
    proof {
        let c = ctx as usize as int;
        assert forall|i: int| c <= i < c + FRAME_SIZE implies #[trigger] h@.mem.dom().contains(
            i,
        ) by {
            assert(s.mem.dom().contains(i));
        }
        assert forall|i: int| s.x[SP] - KSAVE <= i < s.x[SP] implies #[trigger] h@.mem.dom().contains(
            i,
        ) by {
            assert(s.mem.dom().contains(i));
        }
    }
    let t2 = run_user(ctx, Tracked(h));
}

/// Switching the FPU off leaves SIE alone.
proof fn fs_off_irq(old: u64, v: u64)
    requires
        fs_off(old, v),
        old & SIE == 0,
    ensures
        v & SIE == 0,
{
    assert(v & !0x8000_0000_0000_0000u64 == old & !0x6000u64 & !0x8000_0000_0000_0000u64 && old & 2
        == 0 ==> v & 2 == 0) by (bit_vector);
}

/// The user-mode loop around a task switch: run the user task, save its FP
/// state, later restore it, run the task again. Every step's precondition
/// follows from the contracts before it.
pub unsafe fn run_save_load_run(
    ctx: *mut u8,
    fpu: *mut u8,
    w: Ghost<nat>,
    Tracked(h): Tracked<&mut HartTok>,
) -> (t: Ghost<Hart>)
    requires
        run_user_req(old(h)@, ctx as usize as u64),
        w@ == old(h)@.k.flen && fpu_width(w@),
        fpu as usize as int % w@ as int == 0,
        owns(old(h)@.mem, fpu as usize as int, fpu_size(w@)),
        fpu as usize + fpu_size(w@) <= u64::MAX,
        // the FP area overlaps neither the user context nor the kernel stack
        apart(fpu as usize as int, fpu_size(w@), ctx as usize as int, FRAME_SIZE),
        apart(fpu as usize as int, fpu_size(w@), old(h)@.x[SP] - KSAVE, KSAVE),
{
    let ghost s = h@;
    let ghost (c, sp, a, n) = (ctx as usize as int, s.x[SP] - KSAVE, fpu as usize as int, fpu_size(w@));
    let t = run_user(ctx, Tracked(h));
    let ghost s1 = h@;
    proof {
        save_after_user(s, ctx as usize as u64, t@, s1, fpu as usize as u64);
    }
    fpu_save(fpu, w, Tracked(h));
    let ghost s2 = h@;
    proof {
        fs_off_irq(s1.csr[SSTATUS], s2.csr[SSTATUS]);
        assert forall|i: int| a <= i < a + n implies #[trigger] s2.mem.dom().contains(i) by {
            assert(s1.mem.dom().contains(i));
        }
    }
    fpu_load(fpu, w, Tracked(h));
    proof {
        assert(holds_fpu(s2.mem, a, w@, t@.f, t@.fcsr));
        assert(h@.f == t@.f && h@.fcsr == t@.fcsr);  // the user's FP state is back
        assert forall|i: int| c <= i < c + FRAME_SIZE implies #[trigger] h@.mem.dom().contains(i) by {
            assert(s.mem.dom().contains(i));
        }
        assert forall|i: int| sp <= i < sp + KSAVE implies #[trigger] h@.mem.dom().contains(i) by {
            assert(s.mem.dom().contains(i));
        }
        rd_eq(s1.mem, h@.mem, c + 256, 8);
        fs_off_irq(s2.csr[SSTATUS], h@.csr[SSTATUS]);
    }
    run_user(ctx, Tracked(h))
}

/// A fallible copy, then a CPU-local access. With interrupts off the page-fault
/// handler cannot sleep, so gp is still this hart's base. Without `irq_off` this
/// is rejected: the task may have moved to another hart, with the old gp.
pub unsafe fn copy_then_base(
    dst: *mut u8,
    src: *const u8,
    n: usize,
    Tracked(h): Tracked<&mut HartTok>,
) -> (base: u64)
    requires
        memcpy_fallible_req(old(h)@, dst as usize as u64, src as usize as u64, n as u64),
        get_base_req(old(h)@),
        irq_off(old(h)@),
    ensures
        base == final(h)@.k.base,
{
    let left = memcpy_fallible(dst, src, n, Tracked(h));
    get_base(Tracked(h))
}

/// task/processor.rs `switch_to_task`, twice on one hart: A switches to B, then B
/// back to A. The first switch gives the precondition of the second, and A finds
/// its registers as it left them. `b` is the state when B switches: it has run,
/// but left A's saved context alone and resumed nobody else.
pub proof fn switch_there_and_back(a: Hart, a2: Hart, b: Hart, b2: Hart)
    requires
        context_switch_req(a, a.x[A0], a.x[A1]),
        context_switch_asm(a, a2),
        // B's part
        b.k == a2.k && b.mem.dom() == a2.mem.dom() && irq_off(b),
        b.x[A0] == a.x[A1] && b.x[A1] == a.x[A0],
        forall|i: int| a.x[A1] <= i < a.x[A1] + CTX_SIZE ==> #[trigger] b.mem[i] == a2.mem[i],
        context_switch_asm(b, b2),
    ensures
        context_switch_req(b, b.x[A0], b.x[A1]),
        b2.x[RA] == a.x[RA] && b2.x[SP] == a.x[SP],
        can_resume(b2, a.x[A0]),  // now B is the one that waits
{
    let cur = a.x[A1] as int;
    context_switch_ok(a, a2);
    assert(ctx_at(b.mem, cur) =~= ctx_at(a2.mem, cur)) by {
        ctx_slots_ok();
        assert forall|i: int| 0 <= i < 14 implies rd64(b.mem, cur + (#[trigger] ctx_slots()[i]).1)
            == rd64(a2.mem, cur + ctx_slots()[i].1) by {
            rd_eq(a2.mem, b.mem, cur + ctx_slots()[i].1, 8);
        }
    }
    owns_sub(a.mem, b.mem, cur, CTX_SIZE, cur, CTX_SIZE);
    owns_sub(a.mem, b.mem, a.x[A0] as int, CTX_SIZE, a.x[A0] as int, CTX_SIZE);
    context_switch_ok(b, b2);
    switch_roundtrip(a, a2, b, b2);
}

/// The same on LoongArch.
pub proof fn la_switch_there_and_back(
    a: la::Cpu,
    na: la::Refills,
    a2: la::Cpu,
    b: la::Cpu,
    nb: la::Refills,
    b2: la::Cpu,
)
    requires
        la::context_switch_req(a, a.x[la::A0], a.x[la::A1]),
        la::context_switch_asm(a, na, a2),
        b.k == a2.k && b.mem.dom() == a2.mem.dom() && la::plv0_irq_off(b) && la::refill_ready(b),
        b.x[la::A0] == a.x[la::A1] && b.x[la::A1] == a.x[la::A0],
        forall|i: int|
            a.x[la::A1] <= i < a.x[la::A1] + la::CTX_SIZE ==> #[trigger] b.mem[i] == a2.mem[i],
        la::context_switch_asm(b, nb, b2),
    ensures
        la::context_switch_req(b, b.x[la::A0], b.x[la::A1]),
        b2.x[la::RA] == a.x[la::RA] && b2.x[la::SP] == a.x[la::SP],
        la::can_resume(b2, a.x[la::A0]),
{
    let cur = a.x[la::A1] as int;
    la::context_switch_ok(a, na, a2);
    assert(la::ctx_at(b.mem, cur) =~= la::ctx_at(a2.mem, cur)) by {
        la::ctx_slots_ok();
        assert forall|i: int| 0 <= i < 12 implies rd64(
            b.mem,
            cur + (#[trigger] la::ctx_slots()[i]).1,
        ) == rd64(a2.mem, cur + la::ctx_slots()[i].1) by {
            rd_eq(a2.mem, b.mem, cur + la::ctx_slots()[i].1, 8);
        }
    }
    owns_sub(a.mem, b.mem, cur, la::CTX_SIZE, cur, la::CTX_SIZE);
    owns_sub(a.mem, b.mem, a.x[la::A0] as int, la::CTX_SIZE, a.x[la::A0] as int, la::CTX_SIZE);
    la::context_switch_ok(b, nb, b2);
    la::switch_roundtrip(a, na, a2, b, nb, b2);
}

/// loongarch/cpu/context.rs `UserContext::handle_trap`, the page-fault arm: flush,
/// and the user task may run again. The caller does not own the page tables, so
/// it learns nothing about what the TLB holds afterwards.
pub unsafe fn run_user_page_fault(ctx: *mut u8, badv: usize, Tracked(h): Tracked<&mut la::CpuTok>)
    requires
        la::run_user_req(old(h)@, ctx as usize as u64),
    ensures
        la::run_user_req(final(h)@, ctx as usize as u64),
        la::get_base_req(old(h)@) ==> la::get_base_req(final(h)@),
{
    let ghost s = h@;
    let ghost c = ctx as usize as int;
    let t = la::run_user(ctx, Tracked(h));
    let ghost s2 = h@;
    proof {
        let q = s2.csr[la::CRMD];
        assert(q & 7 == 0 ==> q & 3 == 0) by (bit_vector);
    }
    la::tlb_flush_addr(badv, Tracked(h));
    proof {
        assert(la::fixed_csr(la::EENTRY) && la::fixed_csr(la::ECFG) && la::fixed_csr(la::DMW0)
            && la::fixed_csr(la::DMW1) && la::fixed_csr(la::DMW2) && la::fixed_csr(la::DMW3));
        let (p, q) = (s.csr[la::CRMD], s2.csr[la::CRMD]);
        assert(p & 0x18 == 0x10 && q & 0x1f8 == p & 0x1f8 ==> q & 0x18 == 0x10) by (bit_vector);
        owns_sub(s.mem, s2.mem, c, la::FRAME_SIZE, c, la::FRAME_SIZE);
        let k = s.x[la::SP] - la::KSAVE;
        owns_sub(s.mem, s2.mem, k, la::KSAVE, k, la::KSAVE);
    }
}

/// loongarch/cpu/context.rs `UserContext::handle_trap`, the ECODE_FPE arm: the user
/// task trapped on a floating-point exception. The fcsr reported is the one the
/// task had, and no enabled Cause bit is left in the register.
/// That the FPU is still on follows from `run_user_ens` and the user's euen.
pub unsafe fn run_user_fpe(ctx: *mut u8, Tracked(h): Tracked<&mut la::CpuTok>) -> (r: (
    Ghost<la::Cpu>,
    u32,
))
    requires
        la::run_user_req(old(h)@, ctx as usize as u64),
        rd64(old(h)@.mem, ctx as usize + 272) & la::FPE != 0,
    ensures
        ({
            let (t, e) = (r.0@, final(h)@);
            &&& r.1 as u64 == t.fcsr
            &&& la::fcsr_quiet(e.fcsr)
            &&& e.fcsr & 0x00ff_ffff == t.fcsr & 0x00ff_ffff  // Enables, RM and Flags stay
            &&& e.f == t.f && e.fcc == t.fcc
            &&& la::fpu_wf(e)  // FpuContext::save may follow
        }),
{
    let t = la::run_user(ctx, Tracked(h));
    let fcsr = la::read_fcsr(Tracked(h));
    let enabled_causes = (fcsr & 0x1f) << 24;
    la::write_fcsr(fcsr & !enabled_causes, Tracked(h));
    proof {
        la::clear_causes_ok(fcsr);
        let (a, b, c) = (fcsr, la::clear_causes(fcsr), la::clear_causes(fcsr) as u64 & 0x1f1f_031f);
        assert(a as u64 & !0x1f1f_031fu64 == 0 && b & 0x00ff_ffff == a & 0x00ff_ffff && c == b as u64
            & 0x1f1f_031f ==> c & 0x00ff_ffff == a as u64 & 0x00ff_ffff) by (bit_vector);
    }
    (t, fcsr)
}

} // verus!
