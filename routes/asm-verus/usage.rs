// SPDX-License-Identifier: MPL-2.0
//! What the specs are for: OSTD-style Rust callers, verified against the stubs.
//! The bodies follow the OSTD function named in each comment, rewritten by
//! hand with the `asm!` replaced by its stub.
use vstd::prelude::*;

use crate::common::*;
use crate::riscv::*;

verus! {

/// riscv/trap/trap.rs `init_on_cpu`: afterwards traps from the kernel enter
/// `trap_entry` and are recognized as kernel traps (sscratch == 0).
pub unsafe fn init_on_cpu(trap_entry: u64, Tracked(h): Tracked<&mut HartTok>)
    requires
        legal(old(h)@, SSCRATCH) && legal(old(h)@, STVEC),
        trap_entry % 4 == 0,
    ensures
        final(h)@.csr[STVEC] == trap_entry,
        final(h)@.csr[SSCRATCH] == 0,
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
        legal(old(h)@, SSTATUS),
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
        w@ == fpu_bytes() && fpu_width(w@),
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
    }
    run_user(ctx, Tracked(h))
}

} // verus!
