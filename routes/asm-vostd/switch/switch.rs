// SPDX-License-Identifier: MPL-2.0
//! `context_switch` on the Rust type `TaskContext`: what the trusted contract in
//! `crate::specs::task::switch` rests on.
use vstd::prelude::*;

use super::{common::*, machine::*, state::*, token::*};
use crate::{arch::task::TaskContext, cpu::CpuId};

verus! {

global layout TaskContext is size == 64, align == 8;

/// The bytes at `p` are the Rust value `v`.
pub(crate) open spec fn holds_tc(m: Mem, p: int, v: TaskContext) -> bool {
    let r = v.saved_registers_spec();
    &&& rd64(m, p) == v.stack_pointer_spec()
    &&& rd64(m, p + 8) == r[0]
    &&& rd64(m, p + 16) == r[1]
    &&& rd64(m, p + 24) == r[2]
    &&& rd64(m, p + 32) == r[3]
    &&& rd64(m, p + 40) == r[4]
    &&& rd64(m, p + 48) == r[5]
    &&& rd64(m, p + CTX_RIP) == v.rip_spec()
}

pub(crate) open spec fn callee_are(r: IMap<int, u64>, v: TaskContext) -> bool {
    let w = v.saved_registers_spec();
    r[RBX] == w[0] && r[RBP] == w[1] && r[12] == w[2] && r[13] == w[3] && r[14] == w[4] && r[15]
        == w[5]
}

/// `v` is what a return from the call made in `s` needs.
pub(crate) open spec fn saved_from(s: Mach, v: TaskContext) -> bool {
    &&& v.stack_pointer_spec() == s.c.r[RSP]
    &&& v.rip_spec() == rd64(s.c.mem, s.c.r[RSP] as int)
    &&& callee_are(s.c.r, v)
}

/// `s` continues from `v`, as after a `ret`.
pub(crate) open spec fn runs_from(s: Mach, v: TaskContext) -> bool {
    &&& s.rip == v.rip_spec()
    &&& s.c.r[RSP] == v.stack_pointer_spec() + 8
    &&& callee_are(s.c.r, v)
}

/// The machine at `call context_switch` with the tokens of the contract. Assumed:
/// the C ABI, the layout of `TaskContext`, and that `Frames` includes the 8 bytes
/// at the saved stack pointer.
pub(crate) open spec fn switch_site(s: Mach, nxt: u64, cur: u64, vn: TaskContext) -> bool {
    &&& s.c.r[RDI] == nxt && s.c.r[RSI] == cur
    &&& context_switch_req(s, nxt, cur)
    &&& holds_tc(s.c.mem, nxt as int, vn)
}

pub(crate) open spec fn first_site(s: Mach, nxt: u64, vn: TaskContext) -> bool {
    &&& s.c.r[RDI] == nxt
    &&& next_ok(s.c.mem, nxt as int)
    &&& holds_tc(s.c.mem, nxt as int, vn)
}

proof fn slots_named()
    ensures
        ctx_slots()[0] == (RSP, 0int),
        ctx_slots()[1] == (RBX, 8int),
        ctx_slots()[2] == (RBP, 16int),
        ctx_slots()[3] == (12int, 24int),
        ctx_slots()[4] == (13int, 32int),
        ctx_slots()[5] == (14int, 40int),
        ctx_slots()[6] == (15int, 48int),
{
}

/// The task that leaves: its context becomes what its return needs. The next one
/// continues from its own context, on the same CPU in the same state.
pub(crate) proof fn leave_sound(s: Mach, nxt: u64, cur: u64, vn: TaskContext, s2: Mach, vc: TaskContext, cpu: CpuId)
    requires
        switch_site(s, nxt, cur, vn),
        context_switch_asm(s, s2),
        holds_tc(s2.c.mem, cur as int, vc),
    ensures
        saved_from(s, vc),
        runs_from(s2, vn),
        view_of(s2.c, cpu) == view_of(s.c, cpu),
        mem_frame2(s.c.mem, s2.c.mem, cur as int, CTX_SIZE, vn.stack_pointer_spec() as int, 8),
{
    context_switch_ok(s, s2);
    slots_named();
    assert(rd64(s2.c.mem, cur + 0) == rd64(s2.c.mem, cur as int));
    let l = ctx_slots();
    assert forall|i: int| 0 <= i < 7 implies rd64(s2.c.mem, cur + (#[trigger] l[i]).1)
        == s.c.r[l[i].0] by {}
}

/// The first switch on a CPU: the same arrival, but nobody leaves.
pub(crate) proof fn first_sound(s: Mach, nxt: u64, vn: TaskContext, s2: Mach, cpu: CpuId)
    requires
        first_site(s, nxt, vn),
        first_context_switch_asm(s, s2),
    ensures
        runs_from(s2, vn),
        view_of(s2.c, cpu) == view_of(s.c, cpu),
        mem_frame(s.c.mem, s2.c.mem, vn.stack_pointer_spec() as int, 8),
{
    first_context_switch_ok(s, s2);
    slots_named();
}

/// How the call made in `a` returns. The task leaves; later some CPU, in `b`,
/// switches to it with its context intact. It sees an ordinary return, on the CPU
/// of `b`. `from` is the context of the task that left there, None if none did.
pub(crate) proof fn return_sound(
    a: Mach, nxt: u64, cur: u64, vn: TaskContext, a2: Mach, v: TaskContext,
    b: Mach, from: Option<u64>, b2: Mach, cpu: CpuId,
)
    requires
        switch_site(a, nxt, cur, vn),
        context_switch_asm(a, a2),
        holds_tc(a2.c.mem, cur as int, v),
        match from {
            Some(p) => switch_site(b, cur, p, v) && context_switch_asm(b, b2),
            None => first_site(b, cur, v) && first_context_switch_asm(b, b2),
        },
    ensures
        b2.rip == rd64(a.c.mem, a.c.r[RSP] as int),
        b2.c.r[RSP] == a.c.r[RSP] + 8,
        b2.c.r[RBX] == a.c.r[RBX] && b2.c.r[RBP] == a.c.r[RBP],
        forall|i: int| 12 <= i <= 15 ==> #[trigger] b2.c.r[i] == a.c.r[i],
        view_of(b2.c, cpu) == view_of(b.c, cpu),
{
    leave_sound(a, nxt, cur, vn, a2, v, cpu);
    match from {
        Some(p) => {
            context_switch_ok(b, b2);
            slots_named();
        },
        None => {
            first_sound(b, cur, v, b2, cpu);
        },
    }
}

/// The preconditions are satisfiable.
pub(crate) proof fn switch_site_sat() -> (s: Mach)
    ensures
        switch_site(s, 0x1000, 0x2000, TaskContext::new()),
{
    let c = setr(setr(setr(cpu0(), RSP, 0x9000), RDI, 0x1000), RSI, 0x2000);
    let s = Mach { c, rip: 0 };
    TaskContext::lemma_new();
    assert(2u64 & 0x200 == 0) by (bit_vector);
    assert forall|a: int| #[trigger] rd64(c.mem, a) == 0 by {
        reveal_with_fuel(rd, 9);
    }
    s
}

} // verus!
