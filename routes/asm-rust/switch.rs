// SPDX-License-Identifier: MPL-2.0
//! RISC-V `context_switch`, specified on Rust's own state. Who owns what:
//! - the CPU owns its hart state and its CPU-local slots (`Cpu`); the running
//!   task has them on loan and gets back those of the CPU it wakes up on;
//! - a task owns its `TaskContext` through a `PointsTo`: in `Running` while it
//!   runs, in `Suspended` (parked in `Task::switched_to_cpu`) while it waits.
use std::sync::Arc;

use vstd::atomic_ghost::*;
use vstd::modes::tracked_swap;
use vstd::prelude::*;
use vstd::raw_ptr::*;

use crate::common::*;
use crate::glue::{KHart, KTok, up, view_of};
use crate::riscv::*;

verus! {

/// ostd/src/arch/riscv/task/mod.rs `CalleeRegs` and `TaskContext`.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct CalleeRegs {
    pub sp: u64, pub s0: u64, pub s1: u64, pub s2: u64, pub s3: u64, pub s4: u64, pub s5: u64,
    pub s6: u64, pub s7: u64, pub s8: u64, pub s9: u64, pub s10: u64, pub s11: u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct TaskContext {
    pub regs: CalleeRegs,
    pub ra: usize,
}

global layout TaskContext is size == 112, align == 8;

pub open spec fn tc_words(v: TaskContext) -> Seq<u64> {
    let r = v.regs;
    seq![r.sp, r.s0, r.s1, r.s2, r.s3, r.s4, r.s5, r.s6, r.s7, r.s8, r.s9, r.s10, r.s11, v.ra as u64]
}

/// The register saved in word `i`.
pub open spec fn reg_of(i: int) -> int {
    if i == 0 { SP } else if i == 13 { RA } else if i <= 2 { i + 7 } else { i + 15 }
}

/// The bytes at `p` are the Rust value `v`.
pub open spec fn holds_tc(m: Mem, p: int, v: TaskContext) -> bool {
    forall|i: int| 0 <= i < 14 ==> rd64(m, p + i * 8) == #[trigger] tc_words(v)[i]
}

pub open spec fn regs_are(x: IMap<int, u64>, v: TaskContext) -> bool {
    forall|i: int| 0 <= i < 14 ==> x[reg_of(i)] == #[trigger] tc_words(v)[i]
}

pub open spec fn tc_of(x: IMap<int, u64>) -> TaskContext {
    TaskContext {
        regs: CalleeRegs {
            sp: x[SP], s0: x[8], s1: x[9], s2: x[18], s3: x[19], s4: x[20], s5: x[21],
            s6: x[22], s7: x[23], s8: x[24], s9: x[25], s10: x[26], s11: x[27],
        },
        ra: x[RA] as usize,
    }
}

// ---- machine level ----

/// What every CPU keeps true whenever Rust code runs on it.
pub open spec fn kernel_ok(c: KHart) -> bool {
    &&& legal(up(c), SSTATUS) && legal(up(c), SEPC) && legal(up(c), SSCRATCH)
    &&& traps_ready(up(c))
    &&& spv_off(up(c))
    &&& c.csr[SATP] >> 60 != 0
    &&& c.gp == c.k.base
}

/// The state in which a CPU passes from one task to the next.
pub open spec fn handoff(c: KHart) -> bool {
    kernel_ok(c) && irq_off(up(c))
}

/// `call context_switch` with the tokens of the contract below. Not provable in
/// Verus: the C ABI, the layout, and what `Suspended` means (`can_resume`).
pub open spec fn switch_site(s: Hart, nxt: u64, cur: u64, vn: TaskContext) -> bool {
    &&& s.x[A0] == nxt && s.x[A1] == cur
    &&& cur % 8 == 0 && nxt % 8 == 0
    &&& owns(s.mem, cur as int, CTX_SIZE)
    &&& owns(s.mem, nxt as int, CTX_SIZE)
    &&& nxt + CTX_SIZE <= cur || cur + CTX_SIZE <= nxt  // two `PointsTo`
    &&& holds_tc(s.mem, nxt as int, vn)
    &&& can_resume(s, nxt)
}

/// `cur` leaves: its context is the Rust value `tc_of(registers)`, and the
/// registers are those of `vn`. The CPU state goes to the next task untouched.
pub proof fn leave_sound(s: Hart, nxt: u64, cur: u64, vn: TaskContext, s2: Hart)
    requires
        handoff(view_of(s)),
        switch_site(s, nxt, cur, vn),
        context_switch_asm(s, s2),
    ensures
        holds_tc(s2.mem, cur as int, tc_of(s.x)),
        regs_are(s2.x, vn),
        can_resume(s2, cur),
        handoff(view_of(s2)),
        view_of(s2) == (KHart { k: s2.k, ..view_of(s) }),
        s2.k == (Env { resumable: s2.k.resumable, ..s.k }),
        mem_frame(s.mem, s2.mem, cur as int, CTX_SIZE),
{
    context_switch_ok(s, s2);
    let l = ctx_slots();
    assert forall|i: int| 0 <= i < 14 implies rd64(s2.mem, cur as int + i * 8) == #[trigger] tc_words(tc_of(s.x))[i]
        && s2.x[reg_of(i)] == tc_words(vn)[i] by {
        let j = if i == 13 { 0 } else { i + 1 };
        assert(l[j] == (reg_of(i), i * 8));
        assert(rd64(s.mem, nxt as int + i * 8) == tc_words(vn)[i]);
    }
}

/// The first switch on a CPU: same arrival, nobody leaves.
pub proof fn first_sound(s: Hart, nxt: u64, vn: TaskContext, s2: Hart)
    requires
        handoff(view_of(s)),
        s.x[A0] == nxt && nxt % 8 == 0,
        owns(s.mem, nxt as int, CTX_SIZE),
        holds_tc(s.mem, nxt as int, vn),
        can_resume(s, nxt),
        first_context_switch_asm(s, s2),
    ensures
        regs_are(s2.x, vn),
        handoff(view_of(s2)),
        s2.k == (Env { resumable: s2.k.resumable, ..s.k }),
        s2.mem == s.mem,
{
    first_context_switch_ok(s, s2);
    ctx_slots_ok();
    load_ok(s.x, s.mem, nxt as int, ctx_slots(), CTX_SIZE);
    let l = ctx_slots();
    assert forall|i: int| 0 <= i < 14 implies s2.x[reg_of(i)] == #[trigger] tc_words(vn)[i] by {
        let j = if i == 13 { 0 } else { i + 1 };
        assert(l[j] == (reg_of(i), i * 8));
        assert(rd64(s.mem, nxt as int + i * 8) == tc_words(vn)[i]);
    }
}

/// How A's call returns. A leaves in `a`; later some CPU, in `b`, switches to A,
/// whose context still holds what A saved. For A this is an ordinary return
/// (`ra`, sp, s0..s11), on the CPU of `b`, whose state again meets `handoff`.
/// `from` is the context of the task that left there, or None if none did.
pub proof fn return_sound(a: Hart, nxt: u64, cur: u64, vn: TaskContext, a2: Hart, b: Hart, from: Option<u64>, b2: Hart)
    requires
        handoff(view_of(a)),
        switch_site(a, nxt, cur, vn),
        context_switch_asm(a, a2),
        // `Suspended` owned the context meanwhile
        holds_tc(a2.mem, cur as int, tc_of(a.x)) ==> holds_tc(b.mem, cur as int, tc_of(a.x)),
        // the other side obeyed the same contract
        handoff(view_of(b)),
        match from {
            Some(p) => switch_site(b, cur, p, tc_of(a.x)) && context_switch_asm(b, b2),
            None => b.x[A0] == cur && owns(b.mem, cur as int, CTX_SIZE) && can_resume(b, cur)
                && first_context_switch_asm(b, b2),
        },
    ensures
        forall|r: int| callee_saved(r) && r != GP && r != 4 ==> #[trigger] b2.x[r] == a.x[r],
        b2.x[RA] == a.x[RA],
        handoff(view_of(b2)),
        b2.x[GP] == b.k.base,  // the CPU of b, not of a
        from matches Some(p) ==> holds_tc(b2.mem, p as int, tc_of(b.x)) && can_resume(b2, p),
{
    let v = tc_of(a.x);
    leave_sound(a, nxt, cur, vn, a2);
    match from {
        Some(p) => { leave_sound(b, cur, p, v, b2); },
        None => { first_sound(b, cur, v, b2); },
    }
    assert forall|r: int| callee_saved(r) && r != GP && r != 4 implies #[trigger] b2.x[r] == a.x[r] by {
        let i = if r == SP { 0int } else if r <= 9 { r - 7 } else { r - 15 };
        assert(reg_of(i) == r);
        assert(b2.x[reg_of(i)] == tc_words(v)[i]);
    }
    assert(b2.x[reg_of(13)] == tc_words(v)[13]);
}

pub proof fn switch_site_sat() -> (r: (Hart, TaskContext))
    ensures
        handoff(view_of(r.0)),
        switch_site(r.0, 0x1000, 0x2000, r.1),
{
    let z = context_switch_sat();
    assert(0x8000_0000_0000_0000u64 >> 60 != 0) by (bit_vector);
    assert(0u64 & 0x2 == 0 && 0u64 & 0x80 == 0) by (bit_vector);
    let m = z.mem;
    let h = hart0();
    let s = Hart {
        x: h.x.insert(A0, 0x1000).insert(A1, 0x2000),
        csr: h.csr.insert(SATP, 0x8000_0000_0000_0000),
        k: Env { resumable: iset![ctx_at(h.mem, 0x1000)], ..h.k },
        ..h
    };
    let w = |i: int| rd64(s.mem, 0x1000 + i * 8);
    let v = TaskContext {
        regs: CalleeRegs {
            sp: w(0), s0: w(1), s1: w(2), s2: w(3), s3: w(4), s4: w(5), s5: w(6), s6: w(7),
            s7: w(8), s8: w(9), s9: w(10), s10: w(11), s11: w(12),
        },
        ra: w(13) as usize,
    };
    (s, v)
}

// ---- tokens ----

/// What a suspended task does when resumed (as in routes/switch-spec).
pub enum Cont {
    Fresh,
    InSwitch,
    Exited,
}

/// The task has called `exit_current`. Named by the address of its context.
pub uninterp spec fn has_exited(t: *mut TaskContext) -> bool;

/// The frames on a suspended task's stack, fit to continue from `regs()`. Trusted;
/// at the machine level it is `can_resume`.
#[verifier::external_body]
pub tracked struct Frames {
    _p: (),
}

impl Frames {
    pub uninterp spec fn regs(self) -> TaskContext;

    pub uninterp spec fn cont(self) -> Cont;
}

pub tracked struct Suspended {
    pub tracked ctx: PointsTo<TaskContext>,
    pub tracked frames: Frames,
}

impl Suspended {
    /// The context still holds what the frames need.
    pub open spec fn wf(self) -> bool {
        self.ctx.is_init() && self.ctx.value() == self.frames.regs()
            && (self.frames.cont() is Exited ==> has_exited(self.ctx.ptr()))
    }
}

/// Identity of the running task: the frames below us belong to it.
#[verifier::external_body]
pub tracked struct Here {
    _p: (),
}

impl Here {
    pub uninterp spec fn task(self) -> *mut TaskContext;
}

pub tracked struct Running {
    pub tracked ctx: PointsTo<TaskContext>,
    pub tracked here: Here,
}

impl Running {
    pub open spec fn is(self, t: *mut TaskContext) -> bool {
        self.ctx.ptr() == t && self.here.task() == t
    }
}

struct_with_invariants!{
    pub struct Task {
        pub ctx: *mut TaskContext,
        pub switched_to_cpu: AtomicBool<_, Option<Suspended>, _>,
    }

    pub open spec fn wf(self) -> bool {
        invariant on switched_to_cpu with (ctx) is (v: bool, g: Option<Suspended>) {
            match g {
                None => v == true,
                Some(s) => v == false && s.ctx.ptr() == ctx && s.wf(),
            }
        }
    }
}

/// CPU-local `CURRENT_TASK_PTR` and `PREVIOUS_TASK_PTR`, each an `Arc` or null.
pub ghost struct Slots {
    pub current: Option<Arc<Task>>,
    pub prev: Option<Arc<Task>>,
}

pub tracked struct Cpu {
    pub tracked hart: KTok,
    pub tracked slots: Token<Slots>,
}

/// Task `t` runs on this CPU.
pub open spec fn runs(c: Cpu, t: *mut TaskContext) -> bool {
    &&& kernel_ok(c.hart@)
    &&& c.slots@.current matches Some(k) && k.wf() && k.ctx == t
}

/// What a task finds when it starts or continues on a CPU.
pub tracked struct Arrived {
    pub tracked cpu: Cpu,
    pub tracked me: Running,
    pub tracked prev: Option<Suspended>,
}

impl Arrived {
    /// Without a previous task this was the first switch on that CPU.
    pub open spec fn ok(self, t: *mut TaskContext) -> bool {
        &&& self.me.is(t)
        &&& runs(self.cpu, t)
        &&& handoff(self.cpu.hart@)
        &&& match (self.cpu.slots@.prev, self.prev) {
            (Some(p), Some(s)) => p.wf() && p.ctx == s.ctx.ptr() && s.wf(),
            (None, None) => true,
            _ => false,
        }
    }
}

/// The CPU is ready to go from the task `cur` (if any) to `nxt`.
pub open spec fn leaving(c: Cpu, nxt: *mut TaskContext, cur: Option<*mut TaskContext>) -> bool {
    &&& runs(c, nxt)
    &&& handoff(c.hart@)
    &&& match (c.slots@.prev, cur) {
        (Some(p), Some(t)) => p.wf() && p.ctx == t,
        (None, None) => true,
        _ => false,
    }
}

/// The trusted stub. `return_sound` gives the machine side of its contract.
#[verifier::external_body]
pub unsafe fn context_switch_rs(
    nxt: *const TaskContext,
    cur: *mut TaskContext,
    Tracked(next): Tracked<Suspended>,
    Tracked(me): Tracked<Running>,
    Tracked(cpu): Tracked<Cpu>,
    Ghost(cont): Ghost<Cont>,
) -> (r: Tracked<Arrived>)
    requires
        next.wf() && next.ctx.ptr() == nxt as *mut TaskContext,
        !(next.frames.cont() is Exited),
        me.is(cur),
        leaving(cpu, nxt as *mut TaskContext, Some(cur)),
        !(cont is Fresh),
        cont is Exited ==> has_exited(cur),
    ensures
        r@.ok(cur),
        cont is InSwitch,  // nobody resumes a task that has exited
{
    unimplemented!()
}

#[verifier::external_body]
pub unsafe fn first_context_switch_rs(
    nxt: *const TaskContext,
    Tracked(next): Tracked<Suspended>,
    Tracked(cpu): Tracked<Cpu>,
)
    requires
        next.wf() && next.ctx.ptr() == nxt as *mut TaskContext,
        !(next.frames.cont() is Exited),
        leaving(cpu, nxt as *mut TaskContext, None),
    ensures
        false,
{
    unimplemented!()
}

/// Was an axiom in routes/switch-spec: the running task is not the suspended one.
pub proof fn not_self(tracked me: &mut Running, tracked next: &Suspended)
    ensures
        *final(me) == *old(me),
        old(me).ctx.ptr() != next.ctx.ptr(),
{
    me.ctx.is_disjoint(&next.ctx);
}

// ---- CPU-local slots and interrupts: trusted stubs ----

#[verifier::external_body]
pub fn swap_current(t: Arc<Task>, Tracked(c): Tracked<&mut Cpu>) -> (r: Option<Arc<Task>>)
    ensures
        r == old(c).slots@.current,
        final(c).slots@ == (Slots { current: Some(t), ..old(c).slots@ }),
        final(c).hart == old(c).hart,
{
    unimplemented!()
}

#[verifier::external_body]
pub fn set_prev(t: Option<Arc<Task>>, Tracked(c): Tracked<&mut Cpu>)
    ensures
        final(c).slots@ == (Slots { prev: t, ..old(c).slots@ }),
        final(c).hart == old(c).hart,
{
    unimplemented!()
}

#[verifier::external_body]
pub fn take_prev(Tracked(c): Tracked<&mut Cpu>) -> (r: Option<Arc<Task>>)
    ensures
        r == old(c).slots@.prev,
        final(c).slots@ == (Slots { prev: None, ..old(c).slots@ }),
        final(c).hart == old(c).hart,
{
    unimplemented!()
}

/// While interrupts are on, only `kernel_ok` is kept of what the task knew before: that
/// it stays on its CPU is not promised. OSTD at 2912c5390 does not switch tasks in
/// interrupt handlers, so this is weaker than what holds there.
#[verifier::external_body]
pub fn disable_irq(Tracked(h): Tracked<&mut KTok>)
    ensures
        kernel_ok(old(h)@) ==> kernel_ok(final(h)@),
        irq_off(up(old(h)@)) ==> final(h)@ == old(h)@,
        irq_off(up(final(h)@)),
{
    unimplemented!()
}

#[verifier::external_body]
pub fn enable_irq(Tracked(h): Tracked<&mut KTok>)
    ensures
        kernel_ok(old(h)@) ==> kernel_ok(final(h)@),
{
    unimplemented!()
}

// ---- processor.rs ----

/// The CAS loop of `before_switching_to`. It may spin forever.
#[verifier::exec_allows_no_decreases_clause]
pub fn before_switching_to(next: &Task) -> (r: Tracked<Suspended>)
    requires
        next.wf(),
    ensures
        r@.wf() && r@.ctx.ptr() == next.ctx,
{
    let tracked mut got: Option<Suspended> = None;
    loop
        invariant_except_break
            got is None,
        invariant
            next.wf(),
        ensures
            got matches Some(s) && s.wf() && s.ctx.ptr() == next.ctx,
    {
        let res = atomic_with_ghost!(&next.switched_to_cpu => compare_exchange(false, true);
            ghost g => { tracked_swap(&mut got, &mut g); });
        if res.is_ok() {
            break;
        }
    }
    Tracked(got.tracked_unwrap())
}

/// `after_switching_to`: park the previous task's context, then enable IRQs.
pub fn after_switching_to(Tracked(a): Tracked<Arrived>, Ghost(t): Ghost<*mut TaskContext>) -> (r: (Tracked<Cpu>, Tracked<Running>))
    requires
        a.ok(t),
    ensures
        runs(r.0@, t) && r.0@.slots@.prev is None,
        r.1@.is(t),
{
    let tracked Arrived { cpu, me, prev } = a;
    let tracked mut cpu = cpu;
    let p = take_prev(Tracked(&mut cpu));
    if let Some(p) = &p {
        let tracked s = prev.tracked_unwrap();
        atomic_with_ghost!(&p.switched_to_cpu => store(false);
            ghost g => { g = Some(s); });
    }
    enable_irq(Tracked(&mut cpu.hart));
    (Tracked(cpu), Tracked(me))
}

/// `switch_to_task`. `me` is None in the bootstrap context, which never returns.
pub fn switch_to_task(
    next: Arc<Task>,
    Tracked(cpu): Tracked<Cpu>,
    Tracked(me): Tracked<Option<Running>>,
    Ghost(cont): Ghost<Cont>,
) -> (r: (Tracked<Cpu>, Tracked<Running>))
    requires
        next.wf(),
        !has_exited(next.ctx),  // the scheduler's duty
        kernel_ok(cpu.hart@),
        cpu.slots@.prev is None,
        match (me, cpu.slots@.current) {
            (Some(m), Some(c)) => c.wf() && m.is(c.ctx) && (cont is Exited ==> has_exited(c.ctx)),
            (None, None) => true,
            _ => false,
        },
        !(cont is Fresh),
    ensures
        cont is InSwitch,
        me matches Some(m) && r.1@.is(m.ctx.ptr()) && runs(r.0@, m.ctx.ptr()),
        r.0@.slots@.prev is None,
{
    let tracked mut cpu = cpu;
    disable_irq(Tracked(&mut cpu.hart));
    let Tracked(susp) = before_switching_to(&next);
    let nxt = next.ctx as *const TaskContext;
    let current = swap_current(next, Tracked(&mut cpu));
    let cur = match &current { Some(c) => Some(c.ctx), None => None };
    set_prev(current, Tracked(&mut cpu));
    match cur {
        Some(cur) => {
            let tracked m = me.tracked_unwrap();
            let a = unsafe { context_switch_rs(nxt, cur, Tracked(susp), Tracked(m), Tracked(cpu), Ghost(cont)) };
            after_switching_to(a, Ghost(cur))
        },
        None => {
            unsafe { first_context_switch_rs(nxt, Tracked(susp), Tracked(cpu)) };
            vstd::pervasive::unreached()
        },
    }
}

/// `exit_current` after the scheduler picked `next`: the code behind is dead.
pub fn exit_current(next: Arc<Task>, Tracked(cpu): Tracked<Cpu>, Tracked(me): Tracked<Running>)
    requires
        next.wf() && !has_exited(next.ctx),
        runs(cpu, me.ctx.ptr()) && cpu.slots@.prev is None,
        me.is(me.ctx.ptr()) && has_exited(me.ctx.ptr()),
    ensures
        false,
{
    let _ = switch_to_task(next, Tracked(cpu), Tracked(Some(me)), Ghost(Cont::Exited));
}

/// `kernel_task_entry`: a fresh task arrives as one that returns does.
pub fn kernel_task_entry(Tracked(a): Tracked<Arrived>, Ghost(t): Ghost<*mut TaskContext>) -> (r: (Tracked<Cpu>, Tracked<Running>))
    requires
        a.ok(t),
    ensures
        runs(r.0@, t) && r.1@.is(t),
{
    after_switching_to(Tracked(a), Ghost(t))
}

// ---- a new task ----

pub uninterp spec fn entry_addr() -> usize;

/// `kernel_task_entry_wrapper as usize`.
#[verifier::external_body]
pub fn entry_ptr() -> (r: usize)
    ensures
        r == entry_addr(),
{
    unimplemented!()
}

/// A mapped kernel stack nobody runs on.
#[verifier::external_body]
pub tracked struct FreeStack {
    _p: (),
}

impl FreeStack {
    pub uninterp spec fn end(self) -> int;
}

/// Entering `kernel_task_entry_wrapper` on an empty stack is safe.
#[verifier::external_body]
pub proof fn axiom_fresh(tracked st: FreeStack, v: TaskContext) -> (tracked f: Frames)
    requires
        v.ra == entry_addr(),
        v.regs.sp == st.end() - 16,
    ensures
        f.regs() == v,
        f.cont() is Fresh,
{
    unimplemented!()
}

/// The context part of `TaskOptions::build`.
pub fn build_ctx(p: *mut TaskContext, end: usize, Tracked(pt): Tracked<PointsTo<TaskContext>>, Tracked(st): Tracked<FreeStack>) -> (r: Tracked<Suspended>)
    requires
        pt.ptr() == p,
        st.end() == end && end >= 16,
    ensures
        r@.wf() && r@.ctx.ptr() == p,
{
    let tracked mut pt = pt;
    let v = TaskContext {
        regs: CalleeRegs {
            sp: (end - 16) as u64, s0: 0, s1: 0, s2: 0, s3: 0, s4: 0, s5: 0, s6: 0, s7: 0,
            s8: 0, s9: 0, s10: 0, s11: 0,
        },
        ra: entry_ptr(),
    };
    ptr_mut_write(p, Tracked(&mut pt), v);
    let tracked frames = axiom_fresh(st, v);
    Tracked(Suspended { ctx: pt, frames })
}

} // verus!
