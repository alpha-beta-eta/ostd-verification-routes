// SPDX-License-Identifier: MPL-2.0
//
// A Verus model of the Rust-side spec of OSTD's task switch
// (asterinas 2912c5390: ostd/src/task/processor.rs,
// ostd/src/arch/riscv/task/switch.S).
//
// The point of the model: the assembly's spec, seen from Rust, needs only
// first-order linear tokens. The higher-order part (a saved context is a code
// pointer plus a stack whose continuation is safe to resume) is hidden inside
// the abstract token `Suspended`, whose meaning is given at the machine level
// (see docs/switch-spec.md). Everything marked `external_body` is a trusted
// spec, not verified here.

use vstd::atomic_ghost::*;
use vstd::modes::tracked_swap;
use vstd::prelude::*;

verus! {

pub type TaskId = int;

/// What the saved continuation of a suspended task will do when resumed.
pub enum Cont {
    /// Built by `TaskOptions::build`: `ra = kernel_task_entry_wrapper`,
    /// `sp = kstack.end - 16`.
    Fresh,
    /// Saved by `context_switch` called from `switch_to_task`; resuming it
    /// returns from that call.
    InSwitch,
    /// Saved by the `context_switch` inside `exit_current`; resuming it would
    /// reach `unreachable!()`. Its machine-level precondition is `False`.
    Exited,
}

/// Machine-level fact, opaque here: task `task()`'s `TaskContext` holds a
/// resumable snapshot (sp, s0..s11, ra) whose continuation is `cont()`, and
/// this token owns the context memory and the live frames on its kernel stack.
#[verifier::external_body]
pub tracked struct Suspended {
    _p: (),
}

impl Suspended {
    pub uninterp spec fn task(self) -> TaskId;

    pub uninterp spec fn cont(self) -> Cont;
}

/// This CPU is executing task `task()`'s Rust code and exclusively owns its
/// `TaskContext` (it is about to be written by `context_switch`).
#[verifier::external_body]
pub tracked struct Running {
    _p: (),
}

impl Running {
    pub uninterp spec fn task(self) -> TaskId;
}

/// Local IRQs are disabled on this CPU.
#[verifier::external_body]
pub tracked struct IrqOff {
    _p: (),
}

/// Scheduler-side fact: the task has called `exit_current`. Monotone.
pub uninterp spec fn has_exited(t: TaskId) -> bool;

/// Both tokens own the same `TaskContext` memory when they name the same
/// task, so they cannot coexist.
#[verifier::external_body]
pub proof fn lemma_running_excludes_suspended(tracked r: &Running, tracked s: &Suspended)
    ensures
        r.task() != s.task(),
{
}

struct_with_invariants!{
    pub struct Task {
        pub id: Ghost<TaskId>,
        /// `Task::switched_to_cpu`. While `false`, the task's saved context
        /// is parked here: no CPU may touch it.
        pub switched_to_cpu: AtomicBool<_, Option<Suspended>, _>,
    }

    pub open spec fn wf(self) -> bool {
        invariant on switched_to_cpu with (id) is (v: bool, g: Option<Suspended>) {
            match g {
                None => v == true,
                Some(s) => v == false && s.task() == id@
                    // A parked Exited token belongs to an exited task. With
                    // the scheduler contract `!has_exited(next)`, this is
                    // what tells `switch_to_task` the token it takes is not
                    // Exited.
                    && (s.cont() == Cont::Exited ==> has_exited(id@)),
            }
        }
    }
}

/// What `context_switch` gives back when (if) it returns.
pub tracked struct Resumed {
    pub tracked me: Running,
    /// The task that switched to us, read from `PREVIOUS_TASK_PTR`.
    pub tracked prev: Suspended,
    pub tracked irq: IrqOff,
}

/// Trusted spec of `context_switch(nxt, cur)` in switch.S, as Rust sees it.
///
/// It consumes this CPU's `Running(cur)` (turning it into `Suspended(cur,
/// cont)` handed to whoever runs next) and `Suspended(nxt)`. It returns only
/// when some CPU later resumes `cur`; then it gives back `Running(cur)` and
/// the previous task's token, which the caller must park.
#[verifier::external_body]
pub fn context_switch(
    nxt: &Task,
    cur: &Task,
    Tracked(next): Tracked<Suspended>,
    Tracked(me): Tracked<Running>,
    Tracked(irq): Tracked<IrqOff>,
    Ghost(cont): Ghost<Cont>,
) -> (r: Tracked<Resumed>)
    requires
        next.task() == nxt.id@,
        next.cont() != Cont::Exited,
        me.task() == cur.id@,
        next.task() != me.task(),
        cont != Cont::Fresh,
        cont == Cont::Exited ==> has_exited(cur.id@),
    ensures
        r@.me.task() == cur.id@,
        r@.prev.task() != cur.id@,
        // The CPU that switched to us obeyed the same rule for its own task.
        r@.prev.cont() == Cont::Exited ==> has_exited(r@.prev.task()),
        // Justified only by the global invariant: nobody resumes an exited
        // task, so a return means `cont` was `InSwitch`.
        cont == Cont::InSwitch,
{
    unimplemented!()
}

/// Trusted spec of `first_context_switch(nxt)`: never returns.
#[verifier::external_body]
pub fn first_context_switch(
    nxt: &Task,
    Tracked(next): Tracked<Suspended>,
    Tracked(irq): Tracked<IrqOff>,
)
    requires
        next.task() == nxt.id@,
        next.cont() != Cont::Exited,
    ensures
        false,
{
    unimplemented!()
}

/// `Arc::from_raw(PREVIOUS_TASK_PTR.load())`. Trusted CPU-local invariant:
/// the slot holds an `Arc` of exactly the task whose token the resumed side
/// receives, and it is read once per switch.
#[verifier::external_body]
pub fn take_previous_task(Tracked(s): Tracked<&Suspended>) -> (t: &'static Task)
    ensures
        t.wf(),
        t.id@ == s.task(),
{
    unimplemented!()
}

/// `crate::irq::disable_local()` followed by `mem::forget(guard)`.
#[verifier::external_body]
pub fn disable_local_irq() -> (r: Tracked<IrqOff>) {
    unimplemented!()
}

/// `after_switching_to`: park the previous task's context and release it.
/// The `prev` argument stands for `Arc::from_raw(PREVIOUS_TASK_PTR)`.
pub fn after_switching_to(prev: &Task, Tracked(s): Tracked<Suspended>, Tracked(irq): Tracked<IrqOff>)
    requires
        prev.wf(),
        s.task() == prev.id@,
        s.cont() == Cont::Exited ==> has_exited(prev.id@),
{
    // `prev_task.switched_to_cpu.store(false, Ordering::Release)`
    atomic_with_ghost!(&prev.switched_to_cpu => store(false);
        ghost g => {
            g = Some(s);
        }
    );
}

// The spin in `before_switching_to` may not terminate; liveness is out of
// scope, so the loop carries no `decreases`.
/// `switch_to_task(next_task)` with a current task. `cont` says which call
/// site this is: `yield`/`park` (InSwitch) or `exit_current` (Exited).
#[verifier::exec_allows_no_decreases_clause]
pub fn switch_to_task(
    cur: &Task,
    next: &Task,
    Tracked(me): Tracked<Running>,
    Ghost(cont): Ghost<Cont>,
) -> (r: Tracked<Running>)
    requires
        cur.wf(),
        next.wf(),
        me.task() == cur.id@,
        cont != Cont::Fresh,
        cont == Cont::Exited ==> has_exited(cur.id@),
        // Scheduler contract: never pick a task that has exited.
        !has_exited(next.id@),
    ensures
        r@.task() == cur.id@,
        cont == Cont::InSwitch,
{
    let Tracked(irq) = disable_local_irq();

    // `before_switching_to`: spin until we own `next`'s context.
    let tracked mut taken: Option<Suspended> = None;
    loop
        invariant_except_break
            taken is None,
        invariant
            next.wf(),
        ensures
            taken matches Some(s) && s.task() == next.id@
                && (s.cont() == Cont::Exited ==> has_exited(next.id@)),
    {
        let res = atomic_with_ghost!(&next.switched_to_cpu => compare_exchange(false, true);
            ghost g => {
                tracked_swap(&mut taken, &mut g);
            }
        );
        if res.is_ok() {
            break;
        }
    }
    let tracked next_tok = taken.tracked_unwrap();
    proof {
        // Owning `Running(cur)` and `Suspended(next)` at once rules out
        // switching to ourselves (the real code would spin forever instead).
        lemma_running_excludes_suspended(&me, &next_tok);
    }

    let Tracked(res) = context_switch(next, cur, Tracked(next_tok), Tracked(me), Tracked(irq), Ghost(cont));
    let tracked Resumed { me, prev, irq } = res;
    let prev_task = take_previous_task(Tracked(&prev));
    after_switching_to(prev_task, Tracked(prev), Tracked(irq));
    Tracked(me)
}

/// `exit_current`: the code after the switch is provably unreachable, given
/// the global invariant. In OSTD it is `unreachable!()`.
pub fn exit_current(cur: &Task, next: &Task, Tracked(me): Tracked<Running>)
    requires
        cur.wf(),
        next.wf(),
        me.task() == cur.id@,
        has_exited(cur.id@),
        !has_exited(next.id@),
{
    let _ = switch_to_task(cur, next, Tracked(me), Ghost(Cont::Exited));
    assert(false);
}

} // verus!
fn main() {
}
