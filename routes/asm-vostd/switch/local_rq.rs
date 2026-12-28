// SPDX-License-Identifier: MPL-2.0
//! The local runqueue as `reschedule` sees it, and the trusted way to get it.
use alloc::sync::Arc;

use vstd::{prelude::*, resource::Loc};

use super::{EnqueueFlags, LocalRunQueue, ReschedAction, SCHEDULER, UpdateFlags};
use crate::{cpu::CpuId, specs::task::switch::*, task::Task};

verus! {

// ---- identity of tasks ----

pub assume_specification<T: ?Sized, A: core::alloc::Allocator>[ Arc::<T, A>::ptr_eq ](a: &Arc<T, A>, b: &Arc<T, A>) -> (r: bool)
    ensures
        r == same_arc(*a, *b),
;

pub uninterp spec fn same_arc<T: ?Sized, A: core::alloc::Allocator>(a: Arc<T, A>, b: Arc<T, A>) -> bool;

/// A task is never moved between `Arc`s, and its context has one identity.
pub axiom fn same_task(a: Arc<Task>, b: Arc<Task>)
    ensures
        same_arc(a, b) <==> a.id() == b.id(),
;

pub open spec fn arc_id(a: Option<Arc<Task>>) -> Option<Loc> {
    match a {
        None => None,
        Some(a) => Some(a.id()),
    }
}

// ---- the runqueue ----

pub(crate) tracked struct RqPermits {
    /// The permit of the runqueue's current task.
    pub tracked cur: Option<Permit>,
    /// The permit of a task that was removed because it exits.
    pub tracked dead: Option<Permit>,
}

/// The runqueue gives us the permit of a task that it had. Trusted: the scheduler has
/// the permit of every task in a runqueue. It gets one when a task is spawned,
/// preempted or put to sleep, and a task that has exited is never woken.
/// To be used once for each pick.
axiom fn chosen<R: LocalRunQueue<Task> + ?Sized>(rq: &R, t: Arc<Task>) -> (tracked p: Permit)
    requires
        rq.queued(t),
    ensures
        p.id() == t.id(),
;

/// `dyn LocalRunQueue` together with the permits. The methods have the same names,
/// so the code that uses it reads as before.
pub(crate) struct LocalRq<'a> {
    inner: &'a mut dyn LocalRunQueue<Task>,
    /// The flags of the last `update_current`.
    flags: Ghost<Option<UpdateFlags>>,
    permits: Tracked<RqPermits>,
}

impl<'a> LocalRq<'a> {
    pub closed spec fn wf(&self) -> bool {
        &&& self.inner.inv()
        &&& permit_id(self.permits@.cur) == arc_id(self.inner.cur())
    }

    /// The current task of the runqueue.
    pub closed spec fn cur(&self) -> Option<Loc> {
        permit_id(self.permits@.cur)
    }

    pub closed spec fn dead(&self) -> Option<Loc> {
        permit_id(self.permits@.dead)
    }

    pub closed spec fn flags(&self) -> Option<UpdateFlags> {
        self.flags@
    }

    pub closed spec fn can_pick(&self) -> bool {
        self.inner.can_pick()
    }

    pub fn update_current(&mut self, flags: UpdateFlags) -> (r: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cur() == old(self).cur(),
            final(self).dead() == old(self).dead(),
            final(self).flags() == Some(flags),
            r ==> final(self).can_pick(),
    {
        self.flags = Ghost(Some(flags));
        self.inner.update_current(flags)
    }

    pub fn pick_next(&mut self) -> (r: &Arc<Task>)
        requires
            old(self).wf(),
            old(self).can_pick(),
        ensures
            final(self).wf(),
            final(self).cur() == Some(r.id()),
            final(self).cur() != old(self).cur(),
            final(self).dead() == old(self).dead(),
    {
        let ghost old_cur = self.inner.cur();
        let r = self.inner.pick_next();
        proof {
            if let Some(c) = old_cur {
                same_task(c, *r);
            }
            self.permits.borrow_mut().cur = Some(chosen(&*old(self).inner, *r));
        }
        r
    }

    pub fn try_pick_next(&mut self) -> (r: Option<&Arc<Task>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r matches Some(t) ==> final(self).cur() == Some(t.id()) && final(self).cur() != old(self).cur(),
            r is None ==> final(self).cur() == old(self).cur(),
            final(self).dead() == old(self).dead(),
    {
        let ghost old_cur = self.inner.cur();
        let r = self.inner.try_pick_next();
        proof {
            if let Some(t) = r {
                if let Some(c) = old_cur {
                    same_task(c, *t);
                }
                self.permits.borrow_mut().cur = Some(chosen(&*old(self).inner, *t));
            }
        }
        r
    }

    /// A task that exits keeps its permit; the scheduler will not see it again.
    pub fn dequeue_current(&mut self) -> (r: Option<Arc<Task>>)
        requires
            old(self).wf(),
            old(self).dead() is None,
            old(self).flags() matches Some(f) && (f is Wait || f is Exit),
        ensures
            final(self).wf(),
            arc_id(r) == old(self).cur(),
            final(self).cur() is None,
            final(self).dead() == if old(self).flags() == Some(UpdateFlags::Exit) {
                old(self).cur()
            } else {
                None
            },
            old(self).can_pick() ==> final(self).can_pick(),
    {
        let r = self.inner.dequeue_current();
        proof {
            let tracked mut p = None;
            vstd::modes::tracked_swap(&mut p, &mut self.permits.borrow_mut().cur);
            if self.flags@ == Some(UpdateFlags::Exit) {
                self.permits.borrow_mut().dead = p;
            }
        }
        r
    }
}

// ---- the closure given to `reschedule` ----

/// `FnMut(&mut dyn LocalRunQueue) -> ReschedAction`. Verus supports neither
/// `dyn FnMut` nor closures that change captured variables.
pub(super) trait Decision {
    /// The task that calls `reschedule`.
    spec fn me(&self) -> Option<Loc>;

    /// The caller exits.
    spec fn exits(&self) -> bool;

    /// What holds before each attempt.
    #[verifier::prophetic]
    spec fn ready(&self, cur: Option<Loc>, dead: Option<Loc>) -> bool;

    fn decide(&mut self, local_rq: &mut LocalRq<'_>) -> (r: ReschedAction)
        requires
            old(local_rq).wf(),
            old(self).ready(old(local_rq).cur(), old(local_rq).dead()),
        ensures
            final(local_rq).wf(),
            final(self).me() == old(self).me() && final(self).exits() == old(self).exits(),
            decided(
                final(self).me(),
                final(self).exits(),
                final(self).ready(final(local_rq).cur(), final(local_rq).dead()),
                final(local_rq).cur(),
                final(local_rq).dead(),
                r,
            ),
    ;
}

/// What an attempt leaves behind. `ready` is the `Decision::ready` of that state.
pub(super) open spec fn decided(
    me: Option<Loc>, exits: bool, ready: bool, cur: Option<Loc>, dead: Option<Loc>, r: ReschedAction,
) -> bool {
    match r {
        ReschedAction::DoNothing => !exits && cur == me && dead is None,
        ReschedAction::Retry => ready,
        ReschedAction::SwitchTo(next) => {
            &&& cur == Some(next.id())
            &&& if exits { dead == me } else { dead is None && cur != me }
        },
    }
}

// ---- trusted ----

/// Trusted: `mut_local_rq_with` calls its argument exactly once, on the runqueue of
/// this CPU, whose current task is the one that OSTD believes to be current, and
/// leaves interrupts and the preemption count as they were.
#[verifier::external_body]
pub(super) fn with_local_rq<F: Decision>(f: &mut F, Tracked(p): Tracked<&mut RqPermits>) -> (r: ReschedAction)
    requires
        old(f).ready(permit_id(old(p).cur), permit_id(old(p).dead)),
    ensures
        final(f).me() == old(f).me() && final(f).exits() == old(f).exits(),
        decided(
            final(f).me(),
            final(f).exits(),
            final(f).ready(permit_id(final(p).cur), permit_id(final(p).dead)),
            permit_id(final(p).cur),
            permit_id(final(p).dead),
            r,
        ),
{
    let mut action = ReschedAction::DoNothing;
    SCHEDULER.get().unwrap().mut_local_rq_with(&mut |rq| {
        action = f.decide(&mut LocalRq { inner: rq, flags: Ghost::assume_new(), permits: Tracked::assume_new() });
    });
    action
}

/// `SCHEDULER.get().unwrap().enqueue(runnable, flags)`. A new task comes with its
/// permit; that of a sleeping one is with the scheduler already.
#[verifier::external_body]
pub(super) fn enqueue(runnable: Arc<Task>, flags: EnqueueFlags, Tracked(p): Tracked<Option<Permit>>) -> Option<CpuId>
    requires
        permit_id(p) == if flags is Spawn { Some(runnable.id()) } else { None },
{
    SCHEDULER.get().unwrap().enqueue(runnable, flags)
}

/// The default FIFO scheduler is still disabled in vostd.
#[verifier::external_body]
pub(super) fn init_scheduler_if_needed() {
    if !SCHEDULER.is_completed() {
        // fifo_scheduler::init();
        unimplemented!()
    }
}

#[verifier::external_body]
pub(super) fn should_preempt() -> bool {
    crate::task::preempt::cpu_local::should_preempt()
}

#[verifier::external_body]
pub(super) fn clear_need_preempt() {
    crate::task::preempt::cpu_local::clear_need_preempt();
}

/// The part for other CPUs needs `smp`, still disabled in vostd.
#[verifier::external_body]
pub(super) fn set_need_preempt(cpu_id: CpuId) {
    /*
    let preempt_guard = disable_preempt();

    if preempt_guard.current_cpu() == cpu_id {
        cpu_local::set_need_preempt();
    } else {
        crate::smp::inter_processor_call(&CpuSet::from(cpu_id), || {
            cpu_local::set_need_preempt();
        });
    }
    */
    unimplemented!()
}

} // verus!
