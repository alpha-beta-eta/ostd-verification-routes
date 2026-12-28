verus! {

/// Preempts the current task.
#[track_caller]
#[verus_spec(
    with
        Tracked(on): Tracked<OnCpu>,
            -> out: Tracked<OnCpu>,
    requires
        on.wf(),
    ensures
        out@.wf() && out@.id() == on.id(),
)]
pub(crate) fn might_preempt() {
    if !should_preempt() {
        return #[verus_spec(with |= Tracked(on))] ();
    }
    let tracked out: OnCpu;
    #[verus_spec(with Tracked(on) => Tracked(out))]
    reschedule(MightPreempt { me: Ghost(on.id()) });
    #[verus_spec(with |= Tracked(out))]
    ()
}

struct MightPreempt {
    me: Ghost<Option<Loc>>,
}

impl Decision for MightPreempt {
    closed spec fn me(&self) -> Option<Loc> {
        self.me@
    }

    closed spec fn exits(&self) -> bool {
        false
    }

    #[verifier::prophetic]
    closed spec fn ready(&self, cur: Option<Loc>, dead: Option<Loc>) -> bool {
        cur == self.me@ && dead is None
    }

    fn decide(&mut self, local_rq: &mut LocalRq<'_>) -> ReschedAction {
        let next_task_opt = local_rq.try_pick_next();
        if let Some(next_task) = next_task_opt {
            ReschedAction::SwitchTo(next_task.clone())
        } else {
            ReschedAction::DoNothing
        }
    }
}

/// Blocks the current task unless `has_unparked()` returns `true`.
///
/// Note that this method may return due to spurious wake events. It's the caller's responsibility
/// to detect them (if necessary).
#[track_caller]
#[verus_spec(
    with
        Tracked(on): Tracked<OnCpu>,
            -> out: Tracked<OnCpu>,
    requires
        on.wf() && on.id() is Some,  // not in the bootstrap context
        has_unparked.requires(()),
    ensures
        out@.wf() && out@.id() == on.id(),
)]
pub(crate) fn park_current<F>(has_unparked: F)
where
    F: Fn() -> bool,
{
    let tracked out: OnCpu;
    #[verus_spec(with Tracked(on) => Tracked(out))]
    reschedule(ParkCurrent { has_unparked, current: None, is_first_try: true, me: Ghost(on.id()) });
    #[verus_spec(with |= Tracked(out))]
    ()
}

struct ParkCurrent<F> {
    has_unparked: F,
    current: Option<Arc<Task>>,
    is_first_try: bool,
    me: Ghost<Option<Loc>>,
}

impl<F: Fn() -> bool> Decision for ParkCurrent<F> {
    closed spec fn me(&self) -> Option<Loc> {
        self.me@
    }

    closed spec fn exits(&self) -> bool {
        false
    }

    #[verifier::prophetic]
    closed spec fn ready(&self, cur: Option<Loc>, dead: Option<Loc>) -> bool {
        &&& self.me@ is Some && dead is None
        &&& self.has_unparked.requires(())
        &&& if self.is_first_try { cur == self.me@ } else { cur is None && arc_id(self.current) == self.me@ }
    }

    fn decide(&mut self, local_rq: &mut LocalRq<'_>) -> ReschedAction {
        let next_task_opt = if self.is_first_try {
            if (self.has_unparked)() {
                return ReschedAction::DoNothing;
            }
            self.is_first_try = false;

            // Note the race conditions: the current task may be woken after the above `has_unparked`
            // check, but before the below `dequeue_current` action, we need to make sure that the
            // wakeup event isn't lost.
            //
            // Currently, for the FIFO and CFS scheduler, `Scheduler::enqueue` will try to lock `local_rq`
            // when the above race condition occurs, so it will wait until we finish calling the
            // `dequeue_current` method and nothing bad will happen. This may need to be revisited
            // after more complex schedulers are introduced.

            let should_pick_next = local_rq.update_current(UpdateFlags::Wait);
            self.current = local_rq.dequeue_current();
            if should_pick_next { Some(local_rq.pick_next()) } else { None }
        } else {
            local_rq.try_pick_next()
        };

        if let Some(next_task) = next_task_opt {
            proof {
                same_task(self.current->0, *next_task);
            }
            if Arc::ptr_eq(self.current.as_ref().unwrap(), next_task) {
                // The current task has been woken and picked as the next runnable task.
                return ReschedAction::DoNothing;
            }
            return ReschedAction::SwitchTo(next_task.clone());
        }

        ReschedAction::Retry
    }
}

/// Unblocks a target task.
pub(crate) fn unpark_target(runnable: Arc<Task>) {
    let preempt_cpu = enqueue(runnable, EnqueueFlags::Wake, Tracked(None));
    if let Some(preempt_cpu_id) = preempt_cpu {
        set_need_preempt(preempt_cpu_id);
    }
}

/// Enqueues a newly built task.
///
/// Note that the new task is not guaranteed to run at once.
#[track_caller]
#[verus_spec(
    with
        Tracked(on): Tracked<OnCpu>,
        Tracked(permit): Tracked<Permit>,
            -> out: Tracked<OnCpu>,
    requires
        on.wf(),
        permit.id() == runnable.id(),
    ensures
        out@.wf() && out@.id() == on.id(),
)]
pub(super) fn run_new_task(runnable: Arc<Task>) {
    // FIXME: remove this check for `SCHEDULER`.
    // Currently OSTD cannot know whether its user has injected a scheduler.
    init_scheduler_if_needed();

    let preempt_cpu = enqueue(runnable, EnqueueFlags::Spawn, Tracked(Some(permit)));
    if let Some(preempt_cpu_id) = preempt_cpu {
        set_need_preempt(preempt_cpu_id);
    }

    let tracked out: OnCpu;
    #[verus_spec(with Tracked(on) => Tracked(out))]
    might_preempt();
    #[verus_spec(with |= Tracked(out))]
    ()
}

/// Dequeues the current task from its runqueue.
///
/// This should only be called if the current is to exit.
#[track_caller]
#[verus_spec(
    with
        Tracked(on): Tracked<OnCpu>,
    requires
        on.wf() && on.id() is Some,
    ensures
        false,
)]
pub(super) fn exit_current() -> ! {
    let tracked out: OnCpu;
    #[verus_spec(with Tracked(on) => Tracked(out))]
    reschedule(ExitCurrent { is_first_try: true, me: Ghost(on.id()) });

    unreachable!()
}

struct ExitCurrent {
    is_first_try: bool,
    me: Ghost<Option<Loc>>,
}

impl Decision for ExitCurrent {
    closed spec fn me(&self) -> Option<Loc> {
        self.me@
    }

    closed spec fn exits(&self) -> bool {
        true
    }

    #[verifier::prophetic]
    closed spec fn ready(&self, cur: Option<Loc>, dead: Option<Loc>) -> bool {
        if self.is_first_try { cur == self.me@ && dead is None } else { cur is None && dead == self.me@ }
    }

    fn decide(&mut self, local_rq: &mut LocalRq<'_>) -> ReschedAction {
        let next_task_opt = if self.is_first_try {
            self.is_first_try = false;
            let should_pick_next = local_rq.update_current(UpdateFlags::Exit);
            let _current = local_rq.dequeue_current();
            if should_pick_next { Some(local_rq.pick_next()) } else { None }
        } else {
            local_rq.try_pick_next()
        };

        if let Some(next_task) = next_task_opt {
            ReschedAction::SwitchTo(next_task.clone())
        } else {
            ReschedAction::Retry
        }
    }
}

/// Yields execution.
#[track_caller]
#[verus_spec(
    with
        Tracked(on): Tracked<OnCpu>,
            -> out: Tracked<OnCpu>,
    requires
        on.wf(),
    ensures
        out@.wf() && out@.id() == on.id(),
)]
pub(super) fn yield_now() {
    let tracked out: OnCpu;
    #[verus_spec(with Tracked(on) => Tracked(out))]
    reschedule(YieldNow { me: Ghost(on.id()) });
    #[verus_spec(with |= Tracked(out))]
    ()
}

struct YieldNow {
    me: Ghost<Option<Loc>>,
}

impl Decision for YieldNow {
    closed spec fn me(&self) -> Option<Loc> {
        self.me@
    }

    closed spec fn exits(&self) -> bool {
        false
    }

    #[verifier::prophetic]
    closed spec fn ready(&self, cur: Option<Loc>, dead: Option<Loc>) -> bool {
        cur == self.me@ && dead is None
    }

    fn decide(&mut self, local_rq: &mut LocalRq<'_>) -> ReschedAction {
        let should_pick_next = local_rq.update_current(UpdateFlags::Yield);
        let next_task_opt = if should_pick_next { Some(local_rq.pick_next()) } else { None };
        if let Some(next_task) = next_task_opt {
            ReschedAction::SwitchTo(next_task.clone())
        } else {
            ReschedAction::DoNothing
        }
    }
}

/// Do rescheduling by acting on the scheduling decision (`ReschedAction`) made by a
/// user-given closure.
///
/// The closure makes the scheduling decision by taking the local runqueue has its input.
#[track_caller]
#[verifier::exec_allows_no_decreases_clause]
#[verifier::loop_isolation(false)]
#[verus_spec(
    with
        Tracked(on): Tracked<OnCpu>,
            -> out: Tracked<OnCpu>,
    requires
        on.wf(),
        f.me() == on.id(),
        f.ready(on.id(), None),
        f.exits() ==> on.id() is Some,
    ensures
        !f.exits(),
        out@.wf() && out@.id() == on.id(),
)]
fn reschedule<F>(mut f: F)
where
    F: Decision,
{
    let ghost f0 = f;
    let tracked OnCpu { cpu, me, permit } = on;
    let tracked mut permits = RqPermits { cur: permit, dead: None };

    // Even if the decision below is `DoNothing`, we should clear this flag. Meanwhile, to avoid
    // race conditions, we should do this before making the decision.
    clear_need_preempt();

    let next_task;
    #[verifier::allow_complex_invariants]
    loop
        invariant_except_break
            f.ready(permit_id(permits.cur), permit_id(permits.dead)),
        invariant
            f.me() == f0.me() && f.exits() == f0.exits(),
            f0.me() == on.id(),
            on.wf() && cpu == on.cpu && me == on.me,
        ensures
            permit_id(permits.cur) == Some(next_task.id()),
            if f0.exits() { permit_id(permits.dead) == on.id() } else {
                permits.dead is None && permit_id(permits.cur) != on.id()
            },
    {
        let action = with_local_rq(&mut f, Tracked(&mut permits));

        match action {
            ReschedAction::DoNothing => {
                let tracked out = OnCpu { cpu, me, permit: permits.cur };
                return #[verus_spec(with |= Tracked(out))] ();
            }
            ReschedAction::Retry => {
                continue;
            }
            ReschedAction::SwitchTo(next) => {
                next_task = next;
                break;
            }
        };
    }

    // `switch_to_task` will spin if it finds that the next task is still running on some CPU core,
    // which guarantees soundness regardless of the scheduler implementation.
    //
    // FIXME: The scheduler decision and context switching are not atomic, which can lead to some
    // strange behavior even if the scheduler is implemented correctly. See "Problem 2" at
    // <https://github.com/asterinas/asterinas/issues/1633> for details.
    let tracked RqPermits { cur, dead } = permits;
    let tracked mut permit = cur.tracked_unwrap();
    // The scheduler cannot have chosen a task that exits: that task has the only permit.
    proof {
        if let Some(d) = &dead {
            permit.differ(d);
        }
    }
    let tracked out: OnCpu;
    #[verus_spec(with Tracked(cpu), Tracked(me), Tracked(permit), Tracked(dead) => Tracked(out))]
    processor::switch_to_task(next_task);
    #[verus_spec(with |= Tracked(out))]
    ()
}

/// Possible actions of a rescheduling.
pub(crate) enum ReschedAction {
    /// Keep running current task and do nothing.
    DoNothing,
    /// Loop until finding a task to swap out the current.
    Retry,
    /// Switch to target task.
    SwitchTo(Arc<Task>),
}

} // verus!
