// SPDX-License-Identifier: MPL-2.0
use alloc::sync::Arc;
use core::ptr::NonNull;

use vstd::{atomic_ghost::*, atomic_with_ghost, modes::tracked_swap, prelude::*, resource::Loc};

use super::{Task, switch_trusted::*};
use crate::{
    cpu::local::CpuLocalPtr,
    cpu_local_cell,
    irq::{DisabledLocalIrqGuard, guard},
    specs::{
        arch::asm::{irq::irq_on, token::*},
        task::switch::*,
    },
};

cpu_local_cell! {
    /// The `Arc<Task>` (casted by [`Arc::into_raw`]) that is the current task.
    pub(super) static CURRENT_TASK_PTR: CpuLocalPtr<Task> = CpuLocalPtr::null();
    /// The previous task on the processor before switching to the current task.
    /// It is used for delayed resource release since it would be the current
    /// task's job to recycle the previous resources.
    pub(super) static PREVIOUS_TASK_PTR: CpuLocalPtr<Task> = CpuLocalPtr::null();
}

/// Returns a pointer to the current task running on the processor.
///
/// It returns `None` if the function is called in the bootstrap context.
pub(super) fn current_task() -> Option<NonNull<Task>> {
    NonNull::new(CURRENT_TASK_PTR.load().as_ptr().cast_mut())
}

verus! {

/// Calls this function to switch to other task
///
/// If current task is none, then it will use the default task context and it
/// will not return to this function again.
///
/// # Panics
///
/// This function will panic if called while holding preemption locks or with
/// local IRQ disabled.
///
/// # Verified Properties
/// ## Preconditions
/// - The caller has the right to run `next_task`, which is not the current task
///   (the function would spin forever with interrupts off).
/// - `me` is the running task, or `None` in the bootstrap context.
/// - `dead` is its own permit if the call comes from `exit_current`.
/// ## Postconditions
/// The call does not return to a task that has exited. Any other task runs again,
/// with interrupts on, on the CPU whose resources it gets back, which may be
/// another one than before.
#[track_caller]
#[verus_spec(
    with
        Tracked(cpu): Tracked<ThisCpu>,
        Tracked(me): Tracked<Option<Running>>,
        Tracked(permit): Tracked<Permit>,
        Tracked(dead): Tracked<Option<Permit>>,
            -> out: Tracked<OnCpu>,
    requires
        permit.id() == next_task.id(),
        cpu.runs(match me { None => None, Some(m) => Some(m.ctx.id()) }),
        me matches Some(m) ==> m.is(m.ctx.id()) && m.ctx.id() != next_task.id(),
        dead matches Some(d) ==> me matches Some(m) && d.id() == m.ctx.id(),
    ensures
        dead is None,
        me matches Some(m) && out@.id() == Some(m.ctx.id()) && out@.wf(),
        irq_on(out@.cpu.hart()),
)]
pub(super) fn switch_to_task(next_task: Arc<Task>) {
    might_sleep();

    // SAFETY: RCU read-side critical sections disables preemption. By the time
    // we reach this point, we have already checked that preemption is enabled.
    unsafe {
        finish_grace_period();
    }

    let tracked mut me = me;
    let tracked ThisCpu { core, current: old_ref, previous: _ } = cpu;
    let tracked (handle, mut locals) = core.tracked_open();
    let tracked mut next_susp: Suspended;
    #[verus_spec(with Tracked(Some(&mut locals.hart)))]
    let irq_guard = guard::disable_local();
    let tracked cpu = ThisCpu::regroup(handle, locals, old_ref);
    let tracked ThisCpu { core, current: old_ref, previous: _ } = cpu;
    let tracked (handle, mut locals) = core.tracked_open();

    #[verus_spec(with Tracked(&mut locals.hart) => Tracked(next_susp))]
    before_switching_to(&next_task, &irq_guard);
    // A task that has exited left its permit there, but we have the only one.
    let tracked mut permit = permit;
    proof {
        if let Some(d) = &next_susp.dead {
            permit.differ(d);
        }
    }

    // `before_switching_to` guarantees that from now on, and while the next task is running on the
    // CPU, its context can be used exclusively.
    let next_task_ctx_ptr = next_task.ctx().get().cast_const();

    let ghost next_id = next_task.id();
    let current_task_ptr = load_current(Tracked(&locals.current), Tracked(&locals.hart));
    let (next_task_ptr, Tracked(next_ref)) = arc_into_raw(next_task);
    store_current(next_task_ptr, Tracked(&mut locals.current), Tracked(&locals.hart));
    // Was a `debug_assert!`.
    proof { assert(locals.previous.value()@.addr == 0); }
    store_previous(current_task_ptr, Tracked(&mut locals.previous), Tracked(&locals.hart));

    // We must disable IRQs when switching, see `after_switching_to`.
    core::mem::forget(irq_guard);

    let tracked mut core = handle.tracked_restore(locals);
    proof {
        if !core.is_idle() {
            core.tracked_schedule_out();
        }
        core.tracked_schedule_in(next_id);
    }
    let tracked cpu = ThisCpu { core, current: Some(next_ref), previous: old_ref };

    let current_task_ctx_ptr = if !current_task_ptr.is_null() {
        // SAFETY: The pointer is set by `switch_to_task` and is guaranteed to be
        // built with `Arc::into_raw`. It will only be dropped as a previous task,
        // so its reference will be valid until `after_switching_to`.
        let current_task = unsafe { task_ref(current_task_ptr, Tracked(cpu.previous.tracked_borrow())) };
        // Until `after_switching_to`, the task's context is alive and can be exclusively used.
        current_task.ctx.get()
    } else {
        // SAFETY:
        // 1. We have exclusive access to the next context (see above).
        // 2. The next context is valid (because it is either correctly initialized or written by a
        //    previous `context_switch`).
        unsafe { first_switch_context(next_task_ctx_ptr, Tracked(next_susp), Tracked(cpu), Tracked(permit)) }
    };

    // SAFETY:
    // 1. We have exclusive access to both the current context and the next context (see above).
    // 2. The next context is valid (because it is either correctly initialized or written by a
    //    previous `context_switch`).
    let Tracked(arrived) = unsafe {
        // This function may not return, for example, when the current task exits. So make sure
        // that all variables on the stack can be forgotten without causing resource leakage.
        switch_context(
            next_task_ctx_ptr,
            current_task_ctx_ptr,
            Tracked(next_susp),
            Tracked(me.tracked_unwrap()),
            Tracked(cpu),
            Tracked(permit),
            Tracked(dead),
        )
    };

    let ghost t = arrived.me.ctx.id();
    let tracked out: OnCpu;
    // SAFETY: The task is just switched back, `after_switching_to` hasn't been called yet.
    unsafe {
        #[verus_spec(with Tracked(arrived), Ghost(t) => Tracked(out))]
        after_switching_to();
    }

    #[verus_spec(with |= Tracked(out))]
    ()
}

/// Takes the next task's context out of `switched_to_cpu`. It may spin forever.
#[verifier::exec_allows_no_decreases_clause]
#[verus_spec(
    with
        Tracked(hart): Tracked<&mut CpuTok>,
            -> out: Tracked<Suspended>,
    requires
        !irq_on(old(hart)@),
    ensures
        stayed(old(hart)@, final(hart)@),
        out@.wf() && out@.ctx.id() == next_task.id(),
)]
fn before_switching_to(next_task: &Task, irq_guard: &DisabledLocalIrqGuard) {
    run_pre_schedule_handler(irq_guard, Tracked(hart));

    // Ensure that the mapping to the kernel stack is valid.
    flush_kstack_tlb(next_task, irq_guard);

    let tracked mut got: Option<Suspended> = None;
    proof {
        use_type_invariant(next_task);
    }
    // Ensure that we are not switching to a task that is already running.
    loop
        invariant_except_break
            got is None,
        invariant
            next_task.wf(),
        ensures
            got matches Some(s) && s.wf() && s.ctx.id() == next_task.id(),
    {
        let res = atomic_with_ghost!(&next_task.switched_to_cpu => compare_exchange(false, true);
            ghost g => { tracked_swap(&mut got, &mut g); });
        if !res.is_err() {
            break;
        }
        warn_already_running();
        core::hint::spin_loop();
    }

    let tracked susp = got.tracked_unwrap();
    #[verus_spec(with |= Tracked(susp))]
    ()
}

/// Does cleanups after switching to a task.
///
/// # Safety
///
/// This function must be called only once after switching to a task, before local IRQs
/// are re-enabled.
///
/// Verified: that is what the linear `Arrived` says.
#[verus_spec(
    with
        Tracked(arrived): Tracked<Arrived>,
        Ghost(t): Ghost<Loc>,
            -> out: Tracked<OnCpu>,
    requires
        arrived.ok(t),
    ensures
        out@.wf() && out@.id() == Some(t),
        irq_on(out@.cpu.hart()),
)]
pub(super) unsafe fn after_switching_to() {
    let tracked Arrived { cpu, me, previous: prev_susp, permit } = arrived;
    let tracked ThisCpu { core, current: cur_ref, previous: prev_ref } = cpu;
    let tracked (handle, mut locals) = core.tracked_open();
    // SAFETY: `switch_to_task` leaves IRQs disabled and forgets its guard. This function
    // takes over re-enabling them once the scheduling cleanup is complete.
    let irq_guard = unsafe {
        #[verus_spec(with Tracked(&locals.hart))]
        DisabledLocalIrqGuard::assume_disabled()
    };

    // Release the previous task.
    let prev = load_previous(Tracked(&locals.previous), Tracked(&locals.hart));
    let prev = if !prev.is_null() {
        store_previous(core::ptr::null(), Tracked(&mut locals.previous), Tracked(&locals.hart));

        // SAFETY: The pointer is set by `switch_to_task` and is guaranteed to
        // be built with `Arc::into_raw`. We couldn't do it twice since we set
        // it to NULL after the read.
        let prev_task = unsafe { arc_from_raw(prev, Tracked(prev_ref.tracked_unwrap())) };

        proof {
            use_type_invariant(&*prev_task);
        }
        // Allows it to be switched on a CPU again, if anyone wants to.
        atomic_with_ghost!(&prev_task.switched_to_cpu => store(false);
            ghost g => { g = Some(prev_susp.tracked_unwrap()); });

        Some(prev_task)
    } else {
        None
    };

    run_post_schedule_handler(&irq_guard, Tracked(&mut locals.hart));

    // Was `drop(irq_guard)`.
    #[verus_spec(with Tracked(&mut locals.hart))]
    irq_guard.release();
    let tracked cpu = ThisCpu::regroup(handle, locals, cur_ref);

    // It was forgotten using `Arc::into_raw` at `switch_to_task`.
    // We drop it after enabling the IRQ in case dropping user-provided
    // resources would violate the atomic mode.
    drop(prev);

    let tracked out = OnCpu { cpu, me: Some(me), permit: Some(permit) };
    #[verus_spec(with |= Tracked(out))]
    ()
}

// ---- still disabled in vostd: how it uses the contract ----

/// `kernel_task_entry` without the call of the task's function: a new task arrives like
/// one that returns, and never comes back.
#[verus_spec(
    with
        Tracked(arrived): Tracked<Arrived>,
        Ghost(t): Ghost<Loc>,
    requires
        arrived.ok(t),
    ensures
        false,
)]
fn enter_new_task() -> ! {
    let tracked out: OnCpu;
    unsafe {
        #[verus_spec(with Tracked(arrived), Ghost(t) => Tracked(out))]
        after_switching_to();
    }
    #[verus_spec(with Tracked(out))]
    super::scheduler::exit_current()
}

} // verus!
