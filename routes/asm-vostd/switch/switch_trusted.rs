// SPDX-License-Identifier: MPL-2.0
//! Trusted wrappers used by `processor.rs`: operations whose contract needs ghost
//! arguments that the original signature cannot take. Each body is the original code.
use alloc::sync::Arc;
use core::cell::SyncUnsafeCell;

use vstd::prelude::*;

use super::{
    POST_SCHEDULE_HANDLER, PRE_SCHEDULE_HANDLER, Task,
    processor::{CURRENT_TASK_PTR, PREVIOUS_TASK_PTR},
};
use crate::{
    arch::task::{TaskContext, context_switch, first_context_switch, kernel_task_entry_wrapper},
    cpu::local::CpuLocalPtr,
    irq::DisabledLocalIrqGuard,
    specs::{
        arch::asm::{irq::irq_on, token::*},
        task::{cpu_local::CpuLocalPointsTo, switch::*},
    },
};

verus! {

// ---- core and alloc ----

pub assume_specification<T>[ core::mem::forget::<T> ](t: T)
;

pub assume_specification<T>[ core::mem::drop::<T> ](t: T)
;

#[verifier::external_body]
pub(super) fn arc_into_raw(t: Arc<Task>) -> (r: (*const Task, Tracked<RawArc>))
    ensures
        r.0 == r.1@.ptr() && r.0@.addr != 0,
        r.1@.task() == t,
{
    (Arc::into_raw(t), Tracked::assume_new())
}

/// `&*p`.
#[verifier::external_body]
pub(super) unsafe fn task_ref<'a>(p: *const Task, Tracked(a): Tracked<&'a RawArc>) -> (r: &'a Task)
    requires
        a.ptr() == p,
    ensures
        *r == *a.task(),
{
    unsafe { &*p }
}

#[verifier::external_body]
pub(super) unsafe fn arc_from_raw(p: *const Task, Tracked(a): Tracked<RawArc>) -> (r: Arc<Task>)
    requires
        a.ptr() == p,
    ensures
        r == a.task(),
{
    unsafe { Arc::from_raw(p) }
}

/// `SyncUnsafeCell::new` for the context of a new task, which comes with its permit.
#[verifier::external_body]
pub(super) fn new_ctx_cell(v: TaskContext) -> (r: (
    SyncUnsafeCell<TaskContext>,
    Tracked<CellPerm<TaskContext>>,
    Tracked<Permit>,
))
    ensures
        r.1@.id() == cell_id(&r.0) && r.1@.value() == v,
        r.2@.id() == cell_id(&r.0),
{
    (SyncUnsafeCell::new(v), Tracked::assume_new(), Tracked::assume_new())
}

#[verifier::external_body]
pub(super) fn entry_ptr() -> (r: usize)
    ensures
        r == entry_addr(),
{
    kernel_task_entry_wrapper as *const () as usize
}

// ---- CPU-local cells ----

/// `mov gs:[off]` reaches the cell of `p` if we run on its CPU, cannot leave it,
/// and `gs` has the right base.
pub open spec fn local_access(p: CpuLocalPointsTo<*const Task>, h: CpuTok) -> bool {
    p.cpu() == h@.cpu && kernel_ok(h@) && !irq_on(h@)
}

#[verifier::external_body]
pub(super) fn load_current(Tracked(p): Tracked<&CpuLocalPointsTo<*const Task>>, Tracked(h): Tracked<&CpuTok>) -> (r: *const Task)
    requires
        p.id() == current_cell() && local_access(*p, *h),
    ensures
        r == p.value(),
{
    CURRENT_TASK_PTR.load().as_ptr()
}

#[verifier::external_body]
pub(super) fn store_current(v: *const Task, Tracked(p): Tracked<&mut CpuLocalPointsTo<*const Task>>, Tracked(h): Tracked<&CpuTok>)
    requires
        old(p).id() == current_cell() && local_access(*old(p), *h),
    ensures
        final(p).value() == v && final(p).id() == old(p).id() && final(p).cpu() == old(p).cpu(),
{
    CURRENT_TASK_PTR.store(CpuLocalPtr::new(v))
}

#[verifier::external_body]
pub(super) fn load_previous(Tracked(p): Tracked<&CpuLocalPointsTo<*const Task>>, Tracked(h): Tracked<&CpuTok>) -> (r: *const Task)
    requires
        p.id() == previous_cell() && local_access(*p, *h),
    ensures
        r == p.value(),
{
    PREVIOUS_TASK_PTR.load().as_ptr()
}

#[verifier::external_body]
pub(super) fn store_previous(v: *const Task, Tracked(p): Tracked<&mut CpuLocalPointsTo<*const Task>>, Tracked(h): Tracked<&CpuTok>)
    requires
        old(p).id() == previous_cell() && local_access(*old(p), *h),
    ensures
        final(p).value() == v && final(p).id() == old(p).id() && final(p).cpu() == old(p).cpu(),
{
    PREVIOUS_TASK_PTR.store(CpuLocalPtr::new(v))
}

// ---- the switch ----

/// Whoever switches back to `me` obeys the same contract, so the call returns with
/// the tokens of the CPU it returns on. `dead` is our permit if we exit. The machine side is `return_sound`.
#[verifier::external_body]
pub(super) unsafe fn switch_context(
    nxt: *const TaskContext,
    cur: *mut TaskContext,
    Tracked(next): Tracked<Suspended>,
    Tracked(me): Tracked<Running>,
    Tracked(cpu): Tracked<ThisCpu>,
    Tracked(permit): Tracked<Permit>,
    Tracked(dead): Tracked<Option<Permit>>,
) -> (r: Tracked<Arrived>)
    requires
        aims(nxt as *mut TaskContext, next.ctx.id()) && next.wf(),
        next.dead is None && permit.id() == next.ctx.id(),
        aims(cur, me.ctx.id()) && me.is(me.ctx.id()),
        cpu.switching(Some(me.ctx.id()), next.ctx.id()),
        dead matches Some(d) ==> d.id() == me.ctx.id(),
    ensures
        r@.ok(me.ctx.id()),
        dead is None,  // nobody resumes a task that has exited
{
    unsafe { context_switch(nxt, cur) };
    Tracked::assume_new()
}

/// The machine side is `first_sound`.
#[verifier::external_body]
pub(super) unsafe fn first_switch_context(
    nxt: *const TaskContext,
    Tracked(next): Tracked<Suspended>,
    Tracked(cpu): Tracked<ThisCpu>,
    Tracked(permit): Tracked<Permit>,
) -> !
    requires
        aims(nxt as *mut TaskContext, next.ctx.id()) && next.wf(),
        next.dead is None && permit.id() == next.ctx.id(),
        cpu.switching(None, next.ctx.id()),
    ensures
        false,
{
    unsafe { first_context_switch(nxt) };
    // We've switched to the first task on the current CPU.
    unreachable!("`first_context_switch` should never return");
}

// ---- code that is not verified ----

/// `Task::current().unwrap().cloned()`.
#[verifier::external_body]
pub(crate) fn current_cloned() -> Arc<Task> {
    let ptr = super::processor::current_task().unwrap().as_ptr();
    // SAFETY: The current task is always a valid task and it is always contained in an `Arc`.
    unsafe {
        Arc::increment_strong_count(ptr);
        Arc::from_raw(ptr)
    }
}

/// The handler is a client's function. It may change the hardware state, for
/// example load a page table, but runs with interrupts off and stays on this CPU.
#[verifier::external_body]
pub(super) fn run_pre_schedule_handler(irq_guard: &DisabledLocalIrqGuard, Tracked(h): Tracked<&mut CpuTok>)
    requires
        !irq_on(old(h)@),
    ensures
        stayed(old(h)@, final(h)@),
{
    if let Some(handler) = PRE_SCHEDULE_HANDLER.get() {
        handler(irq_guard);
    }
}

#[verifier::external_body]
pub(super) fn run_post_schedule_handler(irq_guard: &DisabledLocalIrqGuard, Tracked(h): Tracked<&mut CpuTok>)
    requires
        !irq_on(old(h)@),
    ensures
        stayed(old(h)@, final(h)@),
{
    if let Some(handler) = POST_SCHEDULE_HANDLER.get() {
        handler(irq_guard);
    }
}

#[verifier::external_body]
pub(super) fn warn_already_running() {
    crate::warn!("Switching to a task already running in the foreground");
}

// The three functions below are still disabled in vostd.

/// `super::atomic_mode::might_sleep`.
#[verifier::external_body]
pub(super) fn might_sleep() {
    unimplemented!()
}

/// `crate::sync::finish_grace_period`.
#[verifier::external_body]
pub(super) unsafe fn finish_grace_period() {
    unimplemented!()
}

/// `task.kstack.flush_tlb(irq_guard)`. The stack is not a field yet.
#[verifier::external_body]
pub(super) fn flush_kstack_tlb(task: &Task, irq_guard: &DisabledLocalIrqGuard) {
    unimplemented!()
}

} // verus!
