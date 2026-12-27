// SPDX-License-Identifier: MPL-2.0
// core/src/thread/work_queue/mod.rs:95 submit_work_item
#![allow(dead_code)]
use std::sync::Arc;
use vstd::prelude::*;

verus! {

// ===== trusted environment =====
/// spin::Once
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Once<T> { v: std::sync::OnceLock<T> }

/// `call_once` has returned before the verified function starts. A Once never goes back.
pub uninterp spec fn completed<T>(o: Once<T>) -> bool;

impl<T> Once<T> {
    #[verifier::external_body]
    pub const fn new() -> Self { Once { v: std::sync::OnceLock::new() } }
    #[verifier::external_body]
    pub fn get(&self) -> (r: Option<&T>)
        ensures completed(*self) ==> r is Some,
    { self.v.get() }
}

#[verifier::external_body]
pub struct WorkItem { x: u8 }
#[verifier::external_body]
pub struct WorkQueue { x: u8 }
impl WorkQueue {
    /// mod.rs:149, no panic: an atomic, a push on an intrusive list, a wake-up.
    #[verifier::external_body]
    pub fn enqueue(&self, work_item: Arc<WorkItem>) -> bool { unimplemented!() }
}

/// `work_queue::init_in_first_kthread` (mod.rs:203) has returned.
pub uninterp spec fn queues_initialized() -> bool;

/// changed: stands for `Once::new()` in the two statics; `ensures` is the meaning of `queues_initialized`.
#[verifier::external_body]
const fn new_queue_once() -> (r: Once<Arc<WorkQueue>>)
    ensures queues_initialized() ==> completed(r),
{ Once::new() }

exec static WORKQUEUE_GLOBAL_NORMAL: Once<Arc<WorkQueue>>
    ensures queues_initialized() ==> completed(WORKQUEUE_GLOBAL_NORMAL)
{ new_queue_once() }
exec static WORKQUEUE_GLOBAL_HIGH_PRI: Once<Arc<WorkQueue>>
    ensures queues_initialized() ==> completed(WORKQUEUE_GLOBAL_HIGH_PRI)
{ new_queue_once() }

pub enum WorkPriority { High, Normal }

/// Submits a work item to a global work queue.
pub fn submit_work_item(work_item: Arc<WorkItem>, work_priority: WorkPriority) -> bool
    // Set by work_queue::init_in_first_kthread; see result-a.jsonl for the callers.
    requires queues_initialized(),
{
    match work_priority {
        WorkPriority::High => WORKQUEUE_GLOBAL_HIGH_PRI
            .get()
            .unwrap()
            .enqueue(work_item.clone()),
        WorkPriority::Normal => WORKQUEUE_GLOBAL_NORMAL
            .get()
            .unwrap()
            .enqueue(work_item.clone()),
    }
}

} // verus!
