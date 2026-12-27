// SPDX-License-Identifier: MPL-2.0
#![feature(allocator_api)]
// core/src/process/pid_table.rs:375 PidEntryInner::set_thread
#![allow(dead_code)]
use std::sync::{Arc, Weak};
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(A)]
pub struct ExWeak<T: ?Sized, A: std::alloc::Allocator>(Weak<T, A>);

#[verifier::external_body]
pub struct Thread { x: u8 }

/// The Weak is the sentinel `Weak::new()`.
pub uninterp spec fn dangling<T>(w: Weak<T>) -> bool;

/// WeakIsDangling::is_dangling, `Weak::ptr_eq(self, &Weak::new())`
#[verifier::external_body]
fn is_dangling<T>(w: &Weak<T>) -> (r: bool)
    ensures r == dangling(*w),
{ Weak::ptr_eq(w, &Weak::new()) }

#[verifier::external_body]
fn arc_downgrade<T>(a: &Arc<T>) -> (r: Weak<T>)
    ensures !dangling(r),
{ Arc::downgrade(a) }

// changed: the process, process group and session slots are not used here
struct PidEntryInner { thread: Weak<Thread> }

impl PidEntryInner {
    /// Returns whether the entry still tracks a live thread.
    fn has_live_thread(&self) -> (r: bool)
        ensures r == !dangling(self.thread),
    { !is_dangling(&self.thread) }

    /// Sets the thread reference.
    // NOT established by the callers pid_table.rs:57 (from clone.rs:484) and pid_table.rs:140 (from
    // clone.rs:901, init_proc.rs:92): they need a TID that no thread holds, see result-a.jsonl.
    fn set_thread(&mut self, thread: &Arc<Thread>)
        requires dangling(old(self).thread),
        ensures !dangling(final(self).thread),
    {
        // changed: `debug_assert!(e)` is `let ok = e; assert(ok)`, so Verus must prove it
        let ok = !self.has_live_thread();
        assert(ok);
        self.thread = arc_downgrade(thread);
    }
}

} // verus!
