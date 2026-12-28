// SPDX-License-Identifier: MPL-2.0
//! `FifoRunQueue` of `fifo_scheduler.rs`, to show that the contract of `LocalRunQueue`
//! can be met. Not verified: that `enqueue` never gets a task twice, which the original
//! ensures with `task.cpu()`.
use alloc::{collections::VecDeque, sync::Arc};

use vstd::prelude::*;

use super::{LocalRunQueue, UpdateFlags, local_rq::same_arc};

verus! {

struct FifoRunQueue<T> {
    current: Option<Arc<T>>,
    queue: VecDeque<Arc<T>>,
}

impl<T> FifoRunQueue<T> {
    fn new() -> (r: Self)
        ensures
            r.inv() && r.cur() is None && !r.can_pick(),
    {
        Self { current: None, queue: VecDeque::new() }
    }

    /// The part of `enqueue` under the lock.
    fn push(&mut self, runnable: Arc<T>)
        requires
            old(self).inv(),
            old(self).cur() matches Some(c) ==> differ(c, runnable),
            forall|t: Arc<T>| old(self).queued(t) ==> differ(t, runnable),
        ensures
            final(self).inv() && final(self).can_pick() && final(self).cur() == old(self).cur(),
    {
        proof {
            assert forall|i: int| 0 <= i < self.queue@.len() implies differ(#[trigger] self.queue@[i], runnable) by {
                assert(self.queued(self.queue@[i]));
            }
        }
        self.queue.push_back(runnable);
    }
}

spec fn differ<T>(a: Arc<T>, b: Arc<T>) -> bool {
    !same_arc(a, b) && !same_arc(b, a)
}

impl<T> LocalRunQueue<T> for FifoRunQueue<T> {
    closed spec fn inv(&self) -> bool {
        &&& forall|i: int, j: int| 0 <= i < self.queue@.len() && 0 <= j < self.queue@.len() && i != j
            ==> differ(#[trigger] self.queue@[i], #[trigger] self.queue@[j])
        &&& self.current matches Some(c) ==> forall|i: int|
            0 <= i < self.queue@.len() ==> differ(c, #[trigger] self.queue@[i])
    }

    closed spec fn cur(&self) -> Option<Arc<T>> {
        self.current
    }

    closed spec fn can_pick(&self) -> bool {
        self.queue@.len() > 0
    }

    closed spec fn queued(&self, t: Arc<T>) -> bool {
        self.queue@.contains(t)
    }

    fn current(&self) -> Option<&Arc<T>> {
        self.current.as_ref()
    }

    fn update_current(&mut self, flags: UpdateFlags) -> bool {
        match flags {
            UpdateFlags::Tick => false,
            UpdateFlags::Wait | UpdateFlags::Yield | UpdateFlags::Exit => self.queue.len() != 0,
        }
    }

    fn try_pick_next(&mut self) -> Option<&Arc<T>> {
        let ghost q = self.queue@;
        let next_task = match self.queue.pop_front() {
            Some(t) => t,
            None => return None,
        };
        proof {
            assert(q.contains(q[0]));
            assert forall|i: int| 0 <= i < self.queue@.len() implies self.queue@[i] == q[i + 1] by {}
            assert forall|t: Arc<T>| self.queue@.contains(t) implies q.contains(t) by {
                let i = choose|i: int| 0 <= i < self.queue@.len() && self.queue@[i] == t;
                assert(q[i + 1] == t);
            }
        }
        let ghost q1 = self.queue@;
        let prev = self.current.take();
        self.current = Some(next_task);
        if let Some(prev_task) = prev {
            self.queue.push_back(prev_task);
            proof {
                assert forall|t: Arc<T>| self.queue@.contains(t) implies q.contains(t) || t == prev_task by {
                    let i = choose|i: int| 0 <= i < self.queue@.len() && self.queue@[i] == t;
                    if i < q1.len() {
                        assert(q1[i] == t && q1.contains(t));
                    }
                }
            }
        }
        self.current.as_ref()
    }

    fn dequeue_current(&mut self) -> Option<Arc<T>> {
        self.current.take()
    }
}

} // verus!
