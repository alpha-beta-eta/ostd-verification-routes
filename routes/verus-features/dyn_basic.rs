use vstd::prelude::*;
verus! {
pub trait Sched { spec fn len(&self) -> nat; fn count(&self) -> (r: usize) ensures r == self.len(); fn inc(&mut self) ensures final(self).len() == old(self).len() + 1; }
pub fn use_ref(s: &dyn Sched) -> (r: usize) ensures r == s.len() { s.count() }
}
