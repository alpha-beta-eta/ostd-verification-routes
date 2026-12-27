// What can be proved about OSTD's scheduling framework without the kernel's scheduler?
// A small sequential MODEL of ostd/src/task/{processor.rs, scheduler/mod.rs}, not the real code:
// tasks are numbers, CPUs take turns, `switched_to_cpu` is a bool per task, sleeping is left out.
use vstd::prelude::*;
verus! {

// ---- 1. OSTD alone: for ANY scheduler, no task runs on two CPUs at once -------------------

/// The kernel's scheduler as OSTD sees it: no contract at all.
pub trait AnyScheduler { fn pick_next(&mut self, cpu: usize) -> (r: Option<usize>); }

/// `on_cpu[t]` is Task::switched_to_cpu, `cur[c]` is CURRENT_TASK_PTR of CPU c.
pub struct Cpus { pub on_cpu: Vec<bool>, pub cur: Vec<Option<usize>> }

impl Cpus {
    pub open spec fn inv(self) -> bool {
        &&& forall|c: int| 0 <= c < self.cur.len() ==> (#[trigger] self.cur[c] matches Some(t) ==> t < self.on_cpu.len() && self.on_cpu[t as int])
        &&& self.exclusive()
    }
    /// The safety invariant stated in scheduler/mod.rs: a task runs on at most one CPU at a time.
    pub open spec fn exclusive(self) -> bool {
        forall|c: int, d: int| 0 <= c < d < self.cur.len() ==> (#[trigger] self.cur[c]) is None || self.cur[c] != #[trigger] self.cur[d]
    }
    /// processor.rs, switch_to_task: the flag of the next task is taken before the switch and the flag of the
    /// previous one is released after it. The real code spins while the flag is taken; here the switch is refused.
    pub fn reschedule(&mut self, cpu: usize, s: &mut dyn AnyScheduler) -> (switched: bool)
        requires old(self).inv(), cpu < old(self).cur.len(),
        ensures final(self).inv(), final(self).cur.len() == old(self).cur.len(),
    {
        let Some(next) = s.pick_next(cpu) else { return false; };
        if next >= self.on_cpu.len() { return false; } // an Arc<Task> always exists; numbers need a check
        if self.on_cpu[next] { return false; }
        self.on_cpu.set(next, true);
        let prev = self.cur[cpu];
        self.cur.set(cpu, Some(next));
        if let Some(p) = prev { self.on_cpu.set(p, false); }
        true
    }
}

// ---- 2. ... but nothing about progress: a scheduler that starves task 1 is accepted ---------

pub struct Starve;
impl AnyScheduler for Starve { fn pick_next(&mut self, cpu: usize) -> (r: Option<usize>) ensures r == Some(0usize) { Some(0) } }

pub fn starved(rounds: u32) -> (c: Cpus)
    ensures c.inv(), c.cur[0] != Some(1usize), !c.on_cpu[1],
{
    let mut c = Cpus { on_cpu: vec![false, false], cur: vec![None] };
    let mut s = Starve;
    let mut i = 0;
    while i < rounds
        invariant c.inv(), c.cur.len() == 1, c.on_cpu.len() == 2, c.cur[0] != Some(1usize), !c.on_cpu[1],
        decreases rounds - i,
    {
        // reschedule() on a concrete scheduler, so that what it picks is known here.
        let next = s.pick_next(0).unwrap();
        if !c.on_cpu[next] { c.on_cpu.set(next, true); let p = c.cur[0]; c.cur.set(0, Some(next)); if let Some(q) = p { c.on_cpu.set(q, false); } }
        i += 1;
    }
    c
}

// ---- 3. With a contract on the trait, OSTD's side proves progress ---------------------------

/// What the kernel must prove about its scheduler (single CPU, no sleeping): a round-robin order.
pub trait FairScheduler {
    spec fn queue(&self) -> Seq<usize>;
    fn pick_next(&mut self) -> (r: usize)
        requires old(self).queue().len() > 0,
        ensures r == old(self).queue()[0], final(self).queue() == old(self).queue().drop_first().push(r);
}

/// A task at position `k` of the queue runs after at most k + 1 reschedules, whatever the scheduler is.
pub fn runs_eventually(s: &mut dyn FairScheduler, k: usize) -> (last: usize)
    requires k < old(s).queue().len(),
    ensures last == old(s).queue()[k as int],
{
    let ghost q = old(s).queue();
    let mut i: usize = 0;
    while i < k
        invariant i <= k < q.len(), s.queue().len() == q.len(), forall|j: int| 0 <= j < q.len() - i ==> s.queue()[j] == q[j + i],
        decreases k - i,
    { s.pick_next(); i += 1; }
    s.pick_next()
}

/// ---- 4. The kernel's side: a concrete scheduler meets the contract, proved without OSTD ----
pub struct Fifo { pub q: Vec<usize> }
impl FairScheduler for Fifo {
    closed spec fn queue(&self) -> Seq<usize> { self.q@ }
    fn pick_next(&mut self) -> (r: usize) {
        let r = self.q.remove(0); self.q.push(r);
        assert(self.q@ =~= old(self).q@.drop_first().push(r));
        r
    }
}
impl Fifo { pub fn new(q: Vec<usize>) -> (r: Self) ensures r.queue() == q@ { Fifo { q } } }

pub fn joined() {
    let mut f = Fifo::new(vec![7, 8, 9]);
    let r = runs_eventually(&mut f, 2);
    assert(r == 9);
}
}
