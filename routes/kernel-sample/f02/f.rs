// SPDX-License-Identifier: MPL-2.0
// core/src/ipc/semaphore/system_v/sem.rs:361 update_pending_alter
#![allow(dead_code, unused_variables)]
use vstd::prelude::*;

verus! {

pub const SEMVMX: i32 = 32767;

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Status { Normal, Pending, Removed, ErrWouldBlock, ErrValRange }

pub struct SemBuf { pub sem_num: u16, pub sem_op: i16, pub sem_flags: i16 }
pub struct Semaphore { pub val: i32, pub latest_modified_pid: u32 }

// ===== trusted environment =====
/// The `status` and `waker` fields of PendingOp (an atomic and an Arc<Waker>).
#[verifier::external_body]
pub struct StatusAndWaker { s: std::sync::atomic::AtomicU16 }

pub struct PendingOp { pub sops: Vec<SemBuf>, pub status: StatusAndWaker, pub pid: u32 }

impl PendingOp {
    #[verifier::external_body]
    pub fn set_status(&self, status: Status) { unimplemented!() }
}

/// alloc's LinkedList, seen as a sequence.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct LinkedList<T> { l: std::collections::LinkedList<T> }

impl<T> View for LinkedList<T> {
    type V = Seq<T>;
    uninterp spec fn view(&self) -> Seq<T>;
}

/// alloc's CursorMut: `pos` is the index of the current element; `pos == len` is the ghost element.
#[verifier::reject_recursive_types(T)]
pub struct CursorMut<'a, T> { pub list: &'a mut LinkedList<T>, pub pos: Ghost<int> }

impl<T> LinkedList<T> {
    #[verifier::external_body]
    pub fn cursor_front_mut<'a>(&'a mut self) -> (c: CursorMut<'a, T>)
        ensures c.list@ == old(self)@, c.pos@ == 0, *final(c.list) == *final(self),
    { unimplemented!() }

    #[verifier::external_body]
    pub fn append(&mut self, other: &mut LinkedList<T>)
        ensures final(self)@ == old(self)@ + old(other)@, final(other)@ == Seq::<T>::empty(),
    { unimplemented!() }

    #[verifier::external_body]
    pub fn front(&self) -> (r: Option<&T>)
        ensures r is Some <==> self@.len() > 0, r is Some ==> *r->0 == self@[0],
    { unimplemented!() }
}

impl<'a, T> CursorMut<'a, T> {
    pub open spec fn inv(self) -> bool { 0 <= self.pos@ <= self.list@.len() }

    /// `current` is None exactly at the ghost element.
    #[verifier::external_body]
    pub fn current(&mut self) -> (r: Option<&mut T>)
        requires old(self).inv(),
        ensures
            final(self).pos@ == old(self).pos@,
            *final(final(self).list) == *final(old(self).list),
            match r {
                Some(e) => old(self).pos@ < old(self).list@.len() && *e == old(self).list@[old(self).pos@]
                    && final(self).list@ == old(self).list@.update(old(self).pos@, *final(e)),
                None => old(self).pos@ == old(self).list@.len() && final(self).list@ == old(self).list@,
            },
    { unimplemented!() }

    /// Only called on an element here; from the ghost element the real cursor wraps to the front.
    #[verifier::external_body]
    pub fn move_next(&mut self)
        requires old(self).inv(),
        ensures
            final(self).list@ == old(self).list@,
            *final(final(self).list) == *final(old(self).list),
            final(self).pos@ == (if old(self).pos@ == old(self).list@.len() { 0 } else { old(self).pos@ + 1 }),
    { unimplemented!() }

    /// Unlinks the current element; the cursor then points to the next one. None at the ghost element.
    #[verifier::external_body]
    pub fn remove_current_as_list(&mut self) -> (r: Option<LinkedList<T>>)
        requires old(self).inv(),
        ensures
            final(self).pos@ == old(self).pos@,
            *final(final(self).list) == *final(old(self).list),
            match r {
                Some(l) => old(self).pos@ < old(self).list@.len() && l@ == seq![old(self).list@[old(self).pos@]]
                    && final(self).list@ == old(self).list@.remove(old(self).pos@),
                None => old(self).pos@ == old(self).list@.len() && final(self).list@ == old(self).list@,
            },
    { unimplemented!() }
}

// ===== invariant of SemSetInner =====
/// Checked by PendingOp::new (sem.rs:67, called at sem.rs:213 with sems.len()) and check_dup_sops (sem.rs:187).
pub open spec fn op_ok(op: PendingOp, n: int) -> bool {
    &&& forall|i: int| 0 <= i < op.sops@.len() ==> (#[trigger] op.sops@[i]).sem_num < n
    &&& forall|i: int, j: int| 0 <= i < j < op.sops@.len() && (#[trigger] op.sops@[i]).sem_op != 0
            ==> op.sops@[i].sem_num != (#[trigger] op.sops@[j]).sem_num
}
pub open spec fn ops_ok(l: Seq<PendingOp>, n: int) -> bool {
    forall|i: int| 0 <= i < l.len() ==> op_ok(#[trigger] l[i], n)
}
/// Values start at 0 (sem_set.rs:248), and setval checks the range (sem_set.rs:165).
pub open spec fn sems_ok(s: Seq<Semaphore>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> 0 <= (#[trigger] s[i]).val <= SEMVMX
}

// ===== callees (sem.rs:447 and sem.rs:398) =====
/// Takes `&mut PendingOp` but does not write to it. A blocked or failed operation changes no semaphore;
/// a successful one passed `blocker`, so every new value is in 0..=SEMVMX.
#[verifier::external_body]
fn perform_atomic_semop(sems: &mut [Semaphore], pending_op: &mut PendingOp) -> (r: Option<Status>)
    requires op_ok(*old(pending_op), old(sems)@.len() as int), sems_ok(old(sems)@),
    ensures
        final(sems)@.len() == old(sems)@.len(), sems_ok(final(sems)@),
        *final(pending_op) == *old(pending_op),
{ unimplemented!() }

#[verifier::external_body]
fn do_smart_wakeup_zero(sems: &mut [Semaphore], pending_const: &mut LinkedList<PendingOp>, pending_op: &PendingOp,
    wake_queue: &mut LinkedList<PendingOp>)
    requires
        op_ok(*pending_op, old(sems)@.len() as int), sems_ok(old(sems)@),
        ops_ok(old(pending_const)@, old(sems)@.len() as int),
    ensures
        final(sems)@.len() == old(sems)@.len(), sems_ok(final(sems)@),
        ops_ok(final(pending_const)@, old(sems)@.len() as int),
{ unimplemented!() }

// ===== the function =====
#[must_use]
pub fn update_pending_alter(
    sems: &mut [Semaphore],
    pending_alter: &mut LinkedList<PendingOp>,
    pending_const: &mut LinkedList<PendingOp>,
    wake_queue: &mut LinkedList<PendingOp>,
) -> bool
    // Callers sem.rs:348 and sem_set.rs:185 pass the three fields of one locked SemSetInner.
    requires
        sems_ok(old(sems)@),
        ops_ok(old(pending_alter)@, old(sems)@.len() as int),
        ops_ok(old(pending_const)@, old(sems)@.len() as int),
    ensures
        final(sems)@.len() == old(sems)@.len(),
        sems_ok(final(sems)@),
        ops_ok(final(pending_alter)@, old(sems)@.len() as int),
        ops_ok(final(pending_const)@, old(sems)@.len() as int),
{
    let mut has_completed = false;
    let ghost n = sems@.len() as int;

    let mut cursor = pending_alter.cursor_front_mut();
    while let Some(alter_op) = cursor.current()
        invariant
            n == old(sems)@.len(), sems@.len() == n, sems_ok(sems@),
            cursor.inv(), ops_ok(cursor.list@, n), ops_ok(pending_const@, n),
            *final(cursor.list) == *after_borrow(pending_alter),
        decreases cursor.list@.len(), cursor.list@.len() - cursor.pos@,
    {
        let Some(status) = perform_atomic_semop(sems, alter_op) else {
            cursor.move_next();
            continue;
        };
        alter_op.set_status(status);

        let mut alter_op = cursor.remove_current_as_list().unwrap();
        if status != Status::Normal {
            wake_queue.append(&mut alter_op);
            continue;
        }
        has_completed = true;

        do_smart_wakeup_zero(sems, pending_const, alter_op.front().unwrap(), wake_queue);
        wake_queue.append(&mut alter_op);

        // Retry from the beginning since we've performed some alteration.
        cursor = pending_alter.cursor_front_mut();
    }

    has_completed
}

} // verus!
