// SPDX-License-Identifier: MPL-2.0
// Verus proof of P1-P3 (../SPEC.md) for ../range_lock_core.rs.
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

fn main() {}

verus! {

// ===== spec =====
pub open spec fn min(a: int, b: int) -> int { if a <= b { a } else { b } }
pub open spec fn max(a: int, b: int) -> int { if a >= b { a } else { b } }

impl FileRange {
    pub closed spec fn s(self) -> int { self.start as int }
    pub closed spec fn e(self) -> int { self.end as int }
}

impl RangeLock {
    pub closed spec fn own(self) -> RangeLockOwner { self.owner }
    pub closed spec fn ty(self) -> RangeLockType { self.type_ }
    pub closed spec fn s(self) -> int { self.range.s() }
    pub closed spec fn e(self) -> int { self.range.e() }
    pub open spec fn covers(self, o: RangeLockOwner, x: int) -> bool {
        self.own() == o && self.s() <= x < self.e()
    }
}

/// `at(L, o, x)` of SPEC.md.
pub open spec fn at(l: Seq<RangeLock>, o: RangeLockOwner, x: int) -> Option<RangeLockType> {
    if exists|i: int| 0 <= i < l.len() && (#[trigger] l[i]).covers(o, x) {
        Some(l[choose|i: int| 0 <= i < l.len() && (#[trigger] l[i]).covers(o, x)].ty())
    } else {
        None
    }
}

pub open spec fn i1(l: Seq<RangeLock>) -> bool {
    forall|i: int| 0 <= i < l.len() ==> (#[trigger] l[i]).s() < l[i].e()
}
pub open spec fn i2(l: Seq<RangeLock>) -> bool {
    forall|i: int, j: int, k: int| 0 <= i < j < k < l.len() && (#[trigger] l[i]).own() == (#[trigger] l[k]).own()
        ==> (#[trigger] l[j]).own() == l[i].own()
}
pub open spec fn i3(l: Seq<RangeLock>) -> bool {
    forall|i: int, j: int| 0 <= i && j == i + 1 && j < l.len() && (#[trigger] l[i]).own() == (#[trigger] l[j]).own()
        ==> l[i].e() <= l[j].s() && (l[i].ty() == l[j].ty() ==> l[i].e() < l[j].s())
}
pub open spec fn i4(l: Seq<RangeLock>) -> bool {
    forall|i: int| 0 <= i < l.len() ==> (#[trigger] l[i]).ty() != RangeLockType::Unlock
}
pub open spec fn inv(l: Seq<RangeLock>) -> bool { i1(l) && i2(l) && i3(l) && i4(l) }

/// Contract of `overlap_with`.
pub open spec fn overlap_spec(s: int, e: int, os: int, oe: int) -> Option<OverlapWith> {
    if s >= oe || e <= os { None }
    else if s <= os && e < oe { Some(OverlapWith::ToLeft) }
    else if s > os && e < oe { Some(OverlapWith::InMiddle) }
    else if s > os && e >= oe { Some(OverlapWith::ToRight) }
    else { Some(OverlapWith::Includes) }
}

// ===== code under test =====
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FileRange { start: usize, end: usize }

pub enum FileRangeChange { Same, Expanded, Shrunk }

pub enum OverlapWith { ToLeft, ToRight, InMiddle, Includes }

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum RangeLockType { ReadLock = 0, WriteLock = 1, Unlock = 2 }

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub struct RangeLockOwner(pub usize);

#[derive(Clone)]
pub struct RangeLock { owner: RangeLockOwner, type_: RangeLockType, range: FileRange }

impl FileRange {
    pub fn new(start: usize, end: usize) -> (r: Result<Self, ()>)
        ensures
            start < end ==> (r matches Ok(v) && v.s() == start && v.e() == end),
            start >= end ==> r is Err,
    {
        if start >= end {
            return Err(());
        }
        Ok(Self { start, end })
    }
    pub fn len(&self) -> usize
        requires self.s() <= self.e(),
    { self.end - self.start }
    pub fn start(&self) -> (r: usize) ensures r == self.s() { self.start }
    pub fn end(&self) -> (r: usize) ensures r == self.e() { self.end }

    pub fn set_start(&mut self, new_start: usize) -> (r: Result<FileRangeChange, ()>)
        ensures
            new_start < old(self).e() ==> r is Ok && final(self).s() == new_start && final(self).e() == old(self).e(),
            new_start >= old(self).e() ==> r is Err,
    {
        if new_start >= self.end {
            return Err(());
        }
        let old_start = self.start;
        self.start = new_start;
        let change = match new_start {
            new_start if new_start > old_start => FileRangeChange::Shrunk,
            new_start if new_start < old_start => FileRangeChange::Expanded,
            _ => FileRangeChange::Same,
        };
        Ok(change)
    }

    pub fn set_end(&mut self, new_end: usize) -> (r: Result<FileRangeChange, ()>)
        ensures
            new_end > old(self).s() ==> r is Ok && final(self).e() == new_end && final(self).s() == old(self).s(),
            new_end <= old(self).s() ==> r is Err,
    {
        if new_end <= self.start {
            return Err(());
        }
        let old_end = self.end;
        self.end = new_end;
        let change = match new_end {
            new_end if new_end < old_end => FileRangeChange::Shrunk,
            new_end if new_end > old_end => FileRangeChange::Expanded,
            _ => FileRangeChange::Same,
        };
        Ok(change)
    }

    pub fn overlap_with(&self, other: &Self) -> (r: Option<OverlapWith>)
        ensures r == overlap_spec(self.s(), self.e(), other.s(), other.e()),
    {
        if self.start >= other.end || self.end <= other.start {
            return None;
        }
        let overlap = if self.start <= other.start && self.end < other.end {
            OverlapWith::ToLeft
        } else if self.start > other.start && self.end < other.end {
            OverlapWith::InMiddle
        } else if self.start > other.start && self.end >= other.end {
            OverlapWith::ToRight
        } else {
            OverlapWith::Includes
        };
        Some(overlap)
    }

    pub fn merge(&mut self, other: &Self) -> (r: Result<FileRangeChange, ()>)
        ensures
            old(self).e() < other.s() || other.e() < old(self).s() ==> r is Err,
            !(old(self).e() < other.s() || other.e() < old(self).s()) ==> r is Ok
                && final(self).s() == min(old(self).s(), other.s())
                && final(self).e() == max(old(self).e(), other.e()),
    {
        if self.end < other.start || other.end < self.start {
            return Err(());
        }
        let mut change = FileRangeChange::Same;
        if other.start < self.start {
            self.start = other.start;
            change = FileRangeChange::Expanded;
        }
        if other.end > self.end {
            self.end = other.end;
            change = FileRangeChange::Expanded;
        }
        Ok(change)
    }
}

impl RangeLock {
    pub fn new(owner: RangeLockOwner, type_: RangeLockType, range: FileRange) -> (r: Self)
        ensures r.own() == owner, r.ty() == type_, r.s() == range.s(), r.e() == range.e(),
    {
        Self { owner, type_, range }
    }
    pub fn owner(&self) -> (r: RangeLockOwner) ensures r == self.own() { self.owner }
    pub fn type_(&self) -> (r: RangeLockType) ensures r == self.ty() { self.type_ }
    pub fn range(&self) -> (r: FileRange) ensures r.s() == self.s(), r.e() == self.e() { self.range }
    pub fn start(&self) -> (r: usize) ensures r == self.s() { self.range().start() }
    pub fn end(&self) -> (r: usize) ensures r == self.e() { self.range().end() }

    pub fn conflict_with(&self, other: &Self) -> bool {
        if self.owner() == other.owner() {
            return false;
        }
        if self.overlap_with(other).is_none() {
            return false;
        }
        if self.type_() == RangeLockType::WriteLock || other.type_() == RangeLockType::WriteLock {
            return true;
        }
        false
    }
    pub fn overlap_with(&self, other: &Self) -> (r: Option<OverlapWith>)
        ensures r == overlap_spec(self.s(), self.e(), other.s(), other.e()),
    {
        self.range().overlap_with(&other.range())
    }
    pub fn merge_with(&mut self, other: &Self)
        requires other.s() <= old(self).e(), old(self).s() <= other.e(),
        ensures
            final(self).own() == old(self).own(), final(self).ty() == old(self).ty(),
            final(self).s() == min(old(self).s(), other.s()),
            final(self).e() == max(old(self).e(), other.e()),
    {
        self.range.merge(&other.range()).expect("merge range failed");
    }
    pub fn set_start(&mut self, new_start: usize)
        requires new_start < old(self).e(),
        ensures
            final(self).own() == old(self).own(), final(self).ty() == old(self).ty(),
            final(self).s() == new_start, final(self).e() == old(self).e(),
    {
        self.range.set_start(new_start).expect("invalid new start");
    }
    pub fn set_end(&mut self, new_end: usize)
        requires new_end > old(self).s(),
        ensures
            final(self).own() == old(self).own(), final(self).ty() == old(self).ty(),
            final(self).e() == new_end, final(self).s() == old(self).s(),
    {
        self.range.set_end(new_end).expect("invalid new end");
    }
}

pub fn insert_lock_into_list(list: &mut Vec<RangeLock>, lock: &RangeLock)
    requires
        inv(old(list)@),
        lock.s() < lock.e(),
        lock.ty() != RangeLockType::Unlock,
        old(list)@.len() + 2 <= usize::MAX,
    ensures
        inv(final(list)@),
        forall|o: RangeLockOwner, x: int| #[trigger] at(final(list)@, o, x) ==
            if o == lock.own() && lock.s() <= x < lock.e() { Some(lock.ty()) } else { at(old(list)@, o, x) },
        final(list)@.len() <= old(list)@.len() + 2,
{
    let ghost g0 = list@;
    proof { lemma_inv_ok(g0); }
    let first_same_owner_idx = match list.iter().position(|lk: &RangeLock| -> (r: bool) ensures r == (lk.own() == lock.own()) { lk.owner() == lock.owner() }) {
        Some(idx) => idx,
        None => {
            list.push(lock.clone());
            proof {
                assert(list@ =~= g0.insert(g0.len() as int, *lock));
                lemma_insert(g0, g0.len() as int, *lock);
            }
            return;
        }
    };
    list.insert(first_same_owner_idx, lock.clone());
    let mut pre_idx = first_same_owner_idx;
    let mut next_idx = pre_idx + 1;
    proof { lemma_li_init(g0, pre_idx as int, *lock); }
    loop
        invariant_except_break
            next_idx == pre_idx + 1,
            next_idx <= list@.len() <= g0.len() + 1,
            g0.len() + 2 <= usize::MAX,
            li(list@, pre_idx as int, g0, *lock),
        ensures
            inv(list@),
            post_insert(list@, g0, *lock),
            list@.len() <= g0.len() + 2,
        decreases list@.len() - next_idx,
    {
        let ghost l = list@;
        let ghost p = pre_idx as int;
        proof { if next_idx >= l.len() || l[p + 1].own() != l[p].own() || before(l[p], l[p + 1]) { lemma_finish(l, p, g0, *lock); } }
        if next_idx >= list.len() {
            break;
        }

        let (left, right) = list.split_at_mut(next_idx);
        let pre_lock = &mut left[pre_idx];
        let next_lock = &mut right[0];

        if next_lock.owner() != pre_lock.owner() {
            proof { assert(list@ =~= l); }
            break;
        }
        if next_lock.type_() == pre_lock.type_() {
            // Same type
            if pre_lock.end() < next_lock.start() {
                proof { assert(list@ =~= l); }
                break;
            } else if next_lock.end() < pre_lock.start() {
                list.swap(pre_idx, next_idx);
                proof {
                    assert(list@ =~= l.update(p, l[p + 1]).update(p + 1, l[p]));
                    lemma_swap(l, p, g0, *lock);
                }
                pre_idx += 1;
                next_idx += 1;
            } else {
                // Merge adjacent or overlapping locks
                next_lock.merge_with(pre_lock);
                list.remove(pre_idx);
                proof {
                    assert(list@ =~= l.update(p + 1, list@[p]).remove(p));
                    lemma_merge(l, p, list@[p], g0, *lock);
                }
            }
        } else {
            // Different type
            if pre_lock.end() <= next_lock.start() {
                proof { assert(list@ =~= l); }
                break;
            } else if next_lock.end() <= pre_lock.start() {
                list.swap(pre_idx, next_idx);
                proof {
                    assert(list@ =~= l.update(p, l[p + 1]).update(p + 1, l[p]));
                    lemma_swap(l, p, g0, *lock);
                }
                pre_idx += 1;
                next_idx += 1;
            } else {
                // Split overlapping locks
                let overlap_with = pre_lock.overlap_with(next_lock).unwrap();
                match overlap_with {
                    OverlapWith::ToLeft => {
                        next_lock.set_start(pre_lock.end());
                        proof {
                            assert(list@ =~= l.update(p + 1, list@[p + 1]));
                            lemma_trim_next(l, p, list@[p + 1], g0, *lock);
                            lemma_finish(list@, p, g0, *lock);
                        }
                        break;
                    }
                    OverlapWith::InMiddle => {
                        let right_lk = {
                            let mut r_lk = next_lock.clone();
                            r_lk.set_start(pre_lock.end());
                            r_lk
                        };
                        next_lock.set_end(pre_lock.start());
                        list.swap(pre_idx, next_idx);
                        list.insert(next_idx + 1, right_lk);
                        proof {
                            assert(list@ =~= l.update(p, list@[p]).update(p + 1, l[p]).insert(p + 2, right_lk));
                            lemma_split_next(l, p, list@[p], right_lk, g0, *lock);
                            lemma_finish(list@, p + 1, g0, *lock);
                        }
                        break;
                    }
                    OverlapWith::ToRight => {
                        next_lock.set_end(pre_lock.start());
                        list.swap(pre_idx, next_idx);
                        proof {
                            let t = l.update(p + 1, list@[p]);
                            lemma_trim_next(l, p, list@[p], g0, *lock);
                            assert(list@ =~= t.update(p, t[p + 1]).update(p + 1, t[p]));
                            lemma_swap(t, p, g0, *lock);
                        }
                        pre_idx += 1;
                        next_idx += 1;
                    }
                    OverlapWith::Includes => {
                        // New lock can replace the old one
                        list.remove(next_idx);
                        proof { assert(list@ =~= l.remove(p + 1)); lemma_absorb_next(l, p, g0, *lock); }
                    }
                }
            }
        }
    }
}

pub fn unlock(list: &mut Vec<RangeLock>, lock: &RangeLock)
    requires
        inv(old(list)@),
        lock.s() < lock.e(),
        old(list)@.len() + 2 <= usize::MAX,
    ensures
        inv(final(list)@),
        forall|o: RangeLockOwner, x: int| #[trigger] at(final(list)@, o, x) ==
            if o == lock.own() && lock.s() <= x < lock.e() { None } else { at(old(list)@, o, x) },
{
    let ghost g0 = list@;
    proof { lemma_inv_ok(g0); }
    let mut skipped = 0;
    while let Some(idx) = {
        let mut it = list
            .iter()
            .skip(skipped);
        let ghost rem = it.remaining();
        let r = it
            .position(|lk: &RangeLock| -> (r: bool) ensures r == (lk.own() == lock.own()) { lk.owner() == lock.owner() });
        proof {
            assert forall|i: int| skipped <= i < (if r is Some { skipped + r->0 } else { list@.len() as int })
                implies (#[trigger] list@[i]).own() != lock.own() by { assert(*rem[i - skipped] == list@[i]); }
            if r is Some { assert(*rem[r->0 as int] == list@[skipped + r->0]); }
        }
        r
    }
        invariant_except_break
            skipped <= list@.len() <= g0.len(),
            g0.len() + 2 <= usize::MAX,
            lock.s() < lock.e(),
            ul(list@, skipped as int, g0, *lock),
        ensures
            ul(list@, list@.len() as int, g0, *lock),
        decreases list@.len() - skipped,
    {
        let ghost l = list@;
        let ghost k = idx + skipped;
        // (idx + skipped) is the original position in list
        let idx = idx + skipped;
        let existing_lock = &mut list[idx];

        let overlap_with = match lock.overlap_with(existing_lock) {
            Some(overlap) => overlap,
            None => {
                proof { assert(list@ =~= l); }
                skipped = idx + 1;
                continue;
            }
        };

        match overlap_with {
            OverlapWith::ToLeft => {
                existing_lock.set_start(lock.end());
                proof {
                    assert(list@ =~= l.update(k, list@[k]));
                    lemma_trim(l, k, list@[k]);
                }
                break;
            }
            OverlapWith::InMiddle => {
                // Split the lock
                let right_lk = {
                    let mut r_lk = existing_lock.clone();
                    r_lk.set_start(lock.end());
                    r_lk
                };
                existing_lock.set_end(lock.start());
                list.insert(idx + 1, right_lk);
                proof {
                    assert(list@ =~= l.update(k, list@[k]).insert(k + 1, right_lk));
                    lemma_split(l, k, list@[k], right_lk);
                }
                break;
            }
            OverlapWith::ToRight => {
                existing_lock.set_end(lock.start());
                proof {
                    assert(list@ =~= l.update(k, list@[k]));
                    lemma_trim(l, k, list@[k]);
                }
                skipped = idx + 1;
            }
            OverlapWith::Includes => {
                // The lock can be deleted from the list
                list.remove(idx);
                proof { assert(list@ =~= l.remove(k)); lemma_remove(l, k); }
                skipped = idx + 1;
            }
        }
    }
    proof { lemma_unlock_done(list@, g0, *lock); }
}

// ===== proof =====
pub open spec fn before(a: RangeLock, b: RangeLock) -> bool {
    a.e() <= b.s() && (a.ty() == b.ty() ==> a.e() < b.s())
}

/// `inv` with I3 strengthened from neighbours to all pairs (equivalent, see `lemma_inv_ok`).
pub open spec fn ok(l: Seq<RangeLock>) -> bool {
    &&& i1(l) && i2(l) && i4(l)
    &&& forall|i: int, j: int| 0 <= i < j < l.len() && (#[trigger] l[i]).own() == (#[trigger] l[j]).own()
        ==> before(l[i], l[j])
}

pub open spec fn post_insert(l: Seq<RangeLock>, g0: Seq<RangeLock>, lock: RangeLock) -> bool {
    forall|o: RangeLockOwner, x: int| #[trigger] at(l, o, x) ==
        if lock.covers(o, x) { Some(lock.ty()) } else { at(g0, o, x) }
}

/// Loop invariant of `insert_lock_into_list`: `l` without the moving lock `l[p]` is well formed.
pub open spec fn li(l: Seq<RangeLock>, p: int, g0: Seq<RangeLock>, lock: RangeLock) -> bool {
    &&& 0 <= p < l.len()
    &&& ok(l.remove(p))
    &&& i2(l)
    &&& l[p].own() == lock.own() && l[p].ty() == lock.ty() && lock.ty() != RangeLockType::Unlock
    &&& l[p].s() <= lock.s() < lock.e() <= l[p].e()
    &&& forall|i: int| 0 <= i < p && (#[trigger] l[i]).own() == lock.own() ==> before(l[i], l[p])
    &&& forall|o: RangeLockOwner, x: int| l[p].covers(o, x) && !lock.covers(o, x)
        ==> #[trigger] at(g0, o, x) == Some(lock.ty())
    &&& forall|o: RangeLockOwner, x: int| !l[p].covers(o, x)
        ==> #[trigger] at(l.remove(p), o, x) == at(g0, o, x)
}

/// Loop invariant of `unlock`: the first `k` locks no longer touch `lock`.
pub open spec fn ul(l: Seq<RangeLock>, k: int, g0: Seq<RangeLock>, lock: RangeLock) -> bool {
    &&& ok(l)
    &&& forall|i: int| 0 <= i < k && (#[trigger] l[i]).own() == lock.own()
        ==> l[i].e() <= lock.s() || lock.e() <= l[i].s()
    &&& forall|o: RangeLockOwner, x: int| !lock.covers(o, x) ==> #[trigger] at(l, o, x) == at(g0, o, x)
}

proof fn lemma_pair(l: Seq<RangeLock>, i: int, j: int)
    requires inv(l), 0 <= i < j < l.len(), l[i].own() == l[j].own(),
    ensures before(l[i], l[j]),
    decreases j - i,
{
    if j > i + 1 {
        assert(l[j - 1].own() == l[i].own());
        lemma_pair(l, i, j - 1);
    }
}

proof fn lemma_inv_ok(l: Seq<RangeLock>)
    requires inv(l),
    ensures ok(l),
{
    assert forall|i: int, j: int| 0 <= i < j < l.len() && (#[trigger] l[i]).own() == (#[trigger] l[j]).own()
        implies before(l[i], l[j]) by { lemma_pair(l, i, j); }
}

/// At most one lock covers a point, so `at` does not depend on the `choose`.
proof fn lemma_at(l: Seq<RangeLock>, i: int, o: RangeLockOwner, x: int)
    requires ok(l), 0 <= i < l.len(), l[i].covers(o, x),
    ensures at(l, o, x) == Some(l[i].ty()),
{
    let c = choose|c: int| 0 <= c < l.len() && (#[trigger] l[c]).covers(o, x);
    assert(l[c].covers(o, x));
    if c < i { assert(before(l[c], l[i])); }
    if i < c { assert(before(l[i], l[c])); }
}

proof fn lemma_remove(l: Seq<RangeLock>, k: int)
    requires ok(l), 0 <= k < l.len(),
    ensures
        ok(l.remove(k)),
        forall|o: RangeLockOwner, x: int| !l[k].covers(o, x) ==> #[trigger] at(l.remove(k), o, x) == at(l, o, x),
        forall|o: RangeLockOwner, x: int| l[k].covers(o, x) ==> #[trigger] at(l, o, x) == Some(l[k].ty()),
{
    let r = l.remove(k);
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] r[i] == l[if i < k { i } else { i + 1 }] by {}
    assert forall|o: RangeLockOwner, x: int| !l[k].covers(o, x) implies #[trigger] at(r, o, x) == at(l, o, x) by {
        if exists|i: int| 0 <= i < r.len() && (#[trigger] r[i]).covers(o, x) {
            let i = choose|i: int| 0 <= i < r.len() && (#[trigger] r[i]).covers(o, x);
            lemma_at(r, i, o, x);
            lemma_at(l, if i < k { i } else { i + 1 }, o, x);
        } else if exists|i: int| 0 <= i < l.len() && (#[trigger] l[i]).covers(o, x) {
            let i = choose|i: int| 0 <= i < l.len() && (#[trigger] l[i]).covers(o, x);
            assert(r[if i < k { i } else { i - 1 }].covers(o, x));
        }
    }
    assert forall|o: RangeLockOwner, x: int| l[k].covers(o, x) implies #[trigger] at(l, o, x) == Some(l[k].ty()) by {
        lemma_at(l, k, o, x);
    }
}

proof fn lemma_insert(l: Seq<RangeLock>, p: int, c: RangeLock)
    requires
        ok(l), 0 <= p <= l.len(), i2(l.insert(p, c)),
        c.s() < c.e(), c.ty() != RangeLockType::Unlock,
        forall|i: int| 0 <= i < p && (#[trigger] l[i]).own() == c.own() ==> before(l[i], c),
        forall|i: int| p <= i < l.len() && (#[trigger] l[i]).own() == c.own() ==> before(c, l[i]),
    ensures
        ok(l.insert(p, c)),
        forall|o: RangeLockOwner, x: int| #[trigger] at(l.insert(p, c), o, x) ==
            if c.covers(o, x) { Some(c.ty()) } else { at(l, o, x) },
{
    let r = l.insert(p, c);
    assert forall|i: int| 0 <= i < r.len() implies
        #[trigger] r[i] == if i < p { l[i] } else if i == p { c } else { l[i - 1] } by {}
    assert(ok(r));
    lemma_remove(r, p);
    assert(r.remove(p) =~= l);
}

/// Shrinking one lock.
proof fn lemma_trim(l: Seq<RangeLock>, k: int, n: RangeLock)
    requires
        ok(l), 0 <= k < l.len(), n.own() == l[k].own(), n.ty() == l[k].ty(),
        l[k].s() <= n.s() < n.e() <= l[k].e(),
    ensures
        ok(l.update(k, n)),
        forall|o: RangeLockOwner, x: int| l[k].covers(o, x) == n.covers(o, x)
            ==> #[trigger] at(l.update(k, n), o, x) == at(l, o, x),
{
    let b = l.remove(k);
    lemma_remove(l, k);
    let r = l.update(k, n);
    assert(b.insert(k, n) =~= r);
    assert(ok(r));
    lemma_remove(r, k);
    assert(r.remove(k) =~= b);
    assert forall|o: RangeLockOwner, x: int| l[k].covers(o, x) == n.covers(o, x)
        implies #[trigger] at(r, o, x) == at(l, o, x) by {
        assert(at(b, o, x) == at(b, o, x));
    }
}

/// Splitting one lock into two parts with a gap.
proof fn lemma_split(l: Seq<RangeLock>, k: int, a: RangeLock, b: RangeLock)
    requires
        ok(l), 0 <= k < l.len(),
        a.own() == l[k].own(), a.ty() == l[k].ty(), b.own() == l[k].own(), b.ty() == l[k].ty(),
        l[k].s() == a.s() < a.e() < b.s() < b.e() == l[k].e(),
    ensures
        ok(l.update(k, a).insert(k + 1, b)),
        forall|o: RangeLockOwner, x: int| l[k].covers(o, x) == (a.covers(o, x) || b.covers(o, x))
            ==> #[trigger] at(l.update(k, a).insert(k + 1, b), o, x) == at(l, o, x),
{
    let m = l.update(k, a);
    let r = m.insert(k + 1, b);
    lemma_trim(l, k, a);
    assert forall|i: int| 0 <= i < r.len() implies
        #[trigger] r[i] == if i <= k { m[i] } else if i == k + 1 { b } else { m[i - 1] } by {}
    assert(m[k] == a);
    assert(i2(r));
    lemma_insert(m, k + 1, b);
    lemma_remove(l, k);
}

proof fn lemma_li_init(g0: Seq<RangeLock>, p: int, lock: RangeLock)
    requires
        ok(g0), 0 <= p < g0.len(), g0[p].own() == lock.own(),
        forall|i: int| 0 <= i < p ==> (#[trigger] g0[i]).own() != lock.own(),
        lock.s() < lock.e(), lock.ty() != RangeLockType::Unlock,
    ensures li(g0.insert(p, lock), p, g0, lock),
{
    let l = g0.insert(p, lock);
    assert(l.remove(p) =~= g0);
    assert forall|i: int| 0 <= i < l.len() implies
        #[trigger] l[i] == if i < p { g0[i] } else if i == p { lock } else { g0[i - 1] } by {}
}

proof fn lemma_finish(l: Seq<RangeLock>, p: int, g0: Seq<RangeLock>, lock: RangeLock)
    requires
        li(l, p, g0, lock),
        p + 1 < l.len() && l[p + 1].own() == l[p].own() ==> before(l[p], l[p + 1]),
    ensures inv(l), post_insert(l, g0, lock),
{
    let b = l.remove(p);
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] == l[if i < p { i } else { i + 1 }] by {}
    assert forall|i: int| p <= i < b.len() && (#[trigger] b[i]).own() == l[p].own() implies before(l[p], b[i]) by {
        assert(b[p] == l[p + 1]);
        if i > p { assert(l[p + 1].own() == l[p].own()); assert(before(b[p], b[i])); }
    }
    assert(b.insert(p, l[p]) =~= l);
    lemma_insert(b, p, l[p]);
}

proof fn lemma_swap(l: Seq<RangeLock>, p: int, g0: Seq<RangeLock>, lock: RangeLock)
    requires
        li(l, p, g0, lock), p + 1 < l.len(), l[p + 1].own() == l[p].own(), before(l[p + 1], l[p]),
    ensures li(l.update(p, l[p + 1]).update(p + 1, l[p]), p + 1, g0, lock),
{
    let r = l.update(p, l[p + 1]).update(p + 1, l[p]);
    assert(r.remove(p + 1) =~= l.remove(p));
    assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i]).own() == l[i].own() by {}
    assert(i2(r));
}

proof fn lemma_absorb_next(l: Seq<RangeLock>, p: int, g0: Seq<RangeLock>, lock: RangeLock)
    requires
        li(l, p, g0, lock), p + 1 < l.len(), l[p + 1].own() == l[p].own(),
        l[p].s() <= l[p + 1].s(), l[p + 1].e() <= l[p].e(),
    ensures li(l.remove(p + 1), p, g0, lock),
{
    let r = l.remove(p + 1);
    let b = l.remove(p);
    assert(b[p] == l[p + 1]);
    lemma_remove(b, p);
    assert(r.remove(p) =~= b.remove(p));
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] r[i] == l[if i <= p { i } else { i + 1 }] by {}
    assert(i2(r));
}

proof fn lemma_merge(l: Seq<RangeLock>, p: int, m: RangeLock, g0: Seq<RangeLock>, lock: RangeLock)
    requires
        li(l, p, g0, lock), p + 1 < l.len(), l[p + 1].own() == l[p].own(), l[p + 1].ty() == l[p].ty(),
        l[p].s() <= l[p + 1].e(), l[p + 1].s() <= l[p].e(),
        m.own() == l[p].own(), m.ty() == l[p].ty(),
        m.s() == min(l[p + 1].s(), l[p].s()), m.e() == max(l[p + 1].e(), l[p].e()),
    ensures li(l.update(p + 1, m).remove(p), p, g0, lock),
{
    let r = l.update(p + 1, m).remove(p);
    let b = l.remove(p);
    assert(b[p] == l[p + 1]);
    lemma_remove(b, p);
    assert(r.remove(p) =~= b.remove(p));
    assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i]).own() == b[i].own() by {}
    assert(i2(r));
    assert(r[p] == m);
    assert forall|i: int| 0 <= i < p && (#[trigger] r[i]).own() == lock.own() implies before(r[i], m) by {
        assert(r[i] == l[i] && b[i] == l[i]);
        assert(before(b[i], b[p]));
    }
    assert forall|o: RangeLockOwner, x: int| m.covers(o, x) && !lock.covers(o, x)
        implies #[trigger] at(g0, o, x) == Some(lock.ty()) by {
        if !l[p].covers(o, x) {
            assert(b[p].covers(o, x));
            assert(at(b, o, x) == at(g0, o, x));
        }
    }
    assert forall|o: RangeLockOwner, x: int| !m.covers(o, x)
        implies #[trigger] at(r.remove(p), o, x) == at(g0, o, x) by {
        assert(!l[p].covers(o, x) && !b[p].covers(o, x));
        assert(at(b, o, x) == at(g0, o, x));
    }
}

proof fn lemma_trim_next(l: Seq<RangeLock>, p: int, n: RangeLock, g0: Seq<RangeLock>, lock: RangeLock)
    requires
        li(l, p, g0, lock), p + 1 < l.len(), l[p + 1].own() == l[p].own(),
        n.own() == l[p + 1].own(), n.ty() == l[p + 1].ty(),
        l[p + 1].s() <= n.s() < n.e() <= l[p + 1].e(),
        l[p + 1].s() < n.s() ==> l[p].s() <= l[p + 1].s() && n.s() <= l[p].e(),
        n.e() < l[p + 1].e() ==> l[p].s() <= n.e() && l[p + 1].e() <= l[p].e(),
    ensures li(l.update(p + 1, n), p, g0, lock),
{
    let r = l.update(p + 1, n);
    let b = l.remove(p);
    assert(b[p] == l[p + 1]);
    lemma_trim(b, p, n);
    assert(r.remove(p) =~= b.update(p, n));
    assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i]).own() == l[i].own() by {}
    assert(i2(r));
}

proof fn lemma_split_next(l: Seq<RangeLock>, p: int, a: RangeLock, c: RangeLock, g0: Seq<RangeLock>, lock: RangeLock)
    requires
        li(l, p, g0, lock), p + 1 < l.len(), l[p + 1].own() == l[p].own(),
        a.own() == l[p].own(), a.ty() == l[p + 1].ty(), c.own() == l[p].own(), c.ty() == l[p + 1].ty(),
        l[p + 1].ty() != l[p].ty(),
        l[p + 1].s() == a.s() < a.e() == l[p].s(), l[p].e() == c.s() < c.e() == l[p + 1].e(),
    ensures li(l.update(p, a).update(p + 1, l[p]).insert(p + 2, c), p + 1, g0, lock),
{
    let r = l.update(p, a).update(p + 1, l[p]).insert(p + 2, c);
    let b = l.remove(p);
    assert(b[p] == l[p + 1]);
    lemma_split(b, p, a, c);
    assert(r.remove(p + 1) =~= b.update(p, a).insert(p + 1, c));
    assert forall|i: int| 0 <= i < r.len() implies
        (#[trigger] r[i]).own() == l[if i <= p + 1 { i } else { i - 1 }].own() by {}
    assert(i2(r));
}

proof fn lemma_unlock_done(l: Seq<RangeLock>, g0: Seq<RangeLock>, lock: RangeLock)
    requires ul(l, l.len() as int, g0, lock),
    ensures
        inv(l),
        forall|o: RangeLockOwner, x: int| #[trigger] at(l, o, x) ==
            if lock.covers(o, x) { None } else { at(g0, o, x) },
{
}

/// The preconditions are satisfiable, and the contract computes a concrete result.
fn test_insert_and_unlock() {
    let a = RangeLockOwner(1);
    let b = RangeLockOwner(2);
    let mut list: Vec<RangeLock> = Vec::new();
    if let (Ok(r0), Ok(r1), Ok(r2), Ok(r3), Ok(r4)) = (
        FileRange::new(0, 10), FileRange::new(20, 30), FileRange::new(5, 9),
        FileRange::new(8, 25), FileRange::new(22, 23),
    ) {
        list.push(RangeLock::new(a, RangeLockType::ReadLock, r0));
        list.push(RangeLock::new(a, RangeLockType::ReadLock, r1));
        list.push(RangeLock::new(b, RangeLockType::ReadLock, r2));
        assert(inv(list@));
        let ghost g0 = list@;
        proof { lemma_inv_ok(g0); lemma_at(g0, 0, a, 0); lemma_at(g0, 1, a, 27); lemma_at(g0, 2, b, 8); }
        insert_lock_into_list(&mut list, &RangeLock::new(a, RangeLockType::WriteLock, r3));
        assert(at(list@, a, 0) == Some(RangeLockType::ReadLock));
        assert(at(list@, a, 8) == Some(RangeLockType::WriteLock));
        assert(at(list@, a, 27) == Some(RangeLockType::ReadLock));
        assert(at(list@, b, 8) == Some(RangeLockType::ReadLock));
        unlock(&mut list, &RangeLock::new(a, RangeLockType::Unlock, r4));
        assert(at(list@, a, 22) == None::<RangeLockType>);
        assert(at(list@, a, 21) == Some(RangeLockType::WriteLock));
    } else {
        assert(false);
    }
}

} // verus!
