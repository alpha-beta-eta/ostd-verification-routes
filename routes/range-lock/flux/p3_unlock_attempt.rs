#![cfg_attr(flux, feature(allocator_ext))]
#![cfg_attr(flux, flux::defs {
    fn overlaps(a: FileRange, b: FileRange) -> bool { a.start < b.end && b.start < a.end }
    fn touches(a: FileRange, b: FileRange) -> bool { a.start <= b.end && b.start <= a.end }
    fn hull(a: FileRange, b: FileRange) -> FileRange {
        FileRange { start: if b.start < a.start { b.start } else { a.start },
                    end: if b.end > a.end { b.end } else { a.end } }
    }
    fn overlap_kind(o: OverlapWith, a: FileRange, b: FileRange) -> bool {
        (o == OverlapWith::ToLeft <=> (a.start <= b.start && a.end < b.end)) &&
        (o == OverlapWith::InMiddle <=> (a.start > b.start && a.end < b.end)) &&
        (o == OverlapWith::ToRight <=> (a.start > b.start && a.end >= b.end)) &&
        (o == OverlapWith::Includes <=> (a.start <= b.start && a.end >= b.end))
    }
    // Hints for loop-invariant inference; not assumptions.
    qualifier Free(l: RangeLock, k: RangeLock) { l.owner == k.owner => !overlaps(l.range, k.range) }
    qualifier NotUnlock(t: RangeLockType) { t != RangeLockType::Unlock }
    qualifier LenLe1(m: int, n: int) { m <= n + 1 }
    qualifier LenLe2(m: int, n: int) { m <= n + 2 }
})]
// ---- Flux prelude: assumed specs of std functions missing from flux-alloc / flux-core ----
#[cfg(flux)]
mod std_specs {
    use std::alloc::Allocator;
    #[flux_rs::extern_spec]
    impl<T, A: Allocator> Vec<T, A> {
        #[flux_rs::no_panic]
        #[flux_rs::spec(fn(self: &mut Vec<T, A>[@n], index: usize{index <= n}, element: T) ensures self: Vec<T, A>[n + 1])]
        fn insert(&mut self, index: usize, element: T);
        #[flux_rs::no_panic]
        #[flux_rs::spec(fn(self: &mut Vec<T, A>[@n], index: usize{index < n}) -> T ensures self: Vec<T, A>[n - 1])]
        fn remove(&mut self, index: usize) -> T;
    }
    #[flux_rs::extern_spec(core::slice)]
    impl<T> [T] {
        #[flux_rs::no_panic]
        #[flux_rs::spec(fn(&mut Self[@n], a: usize{a < n}, b: usize{b < n}))]
        fn swap(&mut self, a: usize, b: usize);
    }
}
// Derived impls: their bodies ARE checked against these specs.
#[cfg_attr(flux, flux::specs {
    impl std::cmp::PartialEq for RangeLockOwner {
        #[reft] fn is_eq(self: RangeLockOwner, other: RangeLockOwner, res: bool) -> bool { res <=> (self == other) }
        #[reft] fn is_ne(self: RangeLockOwner, other: RangeLockOwner, res: bool) -> bool { res <=> (self != other) }
        fn eq(&RangeLockOwner[@a], other: &RangeLockOwner[@b]) -> bool[a == b];
    }
    impl std::clone::Clone for RangeLockOwner {
        #[reft] fn cloned(old: RangeLockOwner, new: RangeLockOwner) -> bool { new == old }
        fn clone(&RangeLockOwner[@r]) -> RangeLockOwner[r];
    }
    impl std::clone::Clone for FileRange {
        #[reft] fn cloned(old: FileRange, new: FileRange) -> bool { new == old }
        fn clone(&FileRange[@r]) -> FileRange[r];
    }
    impl std::clone::Clone for RangeLockType {
        #[reft] fn cloned(old: RangeLockType, new: RangeLockType) -> bool { new == old }
        fn clone(&RangeLockType[@t]) -> RangeLockType[t];
    }
    impl std::clone::Clone for RangeLock {
        #[reft] fn cloned(old: RangeLock, new: RangeLock) -> bool { new == old }
        fn clone(&RangeLock[@l]) -> RangeLock[l];
    }
})]
const _: () = ();
// ---- end of prelude; below is ../range_lock_core.rs plus #[flux_rs::..] attributes ----
// SPDX-License-Identifier: MPL-2.0
// Extracted from Asterinas 2912c5390: kernel/core/src/fs/vfs/range_lock/{range.rs,mod.rs}.
// Changes from the original, all of them in this list:
//   1. `errno!(EINVAL, ..)` becomes `()`; `Result<T>` becomes `Result<T, ()>`.
//   2. `RangeLockItem { lock, waitqueue }` is flattened to `RangeLock`; the wait queue, its
//      wake-ups (`set_start`, `set_end`, `Drop`) and the unused `pid` are dropped.
//   3. `RwMutexWriteGuard<Vec<RangeLockItem>>` becomes `Vec<RangeLock>`; `insert_lock_into_list`
//      and `unlock` take `&mut Vec<RangeLock>` instead of taking the lock themselves.
//   4. `debug!` calls and `pub(crate)` are dropped.
// Control flow, arithmetic and every `expect`/`unwrap`/index are unchanged.

#[derive(Clone, Copy, PartialEq, Eq)]
#[flux_rs::refined_by(start: int, end: int)]
#[flux_rs::invariant(start < end)]
pub struct FileRange { #[flux_rs::field(usize[start])] start: usize, #[flux_rs::field({usize[end] | start < end})] end: usize }

pub enum FileRangeChange { Same, Expanded, Shrunk }

#[flux_rs::reflect]
pub enum OverlapWith { ToLeft, ToRight, InMiddle, Includes }

#[derive(Clone, Copy, PartialEq, Eq)]
#[flux_rs::reflect]
pub enum RangeLockType { ReadLock = 0, WriteLock = 1, Unlock = 2 }

#[derive(Clone, Copy, PartialEq, Eq)]
#[flux_rs::refined_by(id: int)]
pub struct RangeLockOwner(#[flux_rs::field(usize[id])] pub usize);

#[derive(Clone)]
#[flux_rs::refined_by(owner: RangeLockOwner, ty: RangeLockType, range: FileRange)]
pub struct RangeLock { #[flux_rs::field(RangeLockOwner[owner])] owner: RangeLockOwner, #[flux_rs::field(RangeLockType[ty])] type_: RangeLockType, #[flux_rs::field(FileRange[range])] range: FileRange }

impl FileRange {
    #[flux_rs::sig(fn(start: usize, end: usize) -> Result<FileRange[start, end], ()>[start < end])]
    pub fn new(start: usize, end: usize) -> Result<Self, ()> {
        if start >= end {
            return Err(());
        }
        Ok(Self { start, end })
    }
    #[flux_rs::sig(fn(&FileRange[@r]) -> usize[r.end - r.start])]
    pub fn len(&self) -> usize { self.end - self.start }
    #[flux_rs::sig(fn(&FileRange[@r]) -> usize[r.start])]
    pub fn start(&self) -> usize { self.start }
    #[flux_rs::sig(fn(&FileRange[@r]) -> usize[r.end])]
    pub fn end(&self) -> usize { self.end }

    #[flux_rs::sig(fn(self: &mut FileRange[@r], new_start: usize) -> Result<FileRangeChange, ()>[new_start < r.end]
        ensures self: FileRange[if new_start < r.end { new_start } else { r.start }, r.end])]
    pub fn set_start(&mut self, new_start: usize) -> Result<FileRangeChange, ()> {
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

    #[flux_rs::sig(fn(self: &mut FileRange[@r], new_end: usize) -> Result<FileRangeChange, ()>[r.start < new_end]
        ensures self: FileRange[r.start, if r.start < new_end { new_end } else { r.end }])]
    pub fn set_end(&mut self, new_end: usize) -> Result<FileRangeChange, ()> {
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

    #[flux_rs::sig(fn(&FileRange[@a], &FileRange[@b]) -> Option<OverlapWith{o: overlap_kind(o, a, b)}>[overlaps(a, b)])]
    pub fn overlap_with(&self, other: &Self) -> Option<OverlapWith> {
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

    #[flux_rs::sig(fn(self: &mut FileRange[@a], &FileRange[@b]) -> Result<FileRangeChange, ()>[touches(a, b)]
        ensures self: FileRange[if touches(a, b) { hull(a, b) } else { a }])]
    pub fn merge(&mut self, other: &Self) -> Result<FileRangeChange, ()> {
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
    #[flux_rs::sig(fn(owner: RangeLockOwner, type_: RangeLockType, range: FileRange) -> RangeLock[owner, type_, range])]
    pub fn new(owner: RangeLockOwner, type_: RangeLockType, range: FileRange) -> Self {
        Self { owner, type_, range }
    }
    #[flux_rs::sig(fn(&RangeLock[@l]) -> RangeLockOwner[l.owner])]
    pub fn owner(&self) -> RangeLockOwner { self.owner }
    #[flux_rs::sig(fn(&RangeLock[@l]) -> RangeLockType[l.ty])]
    pub fn type_(&self) -> RangeLockType { self.type_ }
    #[flux_rs::sig(fn(&RangeLock[@l]) -> FileRange[l.range])]
    pub fn range(&self) -> FileRange { self.range }
    #[flux_rs::sig(fn(&RangeLock[@l]) -> usize[l.range.start])]
    pub fn start(&self) -> usize { self.range().start() }
    #[flux_rs::sig(fn(&RangeLock[@l]) -> usize[l.range.end])]
    pub fn end(&self) -> usize { self.range().end() }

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
    #[flux_rs::sig(fn(&RangeLock[@a], &RangeLock[@b]) -> Option<OverlapWith{o: overlap_kind(o, a.range, b.range)}>[overlaps(a.range, b.range)])]
    pub fn overlap_with(&self, other: &Self) -> Option<OverlapWith> {
        self.range().overlap_with(&other.range())
    }
    #[flux_rs::sig(fn(self: &mut RangeLock[@a], &RangeLock[@b]) requires touches(a.range, b.range)
        ensures self: RangeLock[a.owner, a.ty, hull(a.range, b.range)])]
    pub fn merge_with(&mut self, other: &Self) {
        self.range.merge(&other.range()).expect("merge range failed");
    }
    #[flux_rs::sig(fn(self: &mut RangeLock[@l], new_start: usize{new_start < l.range.end})
        ensures self: RangeLock[l.owner, l.ty, FileRange { start: new_start, end: l.range.end }])]
    pub fn set_start(&mut self, new_start: usize) {
        self.range.set_start(new_start).expect("invalid new start");
    }
    #[flux_rs::sig(fn(self: &mut RangeLock[@l], new_end: usize{l.range.start < new_end})
        ensures self: RangeLock[l.owner, l.ty, FileRange { start: l.range.start, end: new_end }])]
    pub fn set_end(&mut self, new_end: usize) {
        self.range.set_end(new_end).expect("invalid new end");
    }
}

// I1 is the struct invariant of FileRange; I4 is the element type of the Vec.
#[flux_rs::sig(fn(list: &mut Vec<RangeLock{l: l.ty != RangeLockType::Unlock}>[@n], lock: &RangeLock{l: l.ty != RangeLockType::Unlock})
    ensures list: Vec<RangeLock{l: l.ty != RangeLockType::Unlock}>{m: 1 <= m && m <= n + 2})]
pub fn insert_lock_into_list(list: &mut Vec<RangeLock>, lock: &RangeLock) {
    let first_same_owner_idx = match list.iter().position(|lk| lk.owner() == lock.owner()) {
        Some(idx) => idx,
        None => {
            list.push(lock.clone());
            return;
        }
    };
    list.insert(first_same_owner_idx, lock.clone());
    let mut pre_idx = first_same_owner_idx;
    let mut next_idx = pre_idx + 1;
    loop {
        if next_idx >= list.len() {
            break;
        }

        let (left, right) = list.split_at_mut(next_idx);
        let pre_lock = &mut left[pre_idx].clone();
        let next_lock = &mut right[0].clone();

        if next_lock.owner() != pre_lock.owner() {
            break;
        }
        if next_lock.type_() == pre_lock.type_() {
            // Same type
            if pre_lock.end() < next_lock.start() {
                break;
            } else if next_lock.end() < pre_lock.start() {
                list.swap(pre_idx, next_idx);
                pre_idx += 1;
                next_idx += 1;
            } else {
                // Merge adjacent or overlapping locks
                next_lock.merge_with(pre_lock);
                right[0] = next_lock.clone();
                list.remove(pre_idx);
            }
        } else {
            // Different type
            if pre_lock.end() <= next_lock.start() {
                break;
            } else if next_lock.end() <= pre_lock.start() {
                list.swap(pre_idx, next_idx);
                pre_idx += 1;
                next_idx += 1;
            } else {
                // Split overlapping locks
                let overlap_with = pre_lock.overlap_with(next_lock).unwrap();
                match overlap_with {
                    OverlapWith::ToLeft => {
                        next_lock.set_start(pre_lock.end());
                        right[0] = next_lock.clone();
                        break;
                    }
                    OverlapWith::InMiddle => {
                        let right_lk = {
                            let mut r_lk = next_lock.clone();
                            r_lk.set_start(pre_lock.end());
                            r_lk
                        };
                        next_lock.set_end(pre_lock.start());
                        right[0] = next_lock.clone();
                        list.swap(pre_idx, next_idx);
                        list.insert(next_idx + 1, right_lk);
                        break;
                    }
                    OverlapWith::ToRight => {
                        next_lock.set_end(pre_lock.start());
                        right[0] = next_lock.clone();
                        list.swap(pre_idx, next_idx);
                        pre_idx += 1;
                        next_idx += 1;
                    }
                    OverlapWith::Includes => {
                        // New lock can replace the old one
                        list.remove(next_idx);
                    }
                }
            }
        }
    }
}

#[flux_rs::sig(fn(list: &mut Vec<RangeLock{l: l.ty != RangeLockType::Unlock}>[@n], lock: &RangeLock[@k])
    ensures list: Vec<RangeLock{l: l.ty != RangeLockType::Unlock && (l.owner == k.owner => !overlaps(l.range, k.range))}>{m: m <= n + 1})]
pub fn unlock(list: &mut Vec<RangeLock>, lock: &RangeLock) {
    let mut skipped = 0;
    while let Some(idx) = list
        .iter()
        .skip(skipped)
        .position(|lk| lk.owner() == lock.owner())
    {
        // (idx + skipped) is the original position in list
        let idx = idx + skipped;
        let existing_lock = &mut list[idx].clone();

        let overlap_with = match lock.overlap_with(existing_lock) {
            Some(overlap) => overlap,
            None => {
                skipped = idx + 1;
                continue;
            }
        };

        match overlap_with {
            OverlapWith::ToLeft => {
                existing_lock.set_start(lock.end());
                list[idx] = existing_lock.clone();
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
                list[idx] = existing_lock.clone();
                list.insert(idx + 1, right_lk);
                break;
            }
            OverlapWith::ToRight => {
                existing_lock.set_end(lock.start());
                list[idx] = existing_lock.clone();
                skipped = idx + 1;
            }
            OverlapWith::Includes => {
                // The lock can be deleted from the list
                list.remove(idx);
                skipped = idx;
            }
        }
    }
}
