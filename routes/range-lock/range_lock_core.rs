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
pub struct FileRange { start: usize, end: usize }

pub enum FileRangeChange { Same, Expanded, Shrunk }

pub enum OverlapWith { ToLeft, ToRight, InMiddle, Includes }

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RangeLockType { ReadLock = 0, WriteLock = 1, Unlock = 2 }

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RangeLockOwner(pub usize);

#[derive(Clone)]
pub struct RangeLock { owner: RangeLockOwner, type_: RangeLockType, range: FileRange }

impl FileRange {
    pub fn new(start: usize, end: usize) -> Result<Self, ()> {
        if start >= end {
            return Err(());
        }
        Ok(Self { start, end })
    }
    pub fn len(&self) -> usize { self.end - self.start }
    pub fn start(&self) -> usize { self.start }
    pub fn end(&self) -> usize { self.end }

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
    pub fn new(owner: RangeLockOwner, type_: RangeLockType, range: FileRange) -> Self {
        Self { owner, type_, range }
    }
    pub fn owner(&self) -> RangeLockOwner { self.owner }
    pub fn type_(&self) -> RangeLockType { self.type_ }
    pub fn range(&self) -> FileRange { self.range }
    pub fn start(&self) -> usize { self.range().start() }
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
    pub fn overlap_with(&self, other: &Self) -> Option<OverlapWith> {
        self.range().overlap_with(&other.range())
    }
    pub fn merge_with(&mut self, other: &Self) {
        self.range.merge(&other.range()).expect("merge range failed");
    }
    pub fn set_start(&mut self, new_start: usize) {
        self.range.set_start(new_start).expect("invalid new start");
    }
    pub fn set_end(&mut self, new_end: usize) {
        self.range.set_end(new_end).expect("invalid new end");
    }
}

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
        let pre_lock = &mut left[pre_idx];
        let next_lock = &mut right[0];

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
                        break;
                    }
                    OverlapWith::ToRight => {
                        next_lock.set_end(pre_lock.start());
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

pub fn unlock(list: &mut Vec<RangeLock>, lock: &RangeLock) {
    let mut skipped = 0;
    while let Some(idx) = list
        .iter()
        .skip(skipped)
        .position(|lk| lk.owner() == lock.owner())
    {
        // (idx + skipped) is the original position in list
        let idx = idx + skipped;
        let existing_lock = &mut list[idx];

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
                break;
            }
            OverlapWith::ToRight => {
                existing_lock.set_end(lock.start());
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
