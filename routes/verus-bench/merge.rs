// SPDX-License-Identifier: MPL-2.0
// FileRange::merge of Asterinas 2912c5390 (kernel/core/src/fs/vfs/range_lock/range.rs),
// taken from routes/range-lock/range_lock_core.rs. The body is unchanged except
// that `errno!(EINVAL, ..)` is `()`.
use vstd::prelude::*;

verus! {

pub struct FileRange { start: usize, end: usize }

pub enum FileRangeChange { Same, Expanded, Shrunk }

impl FileRange {
    pub closed spec fn s(&self) -> usize { self.start }
    pub closed spec fn e(&self) -> usize { self.end }

    pub fn merge(&mut self, other: &Self) -> (r: Result<FileRangeChange, ()>)
        ensures
            old(self).e() < other.s() || other.e() < old(self).s() ==>
                r == Err::<FileRangeChange, ()>(()) && *final(self) == *old(self),
            !(old(self).e() < other.s() || other.e() < old(self).s()) ==>
                final(self).s() == if other.s() < old(self).s() { other.s() } else { old(self).s() },
            !(old(self).e() < other.s() || other.e() < old(self).s()) ==>
                final(self).e() == if other.e() > old(self).e() { other.e() } else { old(self).e() },
            !(old(self).e() < other.s() || other.e() < old(self).s()) ==>
                r == Ok::<FileRangeChange, ()>(
                    if other.s() < old(self).s() || other.e() > old(self).e() { FileRangeChange::Expanded }
                    else { FileRangeChange::Same }),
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

} // verus!
