// SPDX-License-Identifier: MPL-2.0
#![no_std]
// FileRange::merge of Asterinas 2912c5390 (kernel/core/src/fs/vfs/range_lock/range.rs),
// taken from routes/range-lock/range_lock_core.rs. The body is unchanged except
// that `errno!(EINVAL, ..)` is `()`.
pub struct FileRange { start: usize, end: usize }

pub enum FileRangeChange { Same, Expanded, Shrunk }

impl FileRange {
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
