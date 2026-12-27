// SPDX-License-Identifier: MPL-2.0
// <XNode>::is_marked, libs/xarray/src/node.rs:181, with Mark::is_marked (mark.rs:42)
#![allow(unused_imports, dead_code, unused_variables)]
use vstd::prelude::*;
verus! {
// ===== trusted environment =====
pub enum Ordering { Acquire }
#[verifier::external_body] pub struct AtomicU64 { x: u8 }
impl AtomicU64 { /// Any value: other threads may write.
    #[verifier::external_body] pub fn load(&self, o: Ordering) -> u64 { unimplemented!() } }

// ===== code =====
pub const NUM_MARKS: usize = 4;
pub struct Mark { pub inner: AtomicU64 }
impl Mark {
    pub fn is_marked(&self, offset: u8) -> bool
        requires offset < 64,
    {
        self.inner.load(Ordering::Acquire) & (1u64 << offset as u64) != 0 // CHANGED: literal suffix
    }
}

pub enum XMark { Mark0, Mark1, Mark2 }
impl XMark {
    pub fn index(&self) -> (r: usize) ensures r < 3 {
        match self { XMark::Mark0 => 0, XMark::Mark1 => 1, XMark::Mark2 => 2 }
    }
}

/// Height::height_offset (node.rs:88), CHANGED: the shift is a parameter. Any result is below 64.
pub fn height_offset(index: u64, shift: u8) -> (r: u8)
    requires shift < 64,
    ensures r < 64,
{
    assert(((index >> shift) & 63) < 64) by (bit_vector);
    ((index >> shift) & 63) as u8
}

pub struct XNode { pub marks: [Mark; NUM_MARKS] } // the other fields and the type parameter are not used here
impl XNode {
    // Only caller: Cursor::is_marked (cursor.rs:333). mark is XMark::index() < 3. off is the cursor state's
    // operation_offset, set only by move_to (cursor.rs:44, height_offset masks with 63) and by find_marked
    // (cursor.rs:240, where the loop has excluded 64 and next_marked returns at most 63).
    pub fn is_marked(&self, offset: u8, mark: usize) -> bool
        requires mark < NUM_MARKS, offset < 64,
    {
        self.marks[mark].is_marked(offset)
    }
}

/// The body of the closure in Cursor::is_marked, with the state from move_to.
fn caller(node: &XNode, index: u64, shift: u8, mark: XMark) -> bool
    requires shift < 64,
{
    let off = height_offset(index, shift);
    node.is_marked(off, mark.index())
}
}
