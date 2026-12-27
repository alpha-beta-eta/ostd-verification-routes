// SPDX-License-Identifier: MPL-2.0
// core/src/vm/page_cache/vmo/mod.rs:652 Vmo::write
#![allow(dead_code, unused_variables)]
use core::cmp::min;
use std::ops::Range;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub const PAGE_SIZE: usize = 4096;
pub struct Error;
type Result<T> = std::result::Result<T, Error>;

// ===== trusted environment =====
pub assume_specification[ usize::div_ceil ](a: usize, b: usize) -> (r: usize)
    requires b != 0,
    ensures r == (a + b - 1) / b as int,
;

#[verifier::external_body]
pub struct Vmo { x: std::sync::atomic::AtomicUsize }
#[verifier::external_body]
pub struct CachePage { x: u8 }
#[verifier::external_body]
pub struct VmReader { x: u8 }
#[verifier::external_body]
pub struct BackedVmo<'a> { vmo: &'a Arc<Vmo> }

impl VmReader {
    #[verifier::external_body]
    pub fn remain(&self) -> usize { unimplemented!() }
}

pub uninterp spec fn cap<T>(v: Vec<T>) -> nat;

/// `Vec::with_capacity`: vstd says nothing about the capacity, the documentation gives at least `n`.
#[verifier::external_body]
fn vec_with_capacity<T>(n: usize) -> (v: Vec<T>)
    requires n <= 32, // so no capacity overflow
    ensures v@.len() == 0, cap(v) >= n,
{ Vec::with_capacity(n) }

/// What both writers need to avoid their own panics: `align_up(range.end)` does not overflow (mod.rs:1416,
/// 972) and a batch can hold a page, or `page_batch.last().unwrap()` fails (mod.rs:759, 1015, via 806).
pub open spec fn write_pre(range: Range<usize>, page_offset: usize, batch: Vec<(usize, CachePage)>) -> bool {
    &&& range.start < range.end && range.end <= usize::MAX - (PAGE_SIZE - 1)
    &&& page_offset == range.start as int % PAGE_SIZE as int
    &&& batch@.len() == 0 && cap(batch) >= 1
}

impl<'a> BackedVmo<'a> {
    #[verifier::external_body]
    fn write(&self, range: &Range<usize>, page_offset: &mut usize, reader: &mut VmReader,
        page_batch: &mut Vec<(usize, CachePage)>) -> Result<()>
        requires write_pre(*range, *old(page_offset), *old(page_batch)),
    { unimplemented!() }
}

impl Vmo {
    const PAGE_BATCH_CAPACITY: usize = 32;

    /// An atomic load; may differ between calls. Every store is a multiple of the page size:
    /// options.rs:102 (creation) and page_cache/mod.rs:275 (resize), the only two.
    #[verifier::external_body]
    pub fn size(&self) -> (r: usize)
        ensures r as int % PAGE_SIZE as int == 0,
    { unimplemented!() }

    #[verifier::external_body]
    fn as_backed_vmo(self: &Arc<Self>) -> Option<BackedVmo<'_>> { unimplemented!() }

    #[verifier::external_body]
    fn write_anonymous_pages(self: &Arc<Self>, range: &Range<usize>, page_offset: &mut usize, reader: &mut VmReader,
        page_batch: &mut Vec<(usize, CachePage)>) -> Result<()>
        requires write_pre(*range, *old(page_offset), *old(page_batch)),
    { unimplemented!() }

    /// Writes data from `reader` into the VMO at `offset`.
    // No precondition.
    pub fn write(self: &Arc<Self>, offset: usize, reader: &mut VmReader) -> Result<()> {
        let write_len = reader.remain().min(self.size().saturating_sub(offset));
        if write_len == 0 {
            return Ok(());
        }
        let write_end = offset + write_len;

        let write_range = offset..write_end;
        let mut page_offset = offset % PAGE_SIZE;
        // changed: Vec::with_capacity is replaced by the wrapper above
        let mut page_batch = vec_with_capacity(min(
            write_range.len().div_ceil(PAGE_SIZE),
            Self::PAGE_BATCH_CAPACITY,
        ));

        if let Some(backed_vmo) = self.as_backed_vmo() {
            backed_vmo.write(&write_range, &mut page_offset, reader, &mut page_batch)
        } else {
            self.write_anonymous_pages(&write_range, &mut page_offset, reader, &mut page_batch)
        }
    }
}

} // verus!
