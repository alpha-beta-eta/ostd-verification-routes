// SPDX-License-Identifier: MPL-2.0
// n=15: BlockSet::write_slice (default method), core/comps/mlsdisk/src/layers/0-bio/block_set.rs:42.
// The kernel has no caller except the forwarding impls (block_set.rs:96) and a unit test (block_set.rs:219), so the
// precondition on offset + buf.len() is not established by anybody. Without it, offset = usize::MAX with a 1-byte
// buffer overflows in the addition.
#![allow(dead_code, unused_variables, unused_imports)]
use vstd::prelude::*;

macro_rules! return_errno_with_msg { ($e:ident, $m:expr) => { return Err(Error::$e) } }

verus! {

global size_of usize == 8;

pub enum Error { InvalidArgs }
type Result<T> = std::result::Result<T, Error>;
pub type BlockId = usize;
pub const BLOCK_SIZE: usize = 4096;

// ===== block_buf.rs =====
pub struct Buf(Vec<u8>);
pub struct BufRef<'a>(&'a [u8]);
pub struct BufMut<'a>(&'a mut [u8]);

impl Buf {
    pub closed spec fn view(self) -> Seq<u8> { self.0@ }

    /// block_buf.rs:29. `vec![0; n]` panics above isize::MAX bytes, hence the precondition.
    #[verifier::external_body]
    pub fn alloc(num_blocks: usize) -> (r: Result<Self>)
        requires num_blocks * BLOCK_SIZE <= isize::MAX,
        ensures
            r is Err <==> num_blocks == 0,
            r is Ok ==> r->Ok_0@.len() == num_blocks * BLOCK_SIZE,
    { unimplemented!() }
    pub fn as_slice(&self) -> (r: &[u8])
        ensures r@ == self@,
    { self.0.as_slice() }
    pub fn as_mut_slice(&mut self) -> (r: &mut [u8])
        ensures r@ == old(self)@, final(self)@ == final(r)@,
    { self.0.as_mut_slice() }
    pub fn as_ref(&self) -> BufRef<'_> { BufRef(self.as_slice()) }
    /// The callee may change the bytes; a slice cannot change its length.
    #[verifier::external_body]
    pub fn as_mut(&mut self) -> (r: BufMut<'_>)
        ensures final(self)@.len() == old(self)@.len(),
    { BufMut(self.as_mut_slice()) }
}

/// `dst[a..b].copy_from_slice(src)`: panics on a bad range or on different lengths.
#[verifier::external_body]
fn copy_into(dst: &mut [u8], a: usize, b: usize, src: &[u8])
    requires a <= b <= old(dst)@.len(), src@.len() == b - a,
    ensures final(dst)@.len() == old(dst)@.len(),
{ dst[a..b].copy_from_slice(src) }

pub trait BlockSet {
    fn read(&self, pos: BlockId, buf: BufMut) -> Result<()>;
    fn write(&self, pos: BlockId, buf: BufRef) -> Result<()>;
    fn nblocks(&self) -> usize;

    fn write_slice(&self, offset: usize, buf: &[u8]) -> Result<()>
        requires offset + buf@.len() + BLOCK_SIZE <= isize::MAX, // NOT established: there is no caller
    {
        let start_pos = offset / BLOCK_SIZE;
        // was (offset + buf.len()).div_ceil(BLOCK_SIZE)
        let sum = offset + buf.len();
        let end_pos = if sum % BLOCK_SIZE == 0 { sum / BLOCK_SIZE } else { sum / BLOCK_SIZE + 1 };
        if end_pos > self.nblocks() {
            return_errno_with_msg!(InvalidArgs, "write_slice position is out of range");
        }
        let nblocks = end_pos - start_pos;
        let mut blocks = Buf::alloc(nblocks)?;

        // Maybe we should read the first block partially.
        let start_offset = offset % BLOCK_SIZE;
        if start_offset != 0 {
            let mut start_block = Buf::alloc(1)?;
            self.read(start_pos, start_block.as_mut())?;
            // was blocks.as_mut_slice()[..start_offset].copy_from_slice(&start_block.as_slice()[..start_offset])
            copy_into(blocks.as_mut_slice(), 0, start_offset, vstd::slice::slice_subrange(start_block.as_slice(), 0, start_offset));
        }

        // Copy the input buffer to the write buffer.
        let end_offset = start_offset + buf.len();
        copy_into(blocks.as_mut_slice(), start_offset, end_offset, buf);

        // Maybe we should read the last block partially.
        if end_offset % BLOCK_SIZE != 0 { // was !end_offset.is_multiple_of(BLOCK_SIZE)
            let mut end_block = Buf::alloc(1)?;
            // Not a panic, but wrong: the last block is end_pos - 1, not end_pos.
            self.read(end_pos, end_block.as_mut())?;
            let len = blocks.as_slice().len(); // `[end_offset..]`
            let end_len = end_block.as_slice().len(); // `[end_offset % BLOCK_SIZE..]`
            copy_into(blocks.as_mut_slice(), end_offset, len, vstd::slice::slice_subrange(end_block.as_slice(), end_offset % BLOCK_SIZE, end_len));
        }

        // Write blocks.
        self.write(start_pos, blocks.as_ref())?;
        Ok(())
    }
}

} // verus!
