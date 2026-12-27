// SPDX-License-Identifier: MPL-2.0
// core/src/process/credentials/file_capabilities.rs:152 FileCapabilities::read_u32_le
#![allow(dead_code)]
use vstd::prelude::*;

// changed: the message is dropped
macro_rules! errno { ($e:ident, $m:expr) => { Error::$e } }

verus! {

global size_of usize == 8;
broadcast use vstd::layout::group_layout_axioms;

pub enum Error { EINVAL }
type Result<T> = std::result::Result<T, Error>;

/// Reads a little-endian word from a serialized file-capability xattr.
// changed: free function instead of an associated one
fn read_u32_le(bytes: &[u8], word_index: usize) -> (r: Result<u32>)
    // All callers pass a literal 0..=5: file_capabilities.rs:96, 119, 120, 124, 125, 128, 129, 148.
    requires word_index <= 5,
    ensures r is Ok <==> 4 * word_index + 4 <= bytes@.len(),
{
    let start = word_index * size_of::<u32>();
    let end = start + size_of::<u32>();
    let Some(word_bytes) = bytes.get(start..end) else {
        return Err(errno!(EINVAL, "file capabilities are truncated"));
    };

    // changed: the array length `size_of::<u32>()` is written 4
    let mut word = [0u8; 4];
    word.copy_from_slice(word_bytes);
    Ok(u32::from_le_bytes(word))
}

} // verus!
