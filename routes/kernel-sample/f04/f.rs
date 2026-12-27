// SPDX-License-Identifier: MPL-2.0
// core/comps/mlsdisk/src/layers/5-disk/data_buf.rs:135 <DataBlock as Debug>::fmt
#![allow(dead_code)]
use std::fmt;
use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub const BLOCK_SIZE: usize = 0x1000; // 0-bio/mod.rs:22

pub struct DataBlock([u8; BLOCK_SIZE]);

/// `f.debug_struct(name).field(field, value).finish()`: formats a byte slice, no panic of its own.
#[verifier::external_body]
fn debug_struct_1(f: &mut fmt::Formatter<'_>, name: &str, field: &str, value: &&[u8]) -> fmt::Result {
    f.debug_struct(name).field(field, value).finish()
}

impl DataBlock {
    // changed: an inherent method instead of `impl Debug`; the builder chain (it takes `&dyn Debug`)
    // is one call to the wrapper above. The slice expression is unchanged.
    // No precondition.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_struct_1(f, "DataBlock",
            "first 16 bytes", &&self.0[..16])
    }
}

} // verus!
