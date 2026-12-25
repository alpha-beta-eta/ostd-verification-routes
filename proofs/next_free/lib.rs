// SPDX-License-Identifier: MPL-2.0
#![no_std]
// Same job as IdAlloc::update_first_available_id in Asterinas 12374d133
// (ostd/libs/id-alloc/src/lib.rs:157), which scans a bitmap with the external
// crate bitvec. Written here as a plain loop over a byte slice.
pub fn next_free(used: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < used.len() && used[i] != 0 {
        i += 1;
    }
    i
}
