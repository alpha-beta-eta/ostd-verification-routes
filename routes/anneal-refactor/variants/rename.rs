// SPDX-License-Identifier: MPL-2.0
#![no_std]
pub fn next_free(bitmap: &[u8], from: usize) -> usize {
    let mut pos = from;
    while pos < bitmap.len() && bitmap[pos] != 0 {
        pos += 1;
    }
    pos
}
