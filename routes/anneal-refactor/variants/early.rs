// SPDX-License-Identifier: MPL-2.0
#![no_std]
pub fn next_free(used: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < used.len() {
        if used[i] == 0 { return i; }
        i += 1;
    }
    i
}
