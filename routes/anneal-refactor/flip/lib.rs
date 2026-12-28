// SPDX-License-Identifier: MPL-2.0
#![no_std]
pub fn next_free(used: &[u8], start: usize) -> usize {
    let mut i = start;
    while used.len() > i && 0 != used[i] {
        i = i + 1;
    }
    i
}
