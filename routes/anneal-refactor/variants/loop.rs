// SPDX-License-Identifier: MPL-2.0
#![no_std]
pub fn next_free(used: &[u8], start: usize) -> usize {
    let mut i = start;
    loop {
        if i >= used.len() || used[i] == 0 { break; }
        i += 1;
    }
    i
}
