// SPDX-License-Identifier: MPL-2.0
#![cfg_attr(flux, flux::defs {
    qualifier Past(i: int, n: int, start: int) { i > n => i == start }
})]
#[flux_rs::sig(fn(used: &[u8][@n], start: usize) -> usize{r: r >= start && (r > n => r == start)})]
pub fn next_free(used: &[u8], start: usize) -> usize {
    let mut i = start;
    while i <= used.len() && used[i] != 0 {
        i += 1;
    }
    i
}
