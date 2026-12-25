// SPDX-License-Identifier: MPL-2.0
// Not derived from OSTD: the smallest functions with a guard, a possible
// panic, and a debug assertion. See probes/cases.json.
#![no_std]
pub struct Guard(u32);
impl Drop for Guard {
    fn drop(&mut self) { self.0 = 0; }
}
fn double(x: u32) -> u32 { x.wrapping_mul(2) }
pub fn guard_only(x: u32) -> u32 { let g = Guard(x); g.0 }
pub fn guard_across_call(x: u32) -> u32 { let g = Guard(x); double(g.0) }
pub fn index(a: &[u32], i: usize) -> u32 { a[i] }
pub fn unwrap(x: Option<u32>) -> u32 { x.unwrap() }
pub fn add(x: u32, y: u32) -> u32 { x + y }
pub fn debug_asserted(x: u32) -> u32 { debug_assert!(x < 10); x }
