// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub unsafe fn get(p: &[u8], i: usize) -> u8 requires i < p.len() { p[i] }
pub fn caller(p: &[u8]) -> u8 requires p.len() > 0 { unsafe { get(p, 0) } }
fn main() {}
}
