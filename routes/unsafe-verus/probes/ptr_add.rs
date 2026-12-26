// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub fn f(p: *const u64) -> *const u64 { p.wrapping_add(1) }
fn main() {}
}
