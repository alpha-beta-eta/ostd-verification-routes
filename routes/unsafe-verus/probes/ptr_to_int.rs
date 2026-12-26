// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub fn f(p: *mut u64) -> usize { p as usize }
fn main() {}
}
