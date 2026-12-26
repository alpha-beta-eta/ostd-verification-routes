// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub fn f(a: usize) -> *mut u64 { a as *mut u64 }
fn main() {}
}
