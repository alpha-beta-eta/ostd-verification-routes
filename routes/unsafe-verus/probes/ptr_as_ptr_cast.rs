// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub fn f(p: *mut u64) -> *mut u8 { p as *mut u8 }
fn main() {}
}
