// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub fn f(p: *mut u64) -> *mut u8 { p.cast::<u8>() }
fn main() {}
}
