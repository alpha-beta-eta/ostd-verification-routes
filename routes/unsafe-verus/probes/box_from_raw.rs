// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub unsafe fn f(p: *mut u64) -> Box<u64> { unsafe { Box::from_raw(p) } }
fn main() {}
}
