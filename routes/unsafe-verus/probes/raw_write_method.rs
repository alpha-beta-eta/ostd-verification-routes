// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub unsafe fn f(p: *mut u64) { unsafe { p.write(1) } }
fn main() {}
}
