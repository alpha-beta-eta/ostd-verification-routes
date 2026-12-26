// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub unsafe fn f(p: *const u64) -> *const u64 { unsafe { p.add(1) } }
fn main() {}
}
