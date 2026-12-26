// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub unsafe fn f(p: *const u64) -> u64 { unsafe { p.read() } }
fn main() {}
}
