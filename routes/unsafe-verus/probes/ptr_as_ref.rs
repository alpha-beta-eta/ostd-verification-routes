// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub unsafe fn f<'a>(p: *const u64) -> &'a u64 { unsafe { &*p } }
fn main() {}
}
