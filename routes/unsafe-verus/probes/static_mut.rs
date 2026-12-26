// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
static mut COUNTER: u64 = 0;
pub fn f() { unsafe { COUNTER = 1; } }
fn main() {}
}
