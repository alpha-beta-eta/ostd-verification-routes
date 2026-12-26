// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub fn f(a: &[u8]) -> *const u8 { a.as_ptr() }
fn main() {}
}
