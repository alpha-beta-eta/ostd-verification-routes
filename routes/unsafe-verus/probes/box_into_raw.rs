// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub fn f(b: Box<u64>) -> *mut u64 { Box::into_raw(b) }
fn main() {}
}
