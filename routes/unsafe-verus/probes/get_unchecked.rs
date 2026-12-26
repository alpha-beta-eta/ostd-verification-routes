// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub fn f(a: &[u8]) -> u8 requires a.len() > 0 { unsafe { *a.get_unchecked(0) } }
fn main() {}
}
