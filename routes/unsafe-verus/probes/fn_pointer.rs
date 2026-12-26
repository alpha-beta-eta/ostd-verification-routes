// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub fn f(g: fn(u8) -> u8) -> u8 { g(1) }
fn main() {}
}
