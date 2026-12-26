// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::hint;
verus! {
pub fn f(x: u8) -> u8 requires x < 2 { match x { 0 => 1, 1 => 2, _ => unsafe { hint::unreachable_unchecked() } } }
fn main() {}
}
