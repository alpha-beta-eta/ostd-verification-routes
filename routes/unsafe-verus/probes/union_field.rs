// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
#[repr(C)] pub union U { a: u32, b: [u8; 4] }
pub fn f(u: U) -> u32 { unsafe { u.a } }
fn main() {}
}
