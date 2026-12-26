// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::mem;
verus! {
pub fn f(x: u32) -> [u8; 4] { unsafe { mem::transmute::<u32, [u8; 4]>(x) } }
fn main() {}
}
