// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::mem::size_of;
verus! {
#[repr(C)] pub struct H { a: u32, b: u64 }
pub fn f() -> usize ensures true { size_of::<H>() }
fn main() {}
}
