// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::mem::size_of;
verus! {
global size_of usize == 8;
#[repr(C)] pub struct H { a: u32, b: u64 }
global layout H is size == 16, align == 8;
pub fn f() -> (r: usize) ensures r == 16 { size_of::<H>() }
fn main() {}
}
