// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::ptr;
verus! {
pub unsafe fn f(p: *const u32) -> u32 { unsafe { ptr::read_volatile(p) } }
fn main() {}
}
