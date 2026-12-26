// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::ptr;
verus! {
pub unsafe fn f(p: *mut u32) { unsafe { ptr::write_volatile(p, 1) } }
fn main() {}
}
