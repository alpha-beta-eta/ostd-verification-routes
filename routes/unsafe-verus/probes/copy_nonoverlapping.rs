// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::ptr;
verus! {
pub unsafe fn f(d: *mut u8, s: *const u8, n: usize) { unsafe { ptr::copy_nonoverlapping(s, d, n) } }
fn main() {}
}
