// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::ptr;
verus! {
pub unsafe fn f(d: *mut u8, n: usize) { unsafe { ptr::write_bytes(d, 0, n) } }
fn main() {}
}
