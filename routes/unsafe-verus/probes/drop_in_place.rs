// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::ptr;
verus! {
pub unsafe fn f(p: *mut u64) { unsafe { ptr::drop_in_place(p) } }
fn main() {}
}
