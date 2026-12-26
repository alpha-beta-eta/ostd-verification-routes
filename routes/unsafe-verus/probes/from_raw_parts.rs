// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::slice;
verus! {
pub unsafe fn f<'a>(p: *const u8, n: usize) -> &'a [u8] { unsafe { slice::from_raw_parts(p, n) } }
fn main() {}
}
