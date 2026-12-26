// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::sync::atomic::{AtomicU64, Ordering};
verus! {
pub unsafe fn f<'a>(p: *mut u64) -> &'a AtomicU64 { unsafe { AtomicU64::from_ptr(p) } }
fn main() {}
}
