// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::sync::atomic::{AtomicU64, Ordering};
verus! {
pub fn f(a: &AtomicU64) -> bool { a.compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire).is_ok() }
fn main() {}
}
