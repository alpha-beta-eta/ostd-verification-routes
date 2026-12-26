// SPDX-License-Identifier: MPL-2.0
// Verbatim anneal-ostd-eval/proofs/inc_count with core atomics.
use vstd::prelude::*;
use core::sync::atomic::{AtomicU64, Ordering};
verus! {
pub fn inc_count(count: &AtomicU64) {
    count.fetch_add(1, Ordering::Relaxed);
}
fn main() {}
}
