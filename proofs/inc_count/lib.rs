// SPDX-License-Identifier: MPL-2.0
#![no_std]
use core::sync::atomic::{AtomicU64, Ordering};
// The atomic step of MetaSlot::inc_ref_count in Asterinas 12374d133
// (ostd/src/mm/frame/meta.rs), without the overflow check that follows it.
pub fn inc_count(count: &AtomicU64) {
    count.fetch_add(1, Ordering::Relaxed);
}
