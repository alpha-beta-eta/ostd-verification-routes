// SPDX-License-Identifier: MPL-2.0
use core::sync::atomic::{AtomicU64, Ordering};
pub fn inc_count(count: &AtomicU64) {
    count.fetch_add(1, Ordering::Relaxed);
}
