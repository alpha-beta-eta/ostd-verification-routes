// SPDX-License-Identifier: MPL-2.0
// Probe derived from Asterinas OSTD 12374d133; see probes/cases.json.
#![no_std]
use core::{cell::UnsafeCell, sync::atomic::{AtomicU64, Ordering}};
const REF_COUNT_MAX: u64 = i64::MAX as u64;
fn abort() -> ! { loop { core::hint::spin_loop() } }
#[repr(C)] pub struct SlotStorage { storage: UnsafeCell<[u8; 40]>, ref_count: AtomicU64, in_list: AtomicU64 }
#[repr(C)] pub struct SlotCount { ref_count: AtomicU64, in_list: AtomicU64 }
impl SlotStorage { pub unsafe fn inc(&self) { let l = self.ref_count.fetch_add(1, Ordering::Relaxed); if l >= REF_COUNT_MAX { abort(); } } }
impl SlotCount { pub unsafe fn inc(&self) { let l = self.ref_count.fetch_add(1, Ordering::Relaxed); if l >= REF_COUNT_MAX { abort(); } } }
