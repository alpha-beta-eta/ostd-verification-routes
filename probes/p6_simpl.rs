// SPDX-License-Identifier: MPL-2.0
// Probe derived from Asterinas OSTD 12374d133; see probes/cases.json.
#![no_std]
use core::{cell::UnsafeCell, sync::atomic::{AtomicBool, Ordering}};
pub struct SpinLock { lock: AtomicBool, val: UnsafeCell<u64> }
impl SpinLock {
    pub fn acquire_lock(&self) { while !self.try_acquire_lock() { core::hint::spin_loop(); } }
    pub fn try_acquire_lock(&self) -> bool { self.lock.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok() }
    pub unsafe fn release_lock(&self) { self.lock.store(false, Ordering::Release); }
}
