// SPDX-License-Identifier: MPL-2.0
#![no_std]
use core::{
    cell::UnsafeCell,
    marker::PhantomData,
    sync::atomic::{AtomicBool, Ordering},
};

// The lock functions are those of SpinLock in Asterinas 2a18de486
// (ostd/src/sync/spin.rs). SpinLockGuard is left out: its drop takes a `&mut`
// to a struct that holds a reference, which Anneal cannot capture in concurrent
// mode. `bump` does what a caller does from lock() to the drop of the guard,
// without the preemption guard.
pub struct PreemptDisabled;

#[repr(transparent)]
pub struct SpinLock<T: ?Sized, G = PreemptDisabled> {
    phantom: PhantomData<G>,
    inner: SpinLockInner<T>,
}

struct SpinLockInner<T: ?Sized> {
    lock: AtomicBool,
    val: UnsafeCell<T>,
}

impl<T: ?Sized, G> SpinLock<T, G> {
    fn acquire_lock(&self) {
        while !self.try_acquire_lock() {
            core::hint::spin_loop();
        }
    }

    fn try_acquire_lock(&self) -> bool {
        self.inner
            .lock
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
    }

    unsafe fn release_lock(&self) {
        self.inner.lock.store(false, Ordering::Release);
    }
}

pub fn bump(l: &SpinLock<u64>) {
    l.acquire_lock();
    unsafe { *l.inner.val.get() += 1 };
    unsafe { l.release_lock() };
}
