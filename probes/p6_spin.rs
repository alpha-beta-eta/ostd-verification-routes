// SPDX-License-Identifier: MPL-2.0
// Probe derived from Asterinas OSTD 12374d133; see probes/cases.json.
#![no_std]
use core::{cell::UnsafeCell, marker::PhantomData, sync::atomic::{AtomicBool, Ordering}};
pub trait SpinGuardian { type Guard; fn guard() -> Self::Guard; }
pub struct NoopGuard { _p: () }   // stand-in for DisabledPreemptGuard
pub enum Noop {}
impl SpinGuardian for Noop { type Guard = NoopGuard; fn guard() -> NoopGuard { NoopGuard { _p: () } } }
#[repr(transparent)] pub struct SpinLock<T: ?Sized, G = Noop> { phantom: PhantomData<G>, inner: SpinLockInner<T> }
struct SpinLockInner<T: ?Sized> { lock: AtomicBool, val: UnsafeCell<T> }
pub struct SpinLockGuard<'a, T: ?Sized, G: SpinGuardian> { guard: G::Guard, lock: &'a SpinLock<T, G> }
impl<T: ?Sized, G: SpinGuardian> SpinLock<T, G> {
    pub fn try_lock(&self) -> Option<SpinLockGuard<'_, T, G>> {
        let inner_guard = G::guard();
        if self.try_acquire_lock() { let lock_guard = SpinLockGuard { guard: inner_guard, lock: self }; return Some(lock_guard); }
        None
    }
    pub fn acquire_lock(&self) { while !self.try_acquire_lock() { core::hint::spin_loop(); } }
    pub fn try_acquire_lock(&self) -> bool { self.inner.lock.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok() }
    pub unsafe fn release_lock(&self) { self.inner.lock.store(false, Ordering::Release); }
}
impl<T: ?Sized, G: SpinGuardian> Drop for SpinLockGuard<'_, T, G> { fn drop(&mut self) { unsafe { self.lock.release_lock() }; } }
