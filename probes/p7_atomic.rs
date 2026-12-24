// SPDX-License-Identifier: MPL-2.0
// Probe derived from Asterinas OSTD 12374d133; see probes/cases.json.
#![no_std]
use core::sync::atomic::{AtomicUsize, Ordering};
pub unsafe fn store_at(p: *mut usize, v: usize) { let a = unsafe { AtomicUsize::from_ptr(p) }; a.store(v, Ordering::Release) }
pub fn store_ref(a: &AtomicUsize, v: usize) { a.store(v, Ordering::Release) }
pub fn store_table(t: &[AtomicUsize; 512], i: usize, v: usize) { if i < 512 { t[i].store(v, Ordering::Release) } }
