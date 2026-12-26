// SPDX-License-Identifier: MPL-2.0
// The un-simplified shape of PageTableGuard::write_pte: int-to-ptr plus an atomic store.
use vstd::prelude::*;
use core::sync::atomic::{AtomicUsize, Ordering};
verus! {
pub unsafe fn write_pte(vaddr: usize, idx: usize, pte: usize) {
    let ptr = vaddr as *mut AtomicUsize;
    unsafe { (*ptr.add(idx)).store(pte, Ordering::Relaxed) }
}
fn main() {}
}
