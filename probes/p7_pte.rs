// SPDX-License-Identifier: MPL-2.0
// Probe derived from Asterinas OSTD 12374d133; see probes/cases.json.
#![no_std]
use core::sync::atomic::{AtomicUsize, Ordering};
const BASE: usize = 0xffff_ffc0_0000_0000 << 9;
#[repr(C)] #[derive(Clone, Copy)] pub struct Pte(usize);
unsafe fn store_pte(ptr: *mut Pte, new_val: Pte, ordering: Ordering) { let a = unsafe { AtomicUsize::from_ptr(ptr.cast()) }; a.store(new_val.0, ordering) }
pub unsafe fn write_pte(paddr: usize, idx: usize, pte: Pte) { let ptr = (paddr + BASE) as *mut Pte; unsafe { store_pte(ptr.add(idx), pte, Ordering::Release) } }
// simplified variants
pub unsafe fn write_pte_nonatomic(paddr: usize, idx: usize, pte: usize) { let ptr = (paddr + BASE) as *mut usize; unsafe { *ptr.add(idx) = pte } }
pub unsafe fn write_pte_ptr(ptr: *mut usize, idx: usize, pte: usize) { unsafe { *ptr.add(idx) = pte } }
