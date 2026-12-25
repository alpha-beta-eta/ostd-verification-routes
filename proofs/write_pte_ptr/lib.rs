// SPDX-License-Identifier: MPL-2.0
#![no_std]
// Simplified from PageTableGuard::write_pte in Asterinas 12374d133
// (ostd/src/mm/page_table/node/mod.rs:229): the pointer is a parameter instead
// of paddr_to_vaddr(self.paddr()), an entry is a plain usize, and the write is
// an ordinary store instead of an atomic one.
pub unsafe fn write_pte_ptr(ptr: *mut usize, idx: usize, pte: usize) {
    unsafe { *ptr.add(idx) = pte }
}
