#![no_std]
pub mod paddr_to_vaddr {
// SPDX-License-Identifier: MPL-2.0
// Extracted from Asterinas ostd/src/mm/kspace/mod.rs (12374d133), x86-64 constants.
// The debug_assert! is dropped: Anneal captures with debug assertions off, and
// its dead panic branch would otherwise select the experimental Profile v2.
pub type Paddr = usize;
pub type Vaddr = usize;
const ADDR_WIDTH_SHIFT: usize = 48 - 39;
pub const LINEAR_MAPPING_BASE_VADDR: Vaddr = 0xffff_ffc0_0000_0000 << ADDR_WIDTH_SHIFT;
pub fn paddr_to_vaddr(pa: Paddr) -> usize {
    pa + LINEAR_MAPPING_BASE_VADDR
}
}
pub mod next_free {
// SPDX-License-Identifier: MPL-2.0
// Same job as IdAlloc::update_first_available_id in Asterinas 12374d133
// (ostd/libs/id-alloc/src/lib.rs:157), which scans a bitmap with the external
// crate bitvec. Written here as a plain loop over a byte slice.
pub fn next_free(used: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < used.len() && used[i] != 0 {
        i += 1;
    }
    i
}
}
pub mod cpu_id {
// SPDX-License-Identifier: MPL-2.0
// Adapted from CpuId and StaticStorage::get_ptr_on_target in Asterinas
// 12374d133 (ostd/src/cpu/id.rs:15, ostd/src/cpu/local/static_cpu_local.rs:109).
// Changes: the number of CPUs is a constant instead of a static set at boot;
// from_raw is TryFrom::try_from with Option instead of Result; the table of
// CPU-local storages is a parameter with one entry per CPU, BSP included.
//
// storage_of is a safe function in OSTD and relies on the invariant of CpuId.
// It is marked unsafe here because Anneal accepts a precondition only on an
// unsafe function; Spec.lean states that the safe version cannot be verified.
pub const NR_CPUS: usize = 4;

/// Invariant: the number is less than NR_CPUS.
pub struct CpuId(u32);

impl CpuId {
    pub fn bsp() -> Self {
        Self(0)
    }

    pub fn from_raw(raw_id: usize) -> Option<Self> {
        if raw_id < NR_CPUS { Some(Self(raw_id as u32)) } else { None }
    }
}

pub unsafe fn storage_of(storages: &[usize; NR_CPUS], cpu_id: CpuId) -> usize {
    unsafe { *storages.get_unchecked(cpu_id.0 as usize) }
}
}
pub mod write_pte_ptr {
// SPDX-License-Identifier: MPL-2.0
// Simplified from PageTableGuard::write_pte in Asterinas 12374d133
// (ostd/src/mm/page_table/node/mod.rs:229): the pointer is a parameter instead
// of paddr_to_vaddr(self.paddr()), an entry is a plain usize, and the write is
// an ordinary store instead of an atomic one.
pub unsafe fn write_pte_ptr(ptr: *mut usize, idx: usize, pte: usize) {
    unsafe { *ptr.add(idx) = pte }
}
}
pub mod inc_count {
// SPDX-License-Identifier: MPL-2.0
use core::sync::atomic::{AtomicU64, Ordering};
// The atomic step of MetaSlot::inc_ref_count in Asterinas 12374d133
// (ostd/src/mm/frame/meta.rs), without the overflow check that follows it.
pub fn inc_count(count: &AtomicU64) {
    count.fetch_add(1, Ordering::Relaxed);
}
}
