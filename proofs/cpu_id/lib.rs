// SPDX-License-Identifier: MPL-2.0
#![no_std]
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
