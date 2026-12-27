// SPDX-License-Identifier: MPL-2.0
// storage_of is a SAFE function here, as in OSTD; the body is the verbatim get_unchecked one.
pub const NR_CPUS: usize = 4;

/// Invariant: the number is less than NR_CPUS.
#[flux_rs::refined_by(id: int)]
#[flux_rs::invariant(id < NR_CPUS)]
pub struct CpuId(#[flux_rs::field({u32[id] | id < NR_CPUS})] u32);

impl CpuId {
    #[flux_rs::sig(fn() -> CpuId[0])]
    pub fn bsp() -> Self {
        Self(0)
    }

    #[flux_rs::sig(fn(raw_id: usize) -> Option<CpuId[raw_id]>[raw_id < NR_CPUS])]
    pub fn from_raw(raw_id: usize) -> Option<Self> {
        if raw_id <= NR_CPUS { Some(Self(raw_id as u32)) } else { None }
    }
}

pub fn storage_of(storages: &[usize; NR_CPUS], cpu_id: CpuId) -> usize {
    unsafe { *storages.get_unchecked(cpu_id.0 as usize) }
}
