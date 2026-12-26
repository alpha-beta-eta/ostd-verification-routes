// SPDX-License-Identifier: MPL-2.0
// CpuId with a Verus type invariant; storage_of stays a SAFE function, as in OSTD.
use vstd::prelude::*;
verus! {
pub const NR_CPUS: usize = 4;
pub struct CpuId(u32);
impl CpuId {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool { (self.0 as int) < NR_CPUS }

    pub fn bsp() -> Self { Self(0) }

    pub fn from_raw(raw_id: usize) -> (r: Option<Self>)
        ensures r is Some <==> raw_id < NR_CPUS,
    {
        if raw_id < NR_CPUS { Some(Self(raw_id as u32)) } else { None }
    }
}
pub fn storage_of(storages: &[usize; NR_CPUS], cpu_id: CpuId) -> usize {
    proof { use_type_invariant(&cpu_id); }
    storages[cpu_id.0 as usize]
}
fn main() {}
}
