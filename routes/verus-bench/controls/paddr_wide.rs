// SPDX-License-Identifier: MPL-2.0
// Same function as anneal-ostd-eval/proofs/paddr_to_vaddr (asterinas ostd/src/mm/kspace/mod.rs).
use vstd::prelude::*;
verus! {
global size_of usize == 8;
pub type Paddr = usize;
pub type Vaddr = usize;
pub const ADDR_WIDTH_SHIFT: usize = 48 - 39;
pub const LINEAR_MAPPING_BASE_VADDR: Vaddr = 0xffff_ffc0_0000_0000usize << ADDR_WIDTH_SHIFT;

pub fn paddr_to_vaddr(pa: Paddr) -> (r: usize)
    requires pa < 0x1_0000_0000_0000,
    ensures r == pa + 0xffff_8000_0000_0000,
{
    assert(LINEAR_MAPPING_BASE_VADDR == 0xffff_8000_0000_0000usize) by (compute_only);
    pa + LINEAR_MAPPING_BASE_VADDR
}
fn main() {}
}
