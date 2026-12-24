// SPDX-License-Identifier: MPL-2.0
#![no_std]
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
