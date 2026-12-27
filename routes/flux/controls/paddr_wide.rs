// SPDX-License-Identifier: MPL-2.0
pub type Paddr = usize;
pub type Vaddr = usize;
const ADDR_WIDTH_SHIFT: usize = 48 - 39;
pub const LINEAR_MAPPING_BASE_VADDR: Vaddr = 0xffff_ffc0_0000_0000 << ADDR_WIDTH_SHIFT;
#[flux_rs::sig(fn(pa: usize{pa <= 0x8000_0000_0000}) -> usize[pa + 0xffff_8000_0000_0000])]
pub fn paddr_to_vaddr(pa: Paddr) -> usize {
    pa + LINEAR_MAPPING_BASE_VADDR
}
