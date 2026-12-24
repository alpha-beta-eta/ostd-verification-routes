// SPDX-License-Identifier: MPL-2.0
// Probe derived from Asterinas OSTD 12374d133; see probes/cases.json.
#![no_std]
use core::fmt::Debug;
pub type PagingLevel = u8;
pub trait PagingConstsTrait: Clone + Debug + Send + Sync + 'static {
    const BASE_PAGE_SIZE: usize; const NR_LEVELS: PagingLevel;
    const HIGHEST_TRANSLATION_LEVEL: PagingLevel; const PTE_SIZE: usize;
    const ADDRESS_WIDTH: usize; const VA_SIGN_EXT: bool;
}
#[derive(Clone, Debug)] pub struct PagingConsts {}
#[repr(C)] #[derive(Clone, Copy, Debug)] pub struct PageTableEntry(usize);
impl PagingConstsTrait for PagingConsts {
    const BASE_PAGE_SIZE: usize = 4096; const NR_LEVELS: PagingLevel = 4;
    const ADDRESS_WIDTH: usize = 48; const VA_SIGN_EXT: bool = true;
    const HIGHEST_TRANSLATION_LEVEL: PagingLevel = 2;
    const PTE_SIZE: usize = size_of::<PageTableEntry>();
}
pub const fn page_size<C: PagingConstsTrait>(level: PagingLevel) -> usize {
    C::BASE_PAGE_SIZE << (nr_subpage_per_huge::<C>().ilog2() as usize * (level as usize - 1))
}
pub const fn nr_subpage_per_huge<C: PagingConstsTrait>() -> usize { C::BASE_PAGE_SIZE / C::PTE_SIZE }
// simplified: ilog2(512) folded by hand
pub const fn page_size_noilog(level: PagingLevel) -> usize { 4096usize << (9usize * (level as usize - 1)) }
