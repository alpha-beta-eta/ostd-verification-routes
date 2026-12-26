// SPDX-License-Identifier: MPL-2.0
// Kani harnesses on unmodified OSTD functions (asterinas 2912c5390).
// Appended to ostd/src/lib.rs as `#[cfg(kani)] mod kani_proofs;`.
use crate::arch::mm::PagingConsts;
use crate::mm::{nr_subpage_per_huge, page_size, PagingConstsTrait, PagingLevel};
use crate::mm::{Infallible, VmReader, VmWriter};

/// page_size for every level of the x86-64 page table: no panic, and the exact value.
/// Anneal could not capture this function (ilog2).
#[kani::proof]
fn page_size_all_levels() {
    let level: PagingLevel = kani::any();
    kani::assume(level >= 1 && level <= PagingConsts::NR_LEVELS);
    let s = page_size::<PagingConsts>(level);
    assert!(s == 4096usize << (9 * (level as usize - 1)));
    assert!(nr_subpage_per_huge::<PagingConsts>() == 512);
}

/// Level 0 is outside the contract: the subtraction overflows (a panic with overflow checks).
#[kani::proof]
#[kani::should_panic]
fn page_size_level_zero_panics() {
    let _ = page_size::<PagingConsts>(0);
}

/// VmReader::read over two kernel buffers: in bounds, copies exactly min(remain, avail)
/// bytes, and the bytes match. Anneal could not capture this function.
#[kani::proof]
#[kani::unwind(8)]
fn vm_reader_read_copies() {
    let src: [u8; 4] = kani::any();
    let mut dst: [u8; 6] = kani::any();
    let a: usize = kani::any();
    let b: usize = kani::any();
    kani::assume(a <= 4 && b <= 6);
    let n;
    {
        let mut r: VmReader<'_, Infallible> = VmReader::from(&src[a..]);
        let mut w: VmWriter<'_, Infallible> = VmWriter::from(&mut dst[b..]);
        n = r.read(&mut w);
        assert!(r.remain() == 4 - a - n);
        assert!(w.avail() == 6 - b - n);
    }
    assert!(n == (4 - a).min(6 - b));
    let mut i = 0;
    while i < n {
        assert!(dst[b + i] == src[a + i]);
        i += 1;
    }
}
