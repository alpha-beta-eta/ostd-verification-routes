// SPDX-License-Identifier: MPL-2.0
// REWRITE of the body: `*p = v` became `p.write(v)`, because Flux does not check raw derefs.
#[flux_rs::sig(fn(ptr: *mut[@p] usize, idx: usize, pte: usize)
    requires p.addr >= p.base && p.addr > 0 && p.addr % 8 == 0 && (idx + 1) * 8 <= p.size)]
pub unsafe fn write_pte_ptr(ptr: *mut usize, idx: usize, pte: usize) {
    unsafe { ptr.add(idx).write(pte) }
}
