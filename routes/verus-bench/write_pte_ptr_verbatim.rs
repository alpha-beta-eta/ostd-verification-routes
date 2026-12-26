// SPDX-License-Identifier: MPL-2.0
// Verbatim body of anneal-ostd-eval/proofs/write_pte_ptr, no permissions.
use vstd::prelude::*;
verus! {
pub unsafe fn write_pte_ptr(ptr: *mut usize, idx: usize, pte: usize) {
    unsafe { *ptr.add(idx) = pte }
}
fn main() {}
}
