// SPDX-License-Identifier: MPL-2.0
// write_pte_ptr with a Verus PointsTo permission: the signature gains a tracked argument.
use vstd::prelude::*;
use vstd::raw_ptr::*;
verus! {
pub fn write_pte_ptr(ptr: *mut usize, Tracked(perm): Tracked<&mut PointsTo<usize>>, pte: usize)
    requires old(perm).ptr() == ptr,
    ensures final(perm).ptr() == ptr, final(perm).opt_value() == MemContents::Init(pte),
{
    ptr_mut_write(ptr, Tracked(perm), pte);
}
fn main() {}
}
