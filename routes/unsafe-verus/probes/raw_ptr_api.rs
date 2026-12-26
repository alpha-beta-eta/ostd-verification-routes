// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use vstd::raw_ptr::*;
verus! {
pub fn f(p: *const u64, Tracked(perm): Tracked<&PointsTo<u64>>) -> (r: u64)
  requires perm.ptr() == p, perm.is_init(), ensures r == perm.value()
{ *ptr_ref(p, Tracked(perm)) }
fn main() {}
}
