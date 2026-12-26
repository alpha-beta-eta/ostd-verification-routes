// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use vstd::raw_ptr::*;
verus! {
// int-to-ptr in Verus: the integer must come with a ghost IsExposed token.
pub fn f(p: *mut u64) -> (q: *mut u64) ensures q@.addr == p@.addr {
  let tracked_prov = expose_provenance(p);
  let a = p as usize;
  with_exposed_provenance(a, tracked_prov)
}
fn main() {}
}
