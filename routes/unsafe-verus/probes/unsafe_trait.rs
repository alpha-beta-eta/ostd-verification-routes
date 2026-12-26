// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub unsafe trait Pod { fn size(&self) -> usize; }
pub struct A;
unsafe impl Pod for A { fn size(&self) -> usize { 0 } }
fn main() {}
}
