// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub struct S(*mut u8);
unsafe impl Sync for S {}
unsafe impl Send for S {}
fn main() {}
}
