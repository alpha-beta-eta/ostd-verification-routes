// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::cell::UnsafeCell;
verus! {
pub struct C(UnsafeCell<u64>);
impl C { pub fn set(&self, v: u64) { unsafe { *self.0.get() = v } } }
fn main() {}
}
