// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::mem::MaybeUninit;
verus! {
pub fn f() -> u64 { let mut m = MaybeUninit::<u64>::uninit(); m.write(3); unsafe { m.assume_init() } }
fn main() {}
}
