// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use core::arch::asm;
verus! {
pub fn f() { unsafe { asm!("nop") } }
fn main() {}
}
