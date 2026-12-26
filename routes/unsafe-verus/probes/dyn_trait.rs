// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
pub trait T { fn g(&self) -> u8; }
pub fn f(x: &dyn T) -> u8 { x.g() }
fn main() {}
}
