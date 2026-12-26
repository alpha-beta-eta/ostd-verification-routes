// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {
unsafe extern "C" { fn ext(x: u64) -> u64; }
pub fn f() -> u64 { unsafe { ext(1) } }
fn main() {}
}
