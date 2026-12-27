use vstd::prelude::*;
verus! {
pub fn g() { unsafe { core::arch::asm!("nop"); } }
}
