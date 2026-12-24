// SPDX-License-Identifier: MPL-2.0
// Adapted from Ralf Jung, "How to use storytelling to fit inline assembly into
// Rust" (2026-03-13). Writing through a shared reference in asm! is UB, so the
// printed answer depends on the optimization level.
use std::arch::asm;

#[inline(never)]
fn innocent(x: &i32) {
    unsafe { asm!("mov dword ptr [{x}], 0", x = in(reg) x) }
}

fn main() {
    let x = 1;
    innocent(&x);
    println!("{}", x == 1);
}
