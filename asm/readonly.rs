// SPDX-License-Identifier: MPL-2.0
// Compiled to assembly only, never run. The first asm! has the same template
// and options as the 4-byte case of OSTD's x86 `read_once`.
#![crate_type = "lib"]
#![no_std]
use core::arch::asm;

macro_rules! mmio_read {
    ($p:expr $(, $opt:ident)?) => {{
        let v: u64;
        asm!("mov {0:e}, [{1}]", out(reg) v, in(reg) $p,
             options(nostack, preserves_flags $(, $opt)?));
        v as u32
    }};
}

// Each function reads `buf`, reads a device register, then reads `buf` again.
#[no_mangle]
pub unsafe fn with_readonly(reg: *const u32, buf: *const u32) -> (u32, u32) {
    let a = *buf;
    let s = mmio_read!(reg, readonly);
    (a ^ *buf, s)
}

#[no_mangle]
pub unsafe fn without_readonly(reg: *const u32, buf: *const u32) -> (u32, u32) {
    let a = *buf;
    let s = mmio_read!(reg);
    (a ^ *buf, s)
}

#[no_mangle]
pub unsafe fn volatile_with_readonly(reg: *const u32, buf: *const u32) -> (u32, u32) {
    let a = buf.read_volatile();
    let s = mmio_read!(reg, readonly);
    (a ^ buf.read_volatile(), s)
}
