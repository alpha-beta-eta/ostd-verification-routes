// SPDX-License-Identifier: MPL-2.0
// Compiled to assembly only, never run. The asm! in `with_nomem` has the same
// instructions and options as OSTD's x86 `enable_local_and_halt`.
#![crate_type = "lib"]
#![no_std]
use core::arch::asm;
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[no_mangle]
pub static mut READY: u32 = 0;
#[no_mangle]
pub static FLAG: AtomicU32 = AtomicU32::new(0);

#[no_mangle]
pub unsafe fn with_nomem() {
    READY = 1;
    asm!("sti", "hlt", options(nomem, nostack, preserves_flags));
    READY = 2;
}

#[no_mangle]
pub unsafe fn without_nomem() {
    READY = 1;
    asm!("sti", "hlt", options(nostack, preserves_flags));
    READY = 2;
}

#[no_mangle]
pub unsafe fn atomic_with_nomem() {
    FLAG.store(1, Relaxed);
    asm!("sti", "hlt", options(nomem, nostack, preserves_flags));
    FLAG.store(2, Relaxed);
}
