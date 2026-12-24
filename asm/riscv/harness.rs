// SPDX-License-Identifier: MPL-2.0
// Links OSTD's unmodified RISC-V assembly for `run.py`. OSTD_RISCV is the
// absolute path of `ostd/src/arch/riscv` in an Asterinas checkout.
#![no_std]
#![no_main]
use core::arch::{asm, global_asm};

global_asm!(
    include_str!(concat!(env!("OSTD_RISCV"), "/mm/atomic_cmpxchg_fallible.S")),
    SSTATUS_SUM = const 1usize << 18,
);
global_asm!(
    include_str!(concat!(env!("OSTD_RISCV"), "/mm/atomic_load_fallible.S")),
    SSTATUS_SUM = const 1usize << 18,
);
global_asm!(
    include_str!(concat!(env!("OSTD_RISCV"), "/trap/trap.S")),
    SSTATUS_FS_MASK = const 0b11usize << 13,
    SSTATUS_SUM = const 1usize << 18,
);

unsafe extern "C" {
    fn __atomic_cmpxchg_fallible(ptr: *mut u32, old: u32, new: u32) -> u64;
    fn __atomic_load_fallible(ptr: *const u32) -> u64;
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn do_load(ptr: *const u32) -> u64 {
    unsafe { __atomic_load_fallible(ptr) }
}

// The compiler passes `old`, so the calling convention is the real one.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn do_cas(ptr: *mut u32, old: *const u32, new: u32) -> u64 {
    unsafe { __atomic_cmpxchg_fallible(ptr, *old, new) }
}

// Stands for a handler that slept and was resumed on a hart whose CPU-local
// base is 0x2222.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn trap_handler(_frame: *mut u8) {
    unsafe { asm!("li gp, 0x2222") }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
