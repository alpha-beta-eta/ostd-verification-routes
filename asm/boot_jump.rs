// SPDX-License-Identifier: MPL-2.0
// Compiled to assembly only, never run. `call` has the same asm! as
// `call_aster_entrypoint` in OSTD's x86-64 bzImage setup code.
#![crate_type = "lib"]
#![no_std]
use core::arch::asm;

#[inline(always)]
unsafe fn call(entry: *const (), params: *mut u8) -> ! {
    asm!("mov rsi, {1}", "mov rax, {0}", "jmp rax",
         in(reg) entry, in(reg) params, options(noreturn))
}

// The entry point is a constant, as in OSTD.
#[no_mangle]
pub unsafe extern "C" fn const_entry(params: *mut u8) -> ! {
    call(0x8001200 as _, params)
}

// The entry point arrives in rsi, so the first instruction overwrites it.
#[no_mangle]
pub unsafe extern "C" fn entry_in_rsi(params: *mut u8, entry: *const ()) -> ! {
    call(entry, params)
}

#[no_mangle]
pub unsafe extern "C" fn fixed(params: *mut u8, entry: *const ()) -> ! {
    asm!("jmp {0}", in(reg) entry, in("rsi") params, options(noreturn))
}
