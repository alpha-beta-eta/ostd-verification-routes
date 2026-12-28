// Compiled only, to see what the compiler does to sp between two functions.
#![no_std]
extern "C" { fn run_user(ctx: *mut u8); fn fill(p: *mut u8); }
#[no_mangle] #[inline(never)]
pub unsafe fn callee(ctx: *mut u8) -> u8 {
    let mut a = [7u8; 4096];
    fill(a.as_mut_ptr());
    run_user(ctx);
    a[5]
}
