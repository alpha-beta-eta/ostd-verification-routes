// Undefined behaviour that Flux accepts: a raw deref of null, no spec, default flags.
pub fn f() { let p: *mut usize = core::ptr::null_mut(); unsafe { *p = 1 } }
