// SPDX-License-Identifier: MPL-2.0
// core/src/syscall/setxattr.rs:204 read_xattr_name_cstr_from_user
#![allow(dead_code)]
use std::ffi::CString;
use vstd::prelude::*;

// changed: the message is dropped
macro_rules! errno { ($e:ident, $m:expr) => { Error { errno: Errno::$e } } }

verus! {

pub type Vaddr = usize;

// Only the codes that matter here; the others are `OTHER`.
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Errno { ENAMETOOLONG, ERANGE, EFAULT, OTHER }
pub struct Error { pub errno: Errno }
type Result<T> = std::result::Result<T, Error>;
impl Error {
    pub fn error(&self) -> (r: Errno) ensures r == self.errno { self.errno }
}

pub const XATTR_NAME_MAX_LEN: usize = 255; // fs/vfs/fs_apis/xattr.rs:13

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCString(CString);

/// Exists only inside the task of a POSIX thread; built from a `Context`.
#[verifier::external_body]
pub struct CurrentUserSpace { x: u8 }
impl CurrentUserSpace {
    /// The thread has not dropped its Vmar; `vmar()` unwraps it (context.rs:80).
    pub uninterp spec fn has_vmar(self) -> bool;
    /// context.rs:195. Any address is allowed: a bad one is an error. The buffer grows up to `max_len`,
    /// so the length must be bounded (read_cstring.rs:12).
    #[verifier::external_body]
    pub fn read_cstring(&self, vaddr: Vaddr, max_len: usize) -> Result<CString>
        requires max_len <= 0x1000, self.has_vmar(),
    { unimplemented!() }
}

pub fn read_xattr_name_cstr_from_user(
    name_ptr: Vaddr,
    user_space: &CurrentUserSpace,
) -> (r: Result<CString>)
    // Callers setxattr.rs:115, getxattr.rs:95 and removexattr.rs:63 pass `ctx.user_space()` of the current
    // system call; only the thread's exit takes the Vmar away (posix_thread/exit.rs:117).
    requires user_space.has_vmar(),
    ensures r is Err ==> r->Err_0.errno != Errno::ENAMETOOLONG,
{
    user_space
        .read_cstring(name_ptr, XATTR_NAME_MAX_LEN + 1)
        // changed: the closure has a type and an `ensures`
        .map_err(|err: Error| -> (e: Error) ensures e.errno != Errno::ENAMETOOLONG {
            if err.error() == Errno::ENAMETOOLONG {
                errno!(ERANGE, "xattr name too long")
            } else {
                err
            }
        })
}

} // verus!
