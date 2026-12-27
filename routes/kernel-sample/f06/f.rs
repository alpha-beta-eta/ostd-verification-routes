// SPDX-License-Identifier: MPL-2.0
// core/src/util/net/addr/family.rs:285 write_c_socket_address_util
#![allow(dead_code)]
use core::cmp::min;
use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub type Vaddr = usize;
pub struct Error;
type Result<T> = std::result::Result<T, Error>;

// ===== trusted environment =====
/// ostd-pod: the bytes of the whole value.
pub trait Pod: Copy + Sized {
    fn as_bytes(&self) -> (r: &[u8])
        ensures r@.len() == vstd::layout::size_of::<Self>();
}

#[verifier::external_body]
pub struct ThreadLocal { x: u8 }
#[verifier::external_body]
pub struct CurrentTask { x: u8 }
#[verifier::external_body]
pub struct CurrentUserSpace<'a> { x: &'a ThreadLocal }

/// The code runs in the task of a POSIX thread that has not dropped its Vmar.
pub uninterp spec fn in_user_task() -> bool;
pub uninterp spec fn has_thread_local(t: CurrentTask) -> bool;

/// ostd::task::Task::current
#[verifier::external_body]
fn task_current() -> (r: Option<CurrentTask>)
    ensures in_user_task() ==> r is Some && has_thread_local(r->0),
{ unimplemented!() }

/// AsThreadLocal::as_thread_local
#[verifier::external_body]
fn as_thread_local(t: &CurrentTask) -> (r: Option<&ThreadLocal>)
    ensures has_thread_local(*t) ==> r is Some,
{ unimplemented!() }

impl<'a> CurrentUserSpace<'a> {
    #[verifier::external_body]
    fn new(thread_local: &'a ThreadLocal) -> CurrentUserSpace<'a> { unimplemented!() }
    /// VmIo::write_bytes; it unwraps the Vmar (context.rs:80). Any `dest` is allowed: a bad one is an error.
    #[verifier::external_body]
    fn write_bytes(&self, dest: Vaddr, buf: &[u8]) -> Result<()>
        requires in_user_task(),
    { unimplemented!() }
}

// ===== the function =====
// Utility function to write a C socket address to user space.
fn write_c_socket_address_util<TCSockAddr, TSockAddr>(
    addr: TSockAddr,
    dest: Vaddr,
    max_len: usize,
) -> (r: Result<usize>)
where
    TCSockAddr: Pod + From<TSockAddr>,
    // The callers family.rs:258, 263, 274, 277 are reached only from system calls.
    requires in_user_task(),
    ensures r is Ok ==> r->Ok_0 == vstd::layout::size_of::<TCSockAddr>(),
{
    let c_socket_addr = TCSockAddr::from(addr);
    let actual_len = size_of::<TCSockAddr>();
    let written_len = min(actual_len, max_len);

    // changed: the macro current_userspace!() is expanded by hand (context.rs:49)
    CurrentUserSpace::new(as_thread_local(&task_current().unwrap()).unwrap())
        .write_bytes(dest, &c_socket_addr.as_bytes()[..written_len])?;

    Ok(actual_len)
}

} // verus!
