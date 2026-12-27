// SPDX-License-Identifier: MPL-2.0
// <BlockAllocator>::claim, core/src/fs/fs_impls/ext4/allocator.rs:49
#![allow(unused_imports, dead_code, unused_variables)]
use vstd::prelude::*;
verus! {
pub enum Error { ENOSPC }
type Result<T> = std::result::Result<T, Error>;
macro_rules! errno { ($e:ident, $m:expr) => { Error::$e } }

pub struct Capacity { pub free: u32, pub inflight: u32 }

// ===== trusted environment =====
/// ostd Mutex. No invariant is attached: every acquisition may see any Capacity.
#[verifier::external_body] pub struct Mutex { x: u8 }
#[verifier::external_body] pub struct MutexGuard<'a> { x: &'a Mutex }
impl<'a> MutexGuard<'a> { pub uninterp spec fn view(self) -> Capacity; }
impl Mutex { #[verifier::external_body] pub fn lock(&self) -> MutexGuard<'_> { unimplemented!() } }
impl<'a> MutexGuard<'a> {
    #[verifier::external_body] pub fn free(&self) -> (r: u32) ensures r == self@.free { unimplemented!() }
    #[verifier::external_body] pub fn inflight(&self) -> (r: u32) ensures r == self@.inflight { unimplemented!() }
    #[verifier::external_body] pub fn set_inflight(&mut self, v: u32)
        ensures final(self)@ == (Capacity { inflight: v, ..old(self)@ }) { unimplemented!() }
}
#[verifier::external_body] pub fn yield_now() { }

/// `core::mem::drop` of the guard: releases the lock.
#[verifier::external_body] pub fn drop_guard(x: MutexGuard<'_>) { }

pub assume_specification[ u32::min ](a: u32, b: u32) -> (r: u32)
    ensures r == if a <= b { a } else { b };

// ===== code =====
pub struct BlockAllocator { pub capacity: Mutex }
pub struct Reservation<'a> { pub allocator: &'a BlockAllocator, pub count: u32 }

impl BlockAllocator {
    // The loop has no decreases clause: it ends only when a competing Reservation is consumed or
    // dropped by another thread. That liveness fact is ASSUMED, not proved.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn claim(&self, count: u32, reserved_floor: u32) -> (r: Result<Reservation<'_>>)
        ensures r is Ok ==> 0 < r->Ok_0.count <= count,
    {
        loop {
            let mut capacity = self.capacity.lock();
            let reusable = capacity.free().saturating_sub(reserved_floor); // CHANGED: field -> getter
            let granted = count.min(reusable.saturating_sub(capacity.inflight()));
            if granted != 0 {
                let v = capacity.inflight() + granted; // CHANGED: `+=` through the guard
                capacity.set_inflight(v);
                return Ok(Reservation {
                    allocator: self,
                    count: granted,
                });
            }
            if reusable == 0 || capacity.inflight() == 0 {
                return Err(errno!(ENOSPC, "no free block capacity"));
            }
            drop_guard(capacity); // CHANGED: was drop(capacity)
            yield_now();
        }
    }
}
}
