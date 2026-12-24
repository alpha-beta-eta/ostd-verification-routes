// SPDX-License-Identifier: MPL-2.0
// Probe derived from Asterinas OSTD 12374d133; see probes/cases.json.
#![no_std]
#![feature(ptr_metadata)]
use core::{cell::UnsafeCell, mem::MaybeUninit, any::Any, sync::atomic::{AtomicU64, Ordering}};
pub trait AnyFrameMeta: Any + Send + Sync {}
type FrameMetaVtablePtr = core::ptr::DynMetadata<dyn AnyFrameMeta>;
const REF_COUNT_UNUSED: u64 = u64::MAX; const REF_COUNT_MAX: u64 = i64::MAX as u64;
#[repr(C)] pub struct MetaSlot { storage: UnsafeCell<[u8; 40]>, ref_count: AtomicU64, vtable_ptr: UnsafeCell<MaybeUninit<FrameMetaVtablePtr>>, in_list: AtomicU64 }
fn abort() -> ! { loop { core::hint::spin_loop() } }
impl MetaSlot {
    pub unsafe fn inc_ref_count(&self) {
        let last_ref_cnt = self.ref_count.fetch_add(1, Ordering::Relaxed);
        debug_assert!(last_ref_cnt != 0 && last_ref_cnt != REF_COUNT_UNUSED);
        if last_ref_cnt >= REF_COUNT_MAX { abort(); }
    }
}
