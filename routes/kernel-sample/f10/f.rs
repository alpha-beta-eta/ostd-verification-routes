// SPDX-License-Identifier: MPL-2.0
// n=10: FileSystemDevice::alloc_and_fill_request_buf,
// core/comps/virtio/src/device/filesystem/device/mod.rs:216.
#![allow(dead_code, unused_variables, unused_imports)]
use vstd::prelude::*;

verus! {

global size_of usize == 8;
global layout ReqHeader is size == 40, align == 8;

#[derive(Debug)]
pub struct OstdError;
pub enum FuseError { LengthOverflow, ResourceAlloc(OstdError), Other }
#[derive(Clone, Copy)]
pub struct FuseUnique(pub u64);
#[derive(Clone, Copy)]
pub struct FuseNodeId(pub u64);
#[repr(u32)]
#[derive(Clone, Copy)]
pub enum FuseOpcode { Lookup = 1, Forget = 2 } // only its cast to u32 matters; other variants left out

/// libs/aster-fuse/src/header.rs:9
#[repr(C)]
pub struct ReqHeader {
    len: u32, opcode: u32, unique: FuseUnique, nodeid: FuseNodeId,
    uid: u32, gid: u32, pid: u32, total_extlen: u16, padding: u16,
}
impl ReqHeader {
    pub const fn new(len: u32, opcode: u32, unique: FuseUnique, nodeid: FuseNodeId) -> Self {
        Self { len, opcode, unique, nodeid, uid: 0, gid: 0, pid: 0, total_extlen: 0, padding: 0 }
    }
}

// ===== trusted environment =====
/// ASSUMED, not established for all callers: local IRQs are enabled. DmaStream::alloc_uninit, reached for large
/// buffers and for new pool pages, has debug_assert!(irq::is_local_enabled()) (ostd dma_stream.rs).
pub uninterp spec fn irqs_enabled() -> bool;

#[verifier::external_body]
pub struct VmWriter { x: usize }
impl VmWriter {
    pub uninterp spec fn avail(self) -> int;
    /// VmWriter<Infallible>::write_val (ostd/src/mm/io/mod.rs:690): fails only if the value does not fit.
    #[verifier::external_body]
    pub fn write_val(&mut self, v: &ReqHeader) -> (r: Result<(), OstdError>)
        ensures
            old(self).avail() >= size_of::<ReqHeader>() ==> r is Ok && final(self).avail() == old(self).avail() - size_of::<ReqHeader>(),
    { unimplemented!() }
}

/// Arc<Slice<DmaBuffer<ToDevice>>>; the slice is 0..len.
#[verifier::external_body]
pub struct FuseRequestBuf { x: usize }
impl FuseRequestBuf {
    pub uninterp spec fn len(self) -> int;
    /// ToDevice::CAN_WRITE_TO_DEVICE, so the AccessDenied branch of the three storage kinds is dead
    /// (dma-pool buffer.rs, arena.rs, lib.rs; ostd dma_stream.rs); limited to the slice (mem_obj_slice.rs:116).
    #[verifier::external_body]
    pub fn writer(&self) -> (r: Result<VmWriter, OstdError>)
        ensures r is Ok, r->Ok_0.avail() == self.len(),
    { unimplemented!() }
    /// Syncs exactly the slice range, which Slice::new checked against the storage; the only error is out of range.
    #[verifier::external_body]
    pub fn sync_to_device(&self) -> (r: Result<(), OstdError>)
        ensures r is Ok,
    { unimplemented!() }
}

#[verifier::external_body]
pub struct VirtiofsDmaPool { x: usize }
impl VirtiofsDmaPool {
    /// pool.rs alloc_buf: Err for len 0 or out of memory, otherwise the slice 0..len.
    #[verifier::external_body]
    pub fn alloc_request_buf(&self, len: usize) -> (r: Result<FuseRequestBuf, OstdError>)
        requires irqs_enabled(),
        ensures r is Ok ==> r->Ok_0.len() == len,
    { unimplemented!() }
}

pub trait FuseOperation {
    /// Any length: names come from user space.
    fn body_len(&self) -> usize;
    fn opcode(&self) -> FuseOpcode;
    /// Returns an error if the writer is too small.
    fn write_body(&mut self, writer: &mut VmWriter) -> Result<(), FuseError>;
}

// ===== the function =====
pub struct FileSystemDevice { to_device_pool: VirtiofsDmaPool }

impl FileSystemDevice {
    fn alloc_and_fill_request_buf<Op: FuseOperation>( // was `&mut impl FuseOperation`
        &self,
        nodeid: FuseNodeId,
        operation: &mut Op,
        unique: FuseUnique,
        data_buf_len: usize,
    ) -> Result<FuseRequestBuf, FuseError>
        requires irqs_enabled(),
    {
        // ok_or / map_err with `?` are spelled as matches throughout; `as u32` may truncate, as in the original
        let request_buf_len = match (size_of::<ReqHeader>() as u32)
            .checked_add(#[verifier::truncate] (operation.body_len() as u32)) {
            Some(v) => v,
            None => return Err(FuseError::LengthOverflow),
        };
        // was u32::try_from(data_buf_len)
        let data_buf_len = if data_buf_len <= u32::MAX as usize { data_buf_len as u32 } else { return Err(FuseError::LengthOverflow) };

        let total_len = match request_buf_len.checked_add(data_buf_len) {
            Some(v) => v,
            None => return Err(FuseError::LengthOverflow),
        };

        let request_buf = match self
            .to_device_pool
            .alloc_request_buf(request_buf_len as usize) {
            Ok(b) => b,
            Err(e) => return Err(FuseError::ResourceAlloc(e)),
        };

        let request_header = ReqHeader::new(total_len, operation.opcode() as u32, unique, nodeid);

        let mut writer = request_buf.writer().unwrap();
        writer.write_val(&request_header).unwrap();
        operation.write_body(&mut writer)?;

        request_buf.sync_to_device().unwrap();

        Ok(request_buf)
    }
}

} // verus!
