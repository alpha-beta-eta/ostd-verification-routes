// SPDX-License-Identifier: MPL-2.0
// n=9: DeviceInner::init, core/comps/virtio/src/device/block/device.rs:160.
// The function's own panic points are the two `const` asserts. Its callees contain unwraps on MMIO accesses and a
// `todo!()` (mmio num_queues with 512 queues); `well_behaved(id)` names the device for which these do not fire.
#![allow(dead_code, unused_variables, unused_imports)]
use std::sync::Arc;
use vstd::prelude::*;

macro_rules! log { ($($t:tt)*) => { () } }

verus! {

global size_of usize == 8;
global layout BlockReq is size == 16, align == 8;
global layout BlockResp is size == 1, align == 1;

pub const PAGE_SIZE: usize = 4096; // ostd::mm::PAGE_SIZE on x86-64
#[repr(C)]
pub struct BlockReq { type_: u32, reserved: u32, sector: u64 }
#[repr(C)]
pub struct BlockResp { pub status: u8 }
pub const REQ_SIZE: usize = 16; // was size_of::<BlockReq>(): exec size_of is not callable in a const; checked by sizes()
pub const RESP_SIZE: usize = 1; // was size_of::<BlockResp>()
pub const SECTOR_SIZE: usize = 512;
proof fn sizes() ensures size_of::<BlockReq>() == REQ_SIZE, size_of::<BlockResp>() == RESP_SIZE {}

// ===== trusted environment =====
/// ASSUMED, not established: no MMIO access of the device faults, status bits are known, fewer than 512 queues.
pub uninterp spec fn well_behaved(dev: int) -> bool;

/// ASSUMED: DmaStream::alloc has debug_assert!(irq::is_local_enabled()).
pub uninterp spec fn irqs_enabled() -> bool;

pub enum CreationError { InvalidArgs, ResourceAlloc, Transport }
pub enum VirtioDeviceError { UnsupportedConfig, ResourceAlloc(OstdError), Creation(CreationError), Transport(VirtioTransportError) }
pub struct OstdError;
pub struct VirtioTransportError;
// The From impls behind `?`.
impl vstd::std_specs::convert::FromSpecImpl<CreationError> for VirtioDeviceError {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(e: CreationError) -> Self { VirtioDeviceError::Creation(e) }
}
impl From<CreationError> for VirtioDeviceError {
    fn from(e: CreationError) -> (r: Self) { VirtioDeviceError::Creation(e) }
}
impl vstd::std_specs::convert::FromSpecImpl<VirtioTransportError> for VirtioDeviceError {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(e: VirtioTransportError) -> Self { VirtioDeviceError::Transport(e) }
}
impl From<VirtioTransportError> for VirtioDeviceError {
    fn from(e: VirtioTransportError) -> (r: Self) { VirtioDeviceError::Transport(e) }
}

#[verifier::external_body]
pub struct DeviceTransport { x: u8 }
#[verifier::external_body]
pub struct TransportLock { x: u8 }
#[verifier::external_body]
pub struct ConfigManager { x: u8 }
#[verifier::external_body]
pub struct VirtQueue { x: u8 }
#[verifier::external_body]
pub struct DmaStream { x: u8 }
#[verifier::external_body]
pub struct SyncIdAlloc { x: u8 }
#[verifier::external_body]
pub struct SubmittedMap { x: u8 }
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct SpinLock<T> { x: T }
#[derive(Clone, Copy)]
pub struct BlockFeatures { bits: u64 }
pub enum Callback { ConfigChange(Arc<DeviceInner>), Irq(Arc<DeviceInner>) }

impl DeviceTransport {
    pub uninterp spec fn id(self) -> int;
    #[verifier::external_body]
    pub fn read_device_features(&self) -> u64 requires well_behaved(self.id()) { unimplemented!() }
    #[verifier::external_body]
    pub fn num_queues(&self) -> u16 requires well_behaved(self.id()) { unimplemented!() }
    #[verifier::external_body]
    pub fn register_cfg_callback(&mut self, f: Callback) -> (r: Result<(), VirtioTransportError>)
        requires well_behaved(old(self).id()), ensures final(self).id() == old(self).id() { unimplemented!() }
    #[verifier::external_body]
    pub fn register_queue_callback(&mut self, i: u16, f: Callback, single: bool) -> (r: Result<(), VirtioTransportError>)
        requires well_behaved(old(self).id()), ensures final(self).id() == old(self).id() { unimplemented!() }
    #[verifier::external_body]
    pub fn finish_init(&mut self)
        requires well_behaved(old(self).id()), ensures final(self).id() == old(self).id() { unimplemented!() }
}
impl TransportLock {
    pub uninterp spec fn id(self) -> int;
    #[verifier::external_body]
    pub fn new(t: DeviceTransport) -> (r: Self) ensures r.id() == t.id() { unimplemented!() }
    /// The transport behind the lock is never replaced (its only uses are here).
    #[verifier::external_body]
    pub fn lock(&self) -> (r: Box<DeviceTransport>) ensures r.id() == self.id() { unimplemented!() }
}
impl ConfigManager {
    pub uninterp spec fn id(self) -> int;
    #[verifier::external_body]
    pub fn new_manager(t: &DeviceTransport) -> (r: Self) requires well_behaved(t.id()), ensures r.id() == t.id() { unimplemented!() }
    #[verifier::external_body]
    pub fn read_config(&self) requires well_behaved(self.id()) { unimplemented!() }
    #[verifier::external_body]
    pub fn block_size(&self) -> usize requires well_behaved(self.id()) { unimplemented!() }
}
impl VirtQueue {
    #[verifier::external_body]
    pub fn new(idx: u16, size: u16, t: &mut DeviceTransport) -> (r: Result<Self, CreationError>)
        requires well_behaved(old(t).id()), size > 0, irqs_enabled(),
        ensures final(t).id() == old(t).id() { unimplemented!() }
}
impl DmaStream {
    #[verifier::external_body]
    pub fn alloc(nframes: usize, coherent: bool) -> Result<Self, OstdError> requires nframes > 0, irqs_enabled() { unimplemented!() }
}
impl SyncIdAlloc {
    #[verifier::external_body]
    pub fn with_capacity(n: usize) -> Self requires n > 0 { unimplemented!() }
}
impl SubmittedMap {
    #[verifier::external_body]
    pub fn new() -> Self { unimplemented!() }
}
impl<T> SpinLock<T> {
    #[verifier::external_body]
    pub fn new(x: T) -> Self { SpinLock { x } }
}
impl BlockFeatures {
    pub const BLK_SIZE: u64 = 1 << 6;
    #[verifier::external_body]
    pub fn negotiated_with_device(f: u64) -> Self { unimplemented!() }
    #[verifier::external_body]
    pub fn contains(&self, f: u64) -> bool { unimplemented!() }
}
pub const fn sector_size() -> usize { SECTOR_SIZE }

// ===== the function =====
pub struct DeviceInner {
    config_manager: ConfigManager,
    features: BlockFeatures,
    queue: SpinLock<VirtQueue>,
    transport: TransportLock,
    block_requests: Arc<DmaStream>,
    block_responses: Arc<DmaStream>,
    id_allocator: SyncIdAlloc,
    submitted_requests: SpinLock<SubmittedMap>,
}

impl DeviceInner {
    const QUEUE_SIZE: u16 = 64;

    fn init(mut device_transport: DeviceTransport) -> Result<Arc<Self>, VirtioDeviceError>
        requires well_behaved(device_transport.id()), irqs_enabled(),
    {
        let config_manager = ConfigManager::new_manager(&device_transport); // was .as_ref()

        let config = config_manager.read_config();
        log!("virio_blk_config = {:?}", config);

        let features =
            BlockFeatures::negotiated_with_device(device_transport.read_device_features());

        let block_size = if features.contains(BlockFeatures::BLK_SIZE) {
            config_manager.block_size()
        } else {
            sector_size() // was VirtioBlockConfig::sector_size()
        };
        if block_size != sector_size() {
            log!("block size {} is not supported yet", block_size);
            return Err(VirtioDeviceError::UnsupportedConfig);
        }

        let num_queues = device_transport.num_queues();
        if num_queues != 1 {
            log!("Multi-Queue ... using the first queue");
        }

        let queue = VirtQueue::new(0, Self::QUEUE_SIZE, &mut device_transport)?; // was .as_mut()

        // map_err(VirtioDeviceError::ResourceAlloc)? spelled as a match
        let block_requests = Arc::new(match DmaStream::alloc(1, false) { Ok(d) => d, Err(e) => return Err(VirtioDeviceError::ResourceAlloc(e)) });
        let block_responses = Arc::new(match DmaStream::alloc(1, false) { Ok(d) => d, Err(e) => return Err(VirtioDeviceError::ResourceAlloc(e)) });
        // was `const { assert!(..) }`: a runtime computation here, with the overflow check, then a proof
        let a = Self::QUEUE_SIZE as usize * REQ_SIZE;
        let b = Self::QUEUE_SIZE as usize * RESP_SIZE;
        assert(a <= PAGE_SIZE);
        assert(b <= PAGE_SIZE);

        let device = Arc::new(Self {
            config_manager,
            features,
            queue: SpinLock::new(queue),
            transport: TransportLock::new(device_transport), // was SpinLock::new
            block_requests,
            block_responses,
            id_allocator: SyncIdAlloc::with_capacity(Self::QUEUE_SIZE as usize),
            submitted_requests: SpinLock::new(SubmittedMap::new()), // was BTreeMap::new()
        });

        // The two closures only call handle_irq / handle_config_change later; here they are data.
        let cloned_device = device.clone();
        let handle_irq = Callback::Irq(cloned_device);

        let cloned_device = device.clone();
        let handle_config_change = Callback::ConfigChange(cloned_device);

        {
            let mut transport = device.transport.lock();
            transport.register_cfg_callback(handle_config_change)?;
            transport.register_queue_callback(0, handle_irq, false)?;
            transport.finish_init();
        }

        Ok(device)
    }
}

} // verus!
