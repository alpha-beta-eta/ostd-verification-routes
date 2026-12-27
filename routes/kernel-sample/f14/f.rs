// SPDX-License-Identifier: MPL-2.0
// n=14: PtySlaveInode::new, core/src/fs/fs_impls/devpts/slave.rs:35, with its only caller
// DevPts::create_master_slave_pair (mod.rs:74), which holds the strong reference that makes `upgrade` succeed.
#![allow(dead_code, unused_variables, unused_imports)]
use std::sync::{Arc, Weak};
use vstd::prelude::*;

// chmod!/mkmod! from fs/file/inode_attr/mode.rs:146, on a plain u16 instead of the InodeMode bitflags
macro_rules! chmod {
    ($mode:expr) => { $mode };
    ($mode:expr, $who:ident + $perms:ident $(, $($rest:tt)*)?) => {
        chmod!(@apply $mode, $who, '+', $perms $(, $($rest)*)?)
    };
    (@apply $mode:expr, $who:ident, $op:expr, $perms:ident $(, $($rest:tt)*)?) => { verus_exec_expr!{{
        let mask: u16 = who_and_perms_to_mask!($who, $perms);
        let new_mode: u16 = match $op {
            '+' => $mode | mask,
            '-' => $mode & !mask,
            _ => { assert(false); vstd::pervasive::unreached() } // was unreachable!(); the '=' arm (unused here) left out
        };
        chmod!(new_mode $(, $($rest)*)?)
    }}};
}
macro_rules! mkmod { ($($args:tt)*) => { chmod!(0u16, $($args)*) }; }
macro_rules! who_and_perms_to_mask { ($who:ident, $perms:ident) => { who_to_mask!($who) & perms_to_mask!($perms) }; }
macro_rules! who_to_mask { (u) => { 0o700u16 }; (g) => { 0o070u16 }; }
macro_rules! perms_to_mask { (w) => { 0o222u16 }; (rw) => { 0o666u16 }; }

verus! {

global size_of usize == 8;

const BLOCK_SIZE: usize = 1024;
const FIRST_SLAVE_INO: u64 = 3;

pub enum Error { EIO }

// ===== trusted environment =====
/// Weak<DevPts>; opaque because Verus rejects the recursive type DevPts { this: Weak<DevPts> }.
#[verifier::external_body]
pub struct WeakDevPts { w: Weak<DevPts> }

/// Identity of the allocation behind an Arc / a Weak.
pub uninterp spec fn arc_id(a: Arc<DevPts>) -> int;
pub uninterp spec fn weak_id(w: WeakDevPts) -> int;

/// `Weak::upgrade` while the caller keeps a strong reference to the same allocation.
#[verifier::external_body]
pub fn upgrade(w: &WeakDevPts, Tracked(keep): Tracked<&Arc<DevPts>>) -> (r: Option<Arc<DevPts>>)
    requires weak_id(*w) == arc_id(*keep),
    ensures r is Some, arc_id(r->0) == weak_id(*w),
{ w.w.upgrade() }
#[verifier::external_body]
pub fn clone_weak(w: &WeakDevPts) -> (r: WeakDevPts)
    ensures weak_id(r) == weak_id(*w),
{ WeakDevPts { w: w.w.clone() } }

#[derive(Clone, Copy)]
pub struct DeviceId(u32);
#[derive(Clone, Copy)]
pub struct SuperBlock { container_dev_id: DeviceId }
#[verifier::external_body]
pub struct Metadata { x: u8 }
impl Metadata {
    /// vfs/fs_apis/inode.rs:229: reads the clock and fills a struct; Tty::type_ and Tty::id do not panic
    /// (the pty major is a constant, the index is below 4096).
    #[verifier::external_body]
    fn new_device(ino: u64, mode: u16, blk_size: usize, device: &PtySlave, container_dev_id: DeviceId) -> Self { unimplemented!() }
}
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct RwLock<T> { x: T }
impl<T> RwLock<T> {
    #[verifier::external_body]
    fn new(x: T) -> Self { RwLock { x } }
}
#[verifier::external_body]
pub struct Extension { x: u8 }
impl Extension {
    #[verifier::external_body]
    fn new() -> Self { unimplemented!() }
}
pub struct PtySlave { index: u32 }
impl PtySlave {
    fn index(&self) -> u32 { self.index }
}
#[verifier::external_body]
fn new_pty_pair(index: u32) -> Result<Arc<PtySlave>, Error> { unimplemented!() }
#[verifier::external_body]
fn alloc_index() -> Option<usize> { unimplemented!() }

pub struct DevPts { sb: SuperBlock, this: WeakDevPts }

// ===== the function =====
pub struct PtySlaveInode {
    device: Arc<PtySlave>,
    metadata: RwLock<Metadata>,
    extension: Extension,
    fs: WeakDevPts,
}

impl PtySlaveInode {
    // `keep` is ghost: the strong reference held by the caller
    fn new(device: Arc<PtySlave>, fs: WeakDevPts, Tracked(keep): Tracked<&Arc<DevPts>>) -> Arc<Self>
        requires weak_id(fs) == arc_id(*keep),
    {
        let devpts = upgrade(&fs, Tracked(keep)).unwrap(); // was fs.upgrade()
        let metadata = Metadata::new_device(
            device.index() as u64 + FIRST_SLAVE_INO,
            mkmod!(u+rw, g+w),
            BLOCK_SIZE,
            &device, // was device.as_ref()
            devpts.sb.container_dev_id, // was sb(), a clone of the field
        );
        Arc::new(Self {
            device,
            metadata: RwLock::new(metadata),
            extension: Extension::new(),
            fs,
        })
    }
}

impl DevPts {
    /// DevPts::new (mod.rs:60) is Arc::new_cyclic with `this: weak_self.clone()`, the only constructor; `this` is
    /// never written. A DevPts therefore only lives in an Arc whose Weak is `this`.
    #[verifier::external_body]
    fn new(sb: SuperBlock) -> (r: Arc<Self>)
        ensures weak_id(r.this) == arc_id(r),
    { Arc::new_cyclic(|w| DevPts { sb, this: WeakDevPts { w: w.clone() } }) }

    // was `&self`: the receiver is borrowed from the Arc `devpts` in ptmx.rs:191, returned by Weak::upgrade
    fn create_master_slave_pair(this: &Arc<Self>) -> Result<Arc<PtySlaveInode>, Error>
        requires weak_id(this.this) == arc_id(*this),
    {
        let index = match alloc_index() { Some(i) => i, None => return Err(Error::EIO) };
        let slave = new_pty_pair(#[verifier::truncate] (index as u32))?; // the master is left out
        let slave_inode = PtySlaveInode::new(slave, clone_weak(&this.this), Tracked(this));
        Ok(slave_inode)
    }
}

} // verus!
