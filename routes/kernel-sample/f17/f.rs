// SPDX-License-Identifier: MPL-2.0
// <BlockMapping>::new_extent, core/src/fs/fs_impls/ext4/inode/block_mapping/mod.rs:228
#![feature(allocator_api)]
#![allow(unused_imports, dead_code, unused_variables)]
use std::sync::{Arc, Weak};
use vstd::prelude::*;
verus! {
pub struct Error;
type Result<T> = std::result::Result<T, Error>;
pub const RAW_BLOCK_PTRS_LEN: usize = 15;
#[derive(Clone, Copy)]
pub struct RawBlockPtrs { pub sector_count: u32, pub block_ptrs: [u32; RAW_BLOCK_PTRS_LEN] }

// ===== trusted environment =====
#[verifier::external_body] pub struct ErrorRecord { x: u8 }
impl ErrorRecord { #[verifier::external_body] pub fn default() -> Self { unimplemented!() } }
#[verifier::external_body] pub struct ExtentTree { x: u8 }
impl ExtentTree {
    /// Err on an invalid root (node.rs `parse` reports every malformed root as Err).
    #[verifier::external_body] pub fn new(raw: RawBlockPtrs) -> Result<Self> { unimplemented!() }
}
#[verifier::external_body] pub struct BlockPtrTree { x: u8 }
#[verifier::external_body] #[verifier::reject_recursive_types(T)] pub struct RwMutex<T> { x: T }
impl<T> RwMutex<T> { #[verifier::external_body] pub fn new(x: T) -> Self { unimplemented!() } }
#[verifier::external_body] pub struct AtomicUsize { x: usize }
impl AtomicUsize { #[verifier::external_body] pub fn new(x: usize) -> Self { unimplemented!() } }

pub struct Ext4 { fs_error_record: Arc<ErrorRecord> } // the other fields are not used here
impl Ext4 {
    pub fn fs_error_record(&self) -> &Arc<ErrorRecord> { &self.fs_error_record }
}

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(A)]
pub struct ExWeak<T: ?Sized, A: std::alloc::Allocator>(Weak<T, A>);

/// The object a Weak was made from.
pub uninterp spec fn target(w: Weak<Ext4>) -> Ext4;

/// `Weak::upgrade` while the filesystem is borrowed. `Ext4` is only built inside `Arc::new_cyclic`
/// (fs.rs:213) and has no Drop impl, so `&Ext4` implies that a strong reference exists.
#[verifier::external_body]
pub fn upgrade(w: &Weak<Ext4>, Tracked(keep): Tracked<&Ext4>) -> (r: Option<Arc<Ext4>>)
    requires target(*w) == *keep,
    ensures r is Some, *r->0 == target(*w),
{ w.upgrade() }

// ===== code =====
pub enum MappingTreeType { ExtentTree(ExtentTree), BlockPtrTree(BlockPtrTree) }
pub struct BlockMapping {
    manager: RwMutex<MappingTreeType>,
    npages: AtomicUsize,
    fs_error_record: Arc<ErrorRecord>,
    local_error_record: Arc<ErrorRecord>,
    fs: Weak<Ext4>,
}
impl BlockMapping {
    // Precondition from the callers. All of them end in Ext4::read_inode (fs.rs:312, via
    // block_group.rs:196) or Ext4::create_inode (fs.rs:508), which hold `&self` and pass
    // `self.self_ref.clone()`; self_ref is set only by new_cyclic (fs.rs:224). The path is
    // Inode::new (inode/mod.rs:107) -> InodeInner::new -> InodePayload::new -> new_data_backed
    // (:644). The other caller of new_data_backed, symlink.rs:111, passes extent_based = false.
    pub fn new_extent(
        raw_block_ptrs: RawBlockPtrs,
        fs: Weak<Ext4>,
        npages: usize,
        Tracked(keep): Tracked<&Ext4>, // CHANGED: ghost evidence that the filesystem is alive
    ) -> Result<Self>
        requires target(fs) == *keep,
    {
        Ok(Self {
            manager: RwMutex::new(MappingTreeType::ExtentTree(ExtentTree::new(
                raw_block_ptrs,
            )?)),
            npages: AtomicUsize::new(npages),
            fs_error_record: upgrade(&fs, Tracked(keep)) // CHANGED: was fs.upgrade()
                .expect("the filesystem must be alive while creating an inode")
                .fs_error_record()
                .clone(),
            local_error_record: Arc::new(ErrorRecord::default()),
            fs,
        })
    }
}
}
