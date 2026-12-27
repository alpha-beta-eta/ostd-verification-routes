// SPDX-License-Identifier: MPL-2.0
// Stage C+D: functional correctness of the exFAT FAT walk, allocation and truncation (asterinas 2912c5390)
// with fixes F1..F14. The cache and bitmap locks carry invariants tied to ghost tokens in `FatOwn`.
// Disk contents are still arbitrary: `FatOwn` says who may touch the FAT, not what is in it.
#![feature(allocator_api)]
#![allow(unused_imports, dead_code, unused_variables)]
use std::sync::{Arc, Weak};
use vstd::prelude::*;
use vstd::rwlock::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::*;
use vstd::std_specs::convert::FromSpecImpl;

macro_rules! errno { ($e:ident $(, $m:expr)?) => { Error::$e } }

verus! {

global size_of usize == 8;

broadcast use vstd::layout::group_layout_axioms;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Error { EIO, EINVAL, ENOSPC, EISDIR, EFAULT }
type Result<T> = std::result::Result<T, Error>;

pub type ClusterID = u32;
pub const FAT_ENTRY_SIZE: usize = 4;
pub const EXFAT_RESERVED_CLUSTERS: u32 = 2;
pub const EXFAT_FIRST_CLUSTER: u32 = 2;
pub const EXFAT_MIN_SECT_SIZE_BITS: u8 = 9;
pub const EXFAT_MAX_SECT_SIZE_BITS: u8 = 12;

// ===== trusted environment =====
/// Page cache behind read_meta_at / write_meta_at (trait-object block device below it).
#[verifier::external_body]
pub struct PageCache { p: std::sync::Mutex<Vec<u8>> }

/// Permission for the contents of one page cache; `&` allows reads, `&mut` allows writes.
#[verifier::external_body]
pub tracked struct MetaOwn { no_copy: NoCopy }
impl MetaOwn {
    pub uninterp spec fn id(self) -> int;
    pub uninterp spec fn bytes(self) -> Map<int, u8>;
}

impl PageCache {
    pub uninterp spec fn id(self) -> int;
    /// No operation reports an I/O error.
    pub uninterp spec fn healthy(self) -> bool;
    /// Capacity, a multiple of the page size, so an aligned entry is never cut in two.
    pub uninterp spec fn size(self) -> int;
    /// Any bytes. A read beyond the capacity succeeds and leaves the buffer alone (Vmo::read).
    #[verifier::external_body]
    pub fn read_bytes(&self, offset: usize, buf: &mut [u8; FAT_ENTRY_SIZE], Tracked(m): Tracked<&MetaOwn>) -> (r: Result<()>)
        requires m.id() == self.id(),
        ensures
            r is Ok ==> forall|i: int| 0 <= i < 4 ==> #[trigger] final(buf)@[i]
                == (if offset + i < self.size() { m.bytes()[offset + i] } else { old(buf)@[i] }),
            r is Err ==> r->Err_0 == Error::EIO && !self.healthy(),
    { unimplemented!() }
    /// A write beyond the capacity succeeds and does nothing (Vmo::write). The range is inside one page,
    /// so an error comes from loading the page and nothing was written.
    #[verifier::external_body]
    pub fn write_bytes(&self, offset: usize, buf: &[u8; FAT_ENTRY_SIZE], Tracked(m): Tracked<&mut MetaOwn>) -> (r: Result<()>)
        requires old(m).id() == self.id(), offset % 4 == 0,
        ensures
            final(m).id() == old(m).id(),
            r is Ok ==> forall|p: int| #[trigger] final(m).bytes()[p]
                == (if offset <= p < offset + 4 && p < self.size() { buf@[p - offset] } else { old(m).bytes()[p] }),
            r is Err ==> final(m).bytes() == old(m).bytes() && r->Err_0 == Error::EIO && !self.healthy(),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn flush_range(&self, range: std::ops::Range<usize>) -> (r: Result<()>)
        ensures r is Err ==> r->Err_0 == Error::EIO && !self.healthy(),
    { unimplemented!() }
}

#[verifier::external_body]
pub struct LruCache { m: std::collections::HashMap<u32, u32> }

impl LruCache {
    pub uninterp spec fn view(self) -> Map<u32, u32>;
    #[verifier::external_body]
    pub fn get(&mut self, k: &u32) -> (r: Option<&u32>)
        ensures
            final(self)@ == old(self)@,
            r is Some ==> old(self)@.dom().contains(*k) && *r->0 == old(self)@[*k],
    { unimplemented!() }
    /// May evict other entries.
    #[verifier::external_body]
    pub fn put(&mut self, k: u32, v: u32)
        ensures forall|c: u32| #[trigger] final(self)@.dom().contains(c) ==>
            (if c == k { final(self)@[c] == v } else { old(self)@.dom().contains(c) && final(self)@[c] == old(self)@[c] }),
    { unimplemented!() }
}

pub assume_specification[ u32::to_le_bytes ](x: u32) -> (r: [u8; 4])
    ensures r@ == vstd::bytes::spec_u32_to_le_bytes(x);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(A)]
pub struct ExWeak<T: ?Sized, A: std::alloc::Allocator>(Weak<T, A>);

/// The object a Weak was made from.
pub uninterp spec fn target(w: Weak<ExfatFs>) -> ExfatFs;

/// `Weak::upgrade` while the caller keeps a strong reference to the same object.
#[verifier::external_body]
pub fn upgrade(w: &Weak<ExfatFs>, Tracked(keep): Tracked<&Arc<ExfatFs>>) -> (r: Option<Arc<ExfatFs>>)
    requires target(*w) == **keep,
    ensures r is Some, *r->0 == target(*w),
{ w.upgrade() }

#[verifier::external_body]
pub fn clone_weak(w: &Weak<ExfatFs>) -> (r: Weak<ExfatFs>)
    ensures r == *w,
{ w.clone() }

// ===== locks and tokens =====
pub type FatMap = Map<u32, u32>;
pub type CacheCell = (LruCache, Tracked<GhostVarAuth<FatMap>>);

/// Lock invariant of fat_cache: every cached entry agrees with the ghost FAT.
pub struct CachePred { pub id: Loc }
impl RwLockPredicate<CacheCell> for CachePred {
    open spec fn inv(self, v: CacheCell) -> bool {
        &&& v.1@.id() == self.id
        &&& forall|c: u32| #[trigger] v.0@.dom().contains(c) ==> v.1@@.dom().contains(c) && v.0@[c] == v.1@@[c]
    }
}

pub type BitmapCell = (ExfatBitmap, Tracked<GhostVarAuth<Seq<bool>>>);

/// Lock invariant of the bitmap: well-formed, and its bits agree with the ghost bits.
pub struct BitmapPred { pub id: Loc, pub num: u32 }
impl RwLockPredicate<BitmapCell> for BitmapPred {
    open spec fn inv(self, v: BitmapCell) -> bool {
        &&& v.0.wf() && v.0.num_clusters == self.num
        &&& v.1@.id() == self.id && v.1@@ == v.0.bits@
    }
}

/// Exclusive right to change the FAT and the bitmap; `&FatOwn` suffices for reading.
pub tracked struct FatOwn {
    pub meta: MetaOwn,
    pub cached: GhostVar<FatMap>,
    pub bits: GhostVar<Seq<bool>>,
}

impl FatOwn {
    /// The FAT: raw entry of every valid cluster.
    pub open spec fn fat(self) -> FatMap { self.cached@ }
    pub open spec fn wf(self, fs: ExfatFs) -> bool {
        &&& self.meta.id() == fs.meta_cache.id()
        &&& self.cached.id() == fs.fat_cache.pred().id
        &&& self.bits.id() == fs.bitmap.pred().id && self.bits@.len() + 2 == fs.super_block.num_clusters
        &&& forall|c: u32| #[trigger] self.fat().dom().contains(c) <==> fs.valid(c as int)
        &&& forall|c: u32| fs.valid(c as int) ==> #[trigger] self.fat()[c] == fs.raw(self.meta.bytes(), c as int)
    }
}

// ===== superblock and mount =====
#[derive(Clone, Copy)]
pub struct ExfatSuperBlock {
    pub num_clusters: u32,
    pub sector_size: u32,
    pub cluster_size: u32,
    pub sect_per_cluster_bits: u32,
    pub fat1_start_sector: u64,
    pub fat2_start_sector: u64,
    pub data_start_sector: u64,
    pub num_fat_sectors: u32,
    pub root_dir: u32,
}

pub struct ExfatBootSector {
    pub fat_offset: u32,
    pub fat_length: u32,
    pub cluster_offset: u32,
    pub cluster_count: u32,
    pub root_cluster: u32,
    pub sector_size_bits: u8,
    pub sector_per_cluster_bits: u8,
    pub num_fats: u8,
}

impl ExfatSuperBlock {
    /// What mount guarantees; proved for `read_super_block` below.
    pub open spec fn mount_ok(self) -> bool {
        &&& 512 <= self.sector_size <= 4096 && self.sector_size % 4 == 0
        &&& 1 <= self.cluster_size <= 0x200_0000
        &&& self.sect_per_cluster_bits <= 16
        &&& 2 <= self.num_clusters <= 0xFFFF_FFF7
        &&& self.fat1_start_sector <= u32::MAX
        &&& self.data_start_sector <= u32::MAX
        &&& self.num_fat_sectors * self.sector_size >= self.num_clusters * 4
        &&& self.data_start_sector >= self.fat1_start_sector + self.num_fat_sectors
        &&& self.fat2_start_sector == self.fat1_start_sector
            || self.fat2_start_sector == self.fat1_start_sector + self.num_fat_sectors
                && self.data_start_sector >= self.fat2_start_sector + self.num_fat_sectors
    }
}

// Merged from ExfatFs::read_super_block and TryFrom<ExfatBootSector>; checks on other fields dropped.
pub fn read_super_block(boot_sector: ExfatBootSector) -> (r: Result<ExfatSuperBlock>)
    ensures r is Ok ==> r->Ok_0.mount_ok(),
{
    if boot_sector.num_fats != 1 && boot_sector.num_fats != 2 {
        return Err(errno!(EINVAL, "bogus number of FAT structure"));
    }
    if boot_sector.sector_size_bits < EXFAT_MIN_SECT_SIZE_BITS
        || boot_sector.sector_size_bits > EXFAT_MAX_SECT_SIZE_BITS
    {
        return Err(errno!(EINVAL, "bogus sector size bits"));
    }
    if boot_sector.sector_per_cluster_bits as u32 + boot_sector.sector_size_bits as u32 > 25 { // F1 (public #4391)
        return Err(errno!(EINVAL, "bogus sector size bits per cluster"));
    }
    if boot_sector.cluster_count > 0xFFFF_FFF5 { // F2 (public #4071, #4392)
        return Err(errno!(EINVAL, "bogus cluster count"));
    }
    let ghost b = boot_sector.sector_size_bits as u32;
    let ghost c = (boot_sector.sector_per_cluster_bits + boot_sector.sector_size_bits) as u32;
    proof {
        assert(9 <= b <= 12 ==> 512 <= 1u32 << b <= 4096 && (1u32 << b) % 4 == 0) by (bit_vector);
        assert(c <= 25 ==> 1 <= 1u32 << c <= 0x200_0000) by (bit_vector);
    }
    let mut block = ExfatSuperBlock {
        num_clusters: boot_sector.cluster_count + EXFAT_RESERVED_CLUSTERS,
        sector_size: 1u32 << boot_sector.sector_size_bits as u32,
        cluster_size: 1u32 << (boot_sector.sector_per_cluster_bits + boot_sector.sector_size_bits) as u32,
        sect_per_cluster_bits: boot_sector.sector_per_cluster_bits as u32,
        fat1_start_sector: boot_sector.fat_offset as u64,
        fat2_start_sector: boot_sector.fat_offset as u64,
        data_start_sector: boot_sector.cluster_offset as u64,
        num_fat_sectors: boot_sector.fat_length,
        root_dir: boot_sector.root_cluster,
    };
    if boot_sector.num_fats == 2 { // F10: was `block.num_fat_sectors == 2`
        block.fat2_start_sector = block.fat2_start_sector + block.num_fat_sectors as u64;
    }
    let super_block = block;
    proof {
        let n = super_block.num_fat_sectors as u64;
        assert(9 <= b <= 12 && n <= 0xffff_ffff ==> n << (b as u64) == n * ((1u32 << b) as u64)) by (bit_vector);
        assert(n * super_block.sector_size <= 0xffff_ffff * 4096) by (nonlinear_arith)
            requires n <= 0xffff_ffff, super_block.sector_size <= 4096;
    }
    if ((super_block.num_fat_sectors as u64) << boot_sector.sector_size_bits as u64)
        < (super_block.num_clusters as u64) * 4
    {
        return Err(errno!(EINVAL, "bogus fat length"));
    }
    proof {
        assert(super_block.num_fat_sectors * boot_sector.num_fats <= 0xffff_ffff * 2
            && super_block.num_fat_sectors * boot_sector.num_fats >= super_block.num_fat_sectors) by (nonlinear_arith)
            requires super_block.num_fat_sectors <= 0xffff_ffff, 1 <= boot_sector.num_fats <= 2;
    }
    if super_block.data_start_sector
        < super_block.fat1_start_sector
            + (super_block.num_fat_sectors as u64 * boot_sector.num_fats as u64)
    {
        return Err(errno!(EINVAL, "bogus data start vector"));
    }
    Ok(super_block)
}

// ===== fat.rs =====
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FatValue { Free, Next(ClusterID), Bad, EndOfChain }

pub const EXFAT_EOF_CLUSTER: ClusterID = 0xFFFFFFFF;
pub const EXFAT_BAD_CLUSTER: ClusterID = 0xFFFFFFF7;
pub const EXFAT_FREE_CLUSTER: ClusterID = 0;

pub open spec fn decode(value: u32) -> FatValue {
    if value == EXFAT_BAD_CLUSTER { FatValue::Bad }
    else if value == EXFAT_FREE_CLUSTER { FatValue::Free }
    else if value == EXFAT_EOF_CLUSTER { FatValue::EndOfChain }
    else { FatValue::Next(value) }
}
pub open spec fn encode(val: FatValue) -> u32 {
    match val {
        FatValue::Free => EXFAT_FREE_CLUSTER,
        FatValue::EndOfChain => EXFAT_EOF_CLUSTER,
        FatValue::Bad => EXFAT_BAD_CLUSTER,
        FatValue::Next(x) => x,
    }
}

impl FromSpecImpl<ClusterID> for FatValue {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(value: ClusterID) -> Self { decode(value) }
}
impl From<ClusterID> for FatValue {
    fn from(value: ClusterID) -> Self {
        match value {
            EXFAT_BAD_CLUSTER => FatValue::Bad,
            EXFAT_FREE_CLUSTER => FatValue::Free,
            EXFAT_EOF_CLUSTER => FatValue::EndOfChain,
            _ => FatValue::Next(value),
        }
    }
}
impl FromSpecImpl<FatValue> for ClusterID {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(val: FatValue) -> Self { encode(val) }
}
impl From<FatValue> for ClusterID {
    fn from(val: FatValue) -> Self {
        match val {
            FatValue::Free => EXFAT_FREE_CLUSTER,
            FatValue::EndOfChain => EXFAT_EOF_CLUSTER,
            FatValue::Bad => EXFAT_BAD_CLUSTER,
            FatValue::Next(x) => x,
        }
    }
}

// Replaces the bitflags! type.
#[derive(Clone, Copy)]
pub struct FatChainFlags { pub bits: u8 }
impl FatChainFlags {
    pub const ALLOC_POSSIBLE: FatChainFlags = FatChainFlags { bits: 0x01 };
    pub const FAT_CHAIN_NOT_IN_USE: FatChainFlags = FatChainFlags { bits: 0x03 };
    pub open spec fn has(self, o: FatChainFlags) -> bool { self.bits & o.bits == o.bits }
    pub fn contains(&self, o: FatChainFlags) -> (r: bool)
        ensures r == self.has(o),
    { self.bits & o.bits == o.bits }
}

pub struct ExfatFs {
    pub super_block: ExfatSuperBlock,
    pub fat_cache: RwLock<CacheCell, CachePred>,
    pub bitmap: RwLock<BitmapCell, BitmapPred>,
    pub meta_cache: PageCache,
}

impl ExfatFs {
    pub open spec fn wf(self) -> bool {
        self.super_block.mount_ok() && self.bitmap.pred().num == self.super_block.num_clusters
    }
    /// The first FAT lies inside the page cache, whose size is num_clusters * cluster_size.
    /// Mount does not check this.
    pub open spec fn fat_cached(self) -> bool {
        self.super_block.fat1_start_sector * self.super_block.sector_size + 4 * self.super_block.num_clusters
            <= self.meta_cache.size()
    }
    pub open spec fn byte(self, m: Map<int, u8>, p: int) -> u8 { if p < self.meta_cache.size() { m[p] } else { 0u8 } }
    /// Raw entry of cluster `c` in the first FAT.
    pub open spec fn raw(self, m: Map<int, u8>, c: int) -> u32 {
        let p = self.super_block.fat1_start_sector * self.super_block.sector_size + 4 * c;
        vstd::bytes::spec_u32_from_le_bytes(seq![self.byte(m, p), self.byte(m, p + 1), self.byte(m, p + 2), self.byte(m, p + 3)])
    }
    pub open spec fn valid(self, c: int) -> bool { 2 <= c < self.super_block.num_clusters }
    /// The 4 bytes at `pos` lie below the data area, after the first FAT.
    pub open spec fn in_mirror(self, pos: int) -> bool {
        let sb = self.super_block;
        (sb.fat1_start_sector + sb.num_fat_sectors) * sb.sector_size <= pos && pos + 4 <= sb.data_start_sector * sb.sector_size
    }
    /// The 4 bytes at `pos` are the entry of `c` and lie inside the first FAT.
    pub open spec fn in_fat(self, c: int, pos: int) -> bool {
        let start = self.super_block.fat1_start_sector * self.super_block.sector_size;
        pos == start + 4 * c && pos + 4 <= start + self.super_block.num_fat_sectors * self.super_block.sector_size
    }

    fn super_block(&self) -> (r: ExfatSuperBlock)
        ensures r == self.super_block,
    { self.super_block }

    fn cluster_size(&self) -> (r: usize)
        ensures r == self.super_block.cluster_size,
    { self.super_block.cluster_size as usize }

    fn sync_meta_at(&self, range: std::ops::Range<usize>) -> (r: Result<()>)
        ensures r is Err ==> r->Err_0 == Error::EIO,
    {
        self.meta_cache.flush_range(range)?;
        Ok(())
    }
    fn write_meta_at(&self, offset: usize, buf: &[u8; FAT_ENTRY_SIZE], Tracked(m): Tracked<&mut MetaOwn>) -> (r: Result<()>)
        requires old(m).id() == self.meta_cache.id(), offset % 4 == 0,
        ensures
            final(m).id() == old(m).id(),
            r is Ok ==> forall|p: int| #[trigger] final(m).bytes()[p]
                == (if offset <= p < offset + 4 && p < self.meta_cache.size() { buf@[p - offset] } else { old(m).bytes()[p] }),
            r is Err ==> final(m).bytes() == old(m).bytes() && r->Err_0 == Error::EIO,
    {
        self.meta_cache.write_bytes(offset, buf, Tracked(m))?;
        Ok(())
    }
    fn read_meta_at(&self, offset: usize, buf: &mut [u8; FAT_ENTRY_SIZE], Tracked(m): Tracked<&MetaOwn>) -> (r: Result<()>)
        requires m.id() == self.meta_cache.id(),
        ensures
            r is Ok ==> forall|i: int| 0 <= i < 4 ==> #[trigger] final(buf)@[i]
                == (if offset + i < self.meta_cache.size() { m.bytes()[offset + i] } else { old(buf)@[i] }),
            r is Err ==> r->Err_0 == Error::EIO && !self.meta_cache.healthy(),
    {
        self.meta_cache.read_bytes(offset, buf, Tracked(m))?;
        Ok(())
    }

    proof fn lemma_position(self, c: int)
        requires self.wf(), 0 <= c <= u32::MAX,
        ensures
            c * FAT_ENTRY_SIZE == 4 * c,
            0 <= self.super_block.fat1_start_sector * self.super_block.sector_size <= 0x1000_0000_0000,
            0 <= self.super_block.fat2_start_sector * self.super_block.sector_size <= 0x1000_0000_0000,
            self.valid(c) && self.super_block.fat1_start_sector != self.super_block.fat2_start_sector ==>
                self.in_mirror(self.super_block.fat2_start_sector * self.super_block.sector_size + 4 * c),
            self.valid(c) ==> self.in_fat(c, self.super_block.fat1_start_sector * self.super_block.sector_size + 4 * c),
    {
        let sb = self.super_block;
        assert(c * FAT_ENTRY_SIZE == 4 * c) by (nonlinear_arith) requires FAT_ENTRY_SIZE == 4;
        assert(0 <= sb.fat1_start_sector * sb.sector_size <= 0x1_0000_0000 * 4096) by (nonlinear_arith)
            requires 0 <= sb.fat1_start_sector <= 0x1_0000_0000, 0 <= sb.sector_size <= 4096;
        assert(0 <= sb.fat2_start_sector * sb.sector_size <= 0x1_0000_0000 * 4096) by (nonlinear_arith)
            requires 0 <= sb.fat2_start_sector <= 0x1_0000_0000, 0 <= sb.sector_size <= 4096;
        if sb.fat1_start_sector != sb.fat2_start_sector {
            assert((sb.fat2_start_sector + sb.num_fat_sectors) * sb.sector_size
                == sb.fat2_start_sector * sb.sector_size + sb.num_fat_sectors * sb.sector_size) by (nonlinear_arith);
            assert((sb.fat2_start_sector + sb.num_fat_sectors) * sb.sector_size <= sb.data_start_sector * sb.sector_size) by (nonlinear_arith)
                requires sb.fat2_start_sector + sb.num_fat_sectors <= sb.data_start_sector, 0 <= sb.sector_size;
        }
    }

    pub fn read_next_fat(&self, cluster: ClusterID, Tracked(own): Tracked<&FatOwn>) -> (r: Result<FatValue>)
        requires self.wf(), own.wf(*self),
        ensures
            r is Ok ==> self.valid(cluster as int) && r->Ok_0 == decode(own.fat()[cluster]),
            r is Err ==> r->Err_0 == Error::EIO,
            self.valid(cluster as int) && self.meta_cache.healthy() ==> r is Ok,
    {
        {
            let (mut cell, guard) = self.fat_cache.acquire_write();
            proof { cell.1.borrow().agree(&own.cached); }

            let cache = cell.0.get(&cluster);
            if let Some(value) = cache {
                let value = *value;
                guard.release_write(cell);
                return Ok(FatValue::from(value));
            }
            guard.release_write(cell);
        }

        let sb: ExfatSuperBlock = self.super_block();
        let sector_size = sb.sector_size;

        if !self.is_valid_cluster(cluster) {
            return Err(errno!(EIO, "invalid access to FAT"));
        }

        proof { self.lemma_position(cluster as int); }
        let position =
            sb.fat1_start_sector * sector_size as u64 + (cluster as u64) * FAT_ENTRY_SIZE as u64;
        assert(self.in_fat(cluster as int, position as int)); // P1: the read stays inside the FAT
        let mut buf: [u8; FAT_ENTRY_SIZE] = [0; FAT_ENTRY_SIZE];
        self.read_meta_at(position as usize, &mut buf, Tracked(&own.meta))?;

        let value = u32::from_le_bytes(buf);
        proof {
            let p = position as int;
            assert(buf@ =~= seq![self.byte(own.meta.bytes(), p), self.byte(own.meta.bytes(), p + 1), self.byte(own.meta.bytes(), p + 2), self.byte(own.meta.bytes(), p + 3)]);
            assert(value == self.raw(own.meta.bytes(), cluster as int));
            assert(own.fat()[cluster] == value);
        }
        let (mut cell, guard) = self.fat_cache.acquire_write();
        proof { cell.1.borrow().agree(&own.cached); }
        cell.0.put(cluster, value);
        guard.release_write(cell);

        Ok(FatValue::from(value))
    }

    pub fn write_next_fat(&self, cluster: ClusterID, value: FatValue, sync: bool, Tracked(own): Tracked<&mut FatOwn>) -> (r: Result<()>)
        requires self.wf(), self.fat_cached(), old(own).wf(*self),
        ensures
            final(own).wf(*self),
            final(own).bits@ == old(own).bits@,
            r is Ok ==> self.valid(cluster as int) && final(own).fat() == old(own).fat().insert(cluster, encode(value)),
            r is Err ==> r->Err_0 == Error::EIO && (final(own).fat() == old(own).fat()
                || self.valid(cluster as int) && final(own).fat() == old(own).fat().insert(cluster, encode(value))),
    {
        let sb: ExfatSuperBlock = self.super_block();
        let sector_size = sb.sector_size;
        if !self.is_valid_cluster(cluster) { // F3
            return Err(errno!(EIO, "invalid access to FAT"));
        }
        let raw_value: u32 = value.into();
        let ghost f0 = own.fat();

        proof { self.lemma_position(cluster as int); }
        let position =
            sb.fat1_start_sector * sector_size as u64 + (cluster as u64) * FAT_ENTRY_SIZE as u64;
        assert(self.in_fat(cluster as int, position as int)); // P2: the write stays inside the FAT
        proof { self.lemma_aligned(cluster as int); }

        self.write_meta_at(position as usize, &raw_value.to_le_bytes(), Tracked(&mut own.meta))?;
        let ghost m1 = own.meta.bytes();
        proof { self.lemma_write(old(own).meta.bytes(), m1, cluster, raw_value); }

        // F11: moved up from the end of the function, so an error below cannot leave a stale entry.
        let (mut cell, guard) = self.fat_cache.acquire_write();
        proof {
            cell.1.borrow().agree(&own.cached);
            cell.1.borrow_mut().update(&mut own.cached, old(own).fat().insert(cluster, raw_value));
        }
        cell.0.put(cluster, raw_value);
        guard.release_write(cell);
        assert(own.wf(*self));

        if sync {
            self.sync_meta_at(position as usize..position as usize + FAT_ENTRY_SIZE)?;
        }

        if sb.fat1_start_sector != sb.fat2_start_sector {
            let mirror_position = sb.fat2_start_sector * sector_size as u64
                + (cluster as u64) * FAT_ENTRY_SIZE as u64;
            assert(self.in_mirror(mirror_position as int)); // P3: the mirror write stays out of the data area
            self.write_meta_at(mirror_position as usize, &raw_value.to_le_bytes(), Tracked(&mut own.meta))?;
            proof { self.lemma_frame(m1, own.meta.bytes(), mirror_position as int); }
            if sync {
                self.sync_meta_at(
                    mirror_position as usize..mirror_position as usize + FAT_ENTRY_SIZE,
                )?;
            }
        }

        Ok(())
    }

    proof fn lemma_aligned(self, c: int)
        requires self.wf(), 0 <= c,
        ensures
            (self.super_block.fat1_start_sector * self.super_block.sector_size + 4 * c) % 4 == 0,
            (self.super_block.fat2_start_sector * self.super_block.sector_size + 4 * c) % 4 == 0,
    {
        let sb = self.super_block;
        assert(sb.sector_size % 4 == 0);
        let q = sb.sector_size as int / 4;
        assert(sb.fat1_start_sector * sb.sector_size == 4 * (sb.fat1_start_sector * q)) by (nonlinear_arith) requires sb.sector_size == 4 * q;
        assert(sb.fat2_start_sector * sb.sector_size == 4 * (sb.fat2_start_sector * q)) by (nonlinear_arith) requires sb.sector_size == 4 * q;
    }

    /// Writing the entry of `c` changes the raw value of `c` only.
    proof fn lemma_write(self, m0: Map<int, u8>, m1: Map<int, u8>, c: u32, v: u32)
        requires
            self.wf(), self.fat_cached(), self.valid(c as int),
            ({
                let p0 = self.super_block.fat1_start_sector * self.super_block.sector_size + 4 * c;
                forall|p: int| #[trigger] m1[p] == (if p0 <= p < p0 + 4 && p < self.meta_cache.size() {
                    vstd::bytes::spec_u32_to_le_bytes(v)[p - p0] } else { m0[p] })
            }),
        ensures
            self.raw(m1, c as int) == v,
            forall|d: u32| d != c ==> #[trigger] self.raw(m1, d as int) == self.raw(m0, d as int),
    {
        vstd::bytes::lemma_auto_spec_u32_to_from_le_bytes();
        let p = self.super_block.fat1_start_sector * self.super_block.sector_size + 4 * c;
        let le = vstd::bytes::spec_u32_to_le_bytes(v);
        assert(seq![self.byte(m1, p), self.byte(m1, p + 1), self.byte(m1, p + 2), self.byte(m1, p + 3)] =~= le);
    }

    /// Writing 4 bytes behind the first FAT changes no entry of a valid cluster.
    proof fn lemma_frame(self, m0: Map<int, u8>, m1: Map<int, u8>, q: int)
        requires
            self.wf(), self.in_mirror(q),
            forall|p: int| p < q ==> #[trigger] m1[p] == m0[p],
        ensures forall|d: u32| self.valid(d as int) ==> #[trigger] self.raw(m1, d as int) == self.raw(m0, d as int),
    {
        let sb = self.super_block;
        assert((sb.fat1_start_sector + sb.num_fat_sectors) * sb.sector_size
            == sb.fat1_start_sector * sb.sector_size + sb.num_fat_sectors * sb.sector_size) by (nonlinear_arith);
    }

    pub fn cluster_to_off(&self, cluster: u32) -> (r: Result<usize>)
        requires self.wf(),
    {
        if !self.is_valid_cluster(cluster) { // F4 (public #3867)
            return Err(errno!(EIO, "invalid cluster number"));
        }
        let ghost c = (cluster - 2) as u64;
        let ghost s = self.super_block.sect_per_cluster_bits as u64;
        proof {
            assert(c <= 0xffff_ffff && s <= 16 ==> c << s <= 0xffff_0000_0000 + 0xffff_ffff) by (bit_vector);
            let t = (c << s) + self.super_block.data_start_sector;
            assert(0 <= t * self.super_block.sector_size <= 0x2_0000_0000_0000 * 4096) by (nonlinear_arith)
                requires 0 <= t <= 0x2_0000_0000_0000, 0 <= self.super_block.sector_size <= 4096;
        }
        Ok((((((cluster - EXFAT_RESERVED_CLUSTERS) as u64) << self.super_block.sect_per_cluster_bits as u64)
            + self.super_block.data_start_sector)
            * self.super_block.sector_size as u64) as usize)
    }

    pub fn is_valid_cluster(&self, cluster: u32) -> (r: bool)
        ensures r == self.valid(cluster as int),
    {
        cluster >= EXFAT_RESERVED_CLUSTERS && cluster < self.super_block.num_clusters // F5 (public #3867)
    }
}

/// The cluster reached from `c` after `n` steps through the FAT; None if the chain ends or leaves the heap first.
pub open spec fn nth(fs: ExfatFs, fat: FatMap, c: u32, n: nat) -> Option<u32>
    decreases n,
{
    if n == 0 { Some(c) } else {
        match nth(fs, fat, c, (n - 1) as nat) {
            Some(d) => if fs.valid(d as int) && decode(fat[d]) is Next { Some(decode(fat[d])->Next_0) } else { None },
            None => None,
        }
    }
}

proof fn lemma_nth_prefix(fs: &ExfatFs, fat: FatMap, c: u32, m: nat, n: nat)
    requires m <= n,
    ensures nth(*fs, fat, c, n) is Some ==> nth(*fs, fat, c, m) is Some,
    decreases n,
{
    if m < n { lemma_nth_prefix(fs, fat, c, m, (n - 1) as nat); }
}

pub struct ExfatChain {
    pub current: ClusterID,
    pub num_clusters: u32,
    pub flags: FatChainFlags,
    pub fs: Weak<ExfatFs>,
}

pub type ExfatChainPosition = (ExfatChain, usize);

impl ExfatChain {
    pub open spec fn contiguous(self) -> bool { self.flags.has(FatChainFlags { bits: 3 }) }
    /// `c` is the cluster number `n` of the chain.
    pub open spec fn at(self, fs: ExfatFs, fat: FatMap, n: int, c: u32) -> bool {
        if self.contiguous() { c == self.current + n } else { nth(fs, fat, self.current, n as nat) == Some(c) }
    }
    /// A contiguous chain lies inside the cluster heap. FAT chains are not constrained.
    pub open spec fn wf(self, fs: ExfatFs) -> bool {
        &&& target(self.fs) == fs
        &&& fs.wf()
        &&& self.contiguous() && self.num_clusters > 0 ==>
            2 <= self.current && self.current + self.num_clusters <= fs.super_block.num_clusters
    }

    pub fn new(
        fs: Weak<ExfatFs>,
        current: ClusterID,
        num_clusters: Option<u32>,
        flags: FatChainFlags,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
        Tracked(own): Tracked<&FatOwn>,
    ) -> (r: Result<Self>)
        requires target(fs) == **k, k.wf(), own.wf(**k),
        ensures r is Ok ==> r->Ok_0.wf(**k) && r->Ok_0.current == current && r->Ok_0.flags == flags,
            r is Err ==> r->Err_0 == Error::EIO,
            // The counted chain ends exactly at the end-of-chain marker (or a free or bad entry).
            r is Ok && num_clusters is None ==> ({
                let n = r->Ok_0.num_clusters;
                &&& n >= 1
                &&& nth(**k, own.fat(), current, (n - 1) as nat) is Some
                &&& nth(**k, own.fat(), current, n as nat) is None
            }),
            r is Ok && num_clusters is Some ==> r->Ok_0.num_clusters == num_clusters->0,
            num_clusters is Some && (flags.has(FatChainFlags { bits: 3 }) && num_clusters->0 > 0 ==>
                2 <= current && current + num_clusters->0 <= k.super_block.num_clusters) ==> r is Ok,
    {
        let mut chain = Self { current, num_clusters: 0, flags, fs };

        let clusters = {
            if let Some(clu) = num_clusters {
                clu
            } else {
                chain.count_clusters(Tracked(k), Tracked(own))?
            }
        };

        if clusters > 0 && !chain.fat_in_use() { // F6 (public #3867)
            let num = chain.fs(Tracked(k)).super_block().num_clusters;
            if current < EXFAT_FIRST_CLUSTER || current > num || clusters > num - current {
                return Err(errno!(EIO, "contiguous cluster chain exceeds cluster heap"));
            }
        }
        chain.num_clusters = clusters;

        Ok(chain)
    }

    pub fn cluster_size(&self, Tracked(k): Tracked<&Arc<ExfatFs>>) -> (r: usize)
        requires target(self.fs) == **k,
        ensures r == k.super_block.cluster_size,
    { self.fs(Tracked(k)).cluster_size() }

    fn flags(&self) -> (r: FatChainFlags)
        ensures r == self.flags,
    { self.flags }

    fn fat_in_use(&self) -> (r: bool)
        ensures r == !self.contiguous(),
    { !self.flags().contains(FatChainFlags::FAT_CHAIN_NOT_IN_USE) }

    fn fs(&self, Tracked(k): Tracked<&Arc<ExfatFs>>) -> (r: Arc<ExfatFs>)
        requires target(self.fs) == **k,
        ensures *r == **k,
    { upgrade(&self.fs, Tracked(k)).unwrap() }

    pub fn physical_cluster_start_offset(&self, Tracked(k): Tracked<&Arc<ExfatFs>>) -> (r: Result<usize>)
        requires target(self.fs) == **k, k.wf(),
        ensures
            r is Ok <==> self.current >= 2,
            r is Ok ==> r->Ok_0 == (self.current - 2) * k.super_block.cluster_size
                + k.super_block.data_start_sector * k.super_block.sector_size,
    {
        if self.current < EXFAT_RESERVED_CLUSTERS { // F7 (public #4395)
            return Err(errno!(EINVAL, "invalid cluster ID"));
        }
        let cluster_num = (self.current - EXFAT_RESERVED_CLUSTERS) as usize;
        proof {
            let sb = k.super_block;
            assert(0 <= cluster_num * sb.cluster_size <= 0x1_0000_0000 * 0x200_0000) by (nonlinear_arith)
                requires 0 <= cluster_num <= 0x1_0000_0000, 0 <= sb.cluster_size <= 0x200_0000;
            assert(0 <= sb.data_start_sector * sb.sector_size <= 0x1_0000_0000 * 4096) by (nonlinear_arith)
                requires 0 <= sb.data_start_sector <= 0x1_0000_0000, 0 <= sb.sector_size <= 4096;
        }
        Ok((cluster_num * self.cluster_size(Tracked(k)))
            + self.fs(Tracked(k)).super_block().data_start_sector as usize
                * self.fs(Tracked(k)).super_block().sector_size as usize)
    }

    pub fn walk_to_cluster_at_offset(&self, offset: usize, Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&FatOwn>) -> (r: Result<ExfatChainPosition>)
        requires self.wf(**k), own.wf(**k),
        ensures
            r is Ok ==> r->Ok_0.1 == offset % k.super_block.cluster_size as usize
                && self.at(**k, own.fat(), offset as int / k.super_block.cluster_size as int, r->Ok_0.0.current),
            r is Ok ==> r->Ok_0.0.wf(**k) && offset / k.super_block.cluster_size as usize <= self.num_clusters
                && r->Ok_0.0.num_clusters == self.num_clusters - offset / k.super_block.cluster_size as usize,
            r is Ok ==> r->Ok_0.0.flags == self.flags,
            k.meta_cache.healthy() && offset / k.super_block.cluster_size as usize <= self.num_clusters
                && (self.contiguous() || nth(**k, own.fat(), self.current, (offset / k.super_block.cluster_size as usize) as nat) is Some) ==> r is Ok,
    {
        let cluster_size = self.fs(Tracked(k)).cluster_size();
        let steps = offset / cluster_size;
        if steps > self.num_clusters as usize { // F8: `steps as u32` truncated
            return Err(errno!(EINVAL, "invalid walking steps for FAT chain"));
        }
        let result_chain = self.walk(steps as u32, Tracked(k), Tracked(own))?;
        let result_offset = offset % cluster_size;
        Ok((result_chain, result_offset))
    }

    fn count_clusters(&self, Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&FatOwn>) -> (r: Result<u32>)
        requires target(self.fs) == **k, k.wf(), own.wf(**k),
        ensures
            r is Err ==> r->Err_0 == Error::EIO,
            r is Ok ==> r->Ok_0 >= 1 && nth(**k, own.fat(), self.current, (r->Ok_0 - 1) as nat) is Some
                && nth(**k, own.fat(), self.current, r->Ok_0 as nat) is None,
    {
        if !self.fat_in_use() {
            Err(errno!(
                EIO,
                "unable to count clusters when FAT table not in use"
            ))
        } else {
            let mut cluster = self.current;
            let mut cnt: u32 = 1;
            loop
                invariant
                    target(self.fs) == **k, k.wf(), own.wf(**k), 1 <= cnt <= k.super_block.num_clusters,
                    nth(**k, own.fat(), self.current, (cnt - 1) as nat) == Some(cluster),
                decreases k.super_block.num_clusters - cnt,
            {
                let fat = self.fs(Tracked(k)).read_next_fat(cluster, Tracked(own))?;
                match fat {
                    FatValue::Next(next_fat) => {
                        if cnt >= self.fs(Tracked(k)).super_block().num_clusters { // F9 (public #4432, #4519)
                            return Err(errno!(EIO, "FAT chain is longer than the volume"));
                        }
                        cluster = next_fat;
                        cnt += 1;
                    }
                    _ => {
                        return Ok(cnt);
                    }
                }
            }
        }
    }

    pub fn walk(&self, steps: u32, Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&FatOwn>) -> (r: Result<ExfatChain>)
        requires self.wf(**k), own.wf(**k),
        ensures
            r is Ok ==> self.at(**k, own.fat(), steps as int, r->Ok_0.current),
            r is Err ==> r->Err_0 == (if steps > self.num_clusters { Error::EINVAL } else { Error::EIO }),
            r is Ok ==> r->Ok_0.wf(**k) && steps <= self.num_clusters
                && r->Ok_0.num_clusters == self.num_clusters - steps && r->Ok_0.flags == self.flags,
            k.meta_cache.healthy() && steps <= self.num_clusters
                && (self.contiguous() || nth(**k, own.fat(), self.current, steps as nat) is Some) ==> r is Ok,
    {
        if steps > self.num_clusters {
            return Err(errno!(EINVAL, "invalid walking steps for FAT chain"));
        }

        let mut result_cluster = self.current;
        if !self.fat_in_use() {
            result_cluster = (result_cluster + steps) as ClusterID;
        } else {
            for _i in 0..steps
                invariant
                    self.wf(**k), own.wf(**k), steps <= self.num_clusters,
                    nth(**k, own.fat(), self.current, _i as nat) == Some(result_cluster),
                    !self.contiguous(),
            {
                proof { lemma_nth_prefix(&**k, own.fat(), self.current, _i as nat + 1, steps as nat); }
                let fat = self.fs(Tracked(k)).read_next_fat(result_cluster, Tracked(own))?;
                match fat {
                    FatValue::Next(next_fat) => result_cluster = next_fat,
                    _ => return Err(errno!(EIO, "invalid access to FAT cluster")),
                }
            }
        }

        ExfatChain::new(
            clone_weak(&self.fs),
            result_cluster,
            Some(self.num_clusters - steps),
            self.flags,
            Tracked(k),
            Tracked(own),
        )
    }
}

// ===== chains as sequences of clusters =====
/// Consecutive clusters of `s` are linked in the FAT.
pub open spec fn linked(fat: FatMap, s: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < s.len() - 1 ==> #[trigger] fat[s[i]] == s[i + 1]
}
pub open spec fn ended(fat: FatMap, s: Seq<u32>) -> bool {
    s.len() > 0 ==> fat[s.last()] == EXFAT_EOF_CLUSTER
}
pub open spec fn used(bits: Seq<bool>, c: int) -> bool { bits[c - 2] }
/// All clusters of `s` are inside the heap and marked used, and none occurs twice.
pub open spec fn owned(bits: Seq<bool>, s: Seq<u32>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> 2 <= #[trigger] s[i] < bits.len() + 2 && used(bits, s[i] as int)
    &&& s.no_duplicates()
}
/// Bits of the clusters `a..b` replaced by `v`.
pub open spec fn set_bits(bits: Seq<bool>, a: int, b: int, v: bool) -> Seq<bool> {
    Seq::new(bits.len(), |i: int| if a <= i + 2 < b { v } else { bits[i] })
}
/// `t` was free in `b0`, is owned in `b1`, and nothing else changed.
pub open spec fn taken(b0: Seq<bool>, b1: Seq<bool>, t: Seq<u32>) -> bool {
    &&& b0.len() == b1.len()
    &&& owned(b1, t)
    &&& forall|i: int| 0 <= i < t.len() ==> !used(b0, #[trigger] t[i] as int)
    &&& forall|c: u32| 2 <= c < b0.len() + 2 && !t.contains(c) ==> #[trigger] used(b1, c as int) == used(b0, c as int)
}
/// No used cluster became free.
pub open spec fn kept(b0: Seq<bool>, b1: Seq<bool>) -> bool {
    &&& b0.len() == b1.len()
    &&& forall|c: u32| 2 <= c < b0.len() + 2 && used(b0, c as int) ==> #[trigger] used(b1, c as int)
}
proof fn lemma_taken_kept(b0: Seq<bool>, b1: Seq<bool>, t: Seq<u32>)
    requires taken(b0, b1, t),
    ensures kept(b0, b1),
{
    assert forall|c: u32| 2 <= c < b0.len() + 2 && used(b0, c as int) implies #[trigger] used(b1, c as int) by {
        if t.contains(c) { let i = choose|i: int| 0 <= i < t.len() && t[i] == c; assert(!used(b0, t[i] as int)); }
    }
}
/// The converse for truncation.
pub open spec fn released(b0: Seq<bool>, b1: Seq<bool>, t: Seq<u32>) -> bool {
    &&& b0.len() == b1.len()
    &&& forall|i: int| 0 <= i < t.len() ==> !used(b1, #[trigger] t[i] as int)
    &&& forall|c: u32| 2 <= c < b0.len() + 2 && !t.contains(c) ==> #[trigger] used(b1, c as int) == used(b0, c as int)
}
/// The FAT entries of clusters used in `b0` are unchanged, except those in `s`.
pub open spec fn others_kept(f0: FatMap, f1: FatMap, b0: Seq<bool>, s: Seq<u32>) -> bool {
    forall|c: u32| 2 <= c < b0.len() + 2 && used(b0, c as int) && !s.contains(c) ==> #[trigger] f1[c] == f0[c]
}
pub open spec fn alloc_post(f0: FatMap, f1: FatMap, b0: Seq<bool>, b1: Seq<bool>, t: Seq<u32>, n: int) -> bool {
    &&& t.len() == n && n > 0
    &&& taken(b0, b1, t)
    &&& linked(f1, t) && ended(f1, t)
}

impl ExfatChain {
    /// The chain consists of exactly the clusters `s`.
    pub open spec fn repr(self, fat: FatMap, s: Seq<u32>) -> bool {
        &&& s.len() == self.num_clusters
        &&& s.len() > 0 ==> s[0] == self.current
        &&& if self.contiguous() { forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == self.current + i } else { linked(fat, s) }
    }

    /// The chain is `s` followed by `n` newly taken clusters `t`.
    pub open spec fn extended(self, fat: FatMap, b0: Seq<bool>, b1: Seq<bool>, s: Seq<u32>, t: Seq<u32>, n: int) -> bool {
        &&& t.len() == n && taken(b0, b1, t)
        &&& self.repr(fat, s + t) && owned(b1, s + t)
        &&& !self.contiguous() ==> ended(fat, s + t)
    }

    /// `walk(n)` on a chain with clusters `s` gives `s[n]`.
    pub proof fn lemma_repr_at(self, fs: &ExfatFs, fat: FatMap, bits: Seq<bool>, s: Seq<u32>, n: int)
        requires self.repr(fat, s), owned(bits, s), fs.wf(), bits.len() + 2 == fs.super_block.num_clusters, 0 <= n < s.len(),
        ensures self.at(*fs, fat, n, s[n]), forall|c: u32| self.at(*fs, fat, n, c) ==> c == s[n],
        decreases n,
    {
        if n > 0 {
            self.lemma_repr_at(fs, fat, bits, s, n - 1);
            assert(fat[s[n - 1]] == s[n - 1 + 1] || self.contiguous());
        }
    }
}

/// Distinct clusters of the heap are at most num_clusters - 2 many.
proof fn lemma_owned_len(bits: Seq<bool>, s: Seq<u32>)
    requires owned(bits, s),
    ensures s.len() <= bits.len(),
{
    let t = Seq::new(s.len(), |i: int| s[i] as int);
    assert(t.no_duplicates());
    t.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(2, bits.len() as int + 2);
    assert(t.to_set().subset_of(vstd::set_lib::set_int_range(2, bits.len() as int + 2)));
    vstd::set_lib::lemma_len_subset(t.to_set(), vstd::set_lib::set_int_range(2, bits.len() as int + 2));
}

// ===== bitmap.rs, reduced: Vec<bool> for BitVec, no byte-wise search, write_to_disk opaque =====
pub open spec fn count_free(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count_free(s.drop_last()) + (if s.last() { 0nat } else { 1nat }) }
}
proof fn lemma_count(s: Seq<bool>, i: int, b: bool)
    requires 0 <= i < s.len(),
    ensures
        count_free(s.update(i, b)) + (if s[i] { 0int } else { 1 }) == count_free(s) + (if b { 0int } else { 1 }),
        count_free(s) <= s.len(), !s[i] ==> count_free(s) > 0,
        s[i] ==> count_free(s) < s.len(),
    decreases s.len(),
{
    let u = s.update(i, b);
    if i == s.len() - 1 {
        assert(u.drop_last() =~= s.drop_last());
        if s.len() > 1 { lemma_count(s.drop_last(), 0, true); }
    } else {
        assert(u.drop_last() =~= s.drop_last().update(i, b));
        lemma_count(s.drop_last(), i, b);
    }
}
proof fn lemma_count_le(s: Seq<bool>)
    ensures count_free(s) <= s.len(),
{ if s.len() > 0 { lemma_count(s, 0, true); } }

pub struct ExfatBitmap { pub bits: Vec<bool>, pub num_free_cluster: u32, pub num_clusters: u32 }

impl ExfatBitmap {
    pub open spec fn wf(self) -> bool {
        self.bits@.len() + 2 == self.num_clusters && self.num_free_cluster == count_free(self.bits@)
    }
    pub open spec fn free_range(self, c: std::ops::Range<u32>) -> bool {
        &&& 2 <= c.start <= c.end <= self.num_clusters
        &&& forall|x: u32| c.start <= x < c.end ==> !#[trigger] used(self.bits@, x as int)
    }
    fn is_cluster_range_valid(&self, clusters: std::ops::Range<ClusterID>) -> (r: bool)
        ensures r == (clusters.start >= 2 && clusters.end <= self.num_clusters),
    { clusters.start >= EXFAT_RESERVED_CLUSTERS && clusters.end <= self.num_clusters }

    /// Writes the bitmap bytes into the page cache of the data area. Assumed not to touch the FAT.
    #[verifier::external_body]
    fn write_to_disk(&self, start: u32, end: u32, sync: bool) -> (r: Result<()>)
        ensures r is Err ==> r->Err_0 == Error::EIO,
    { unimplemented!() }

    pub fn num_free_clusters(&self) -> (r: u32)
        ensures r == self.num_free_cluster,
    { self.num_free_cluster }

    fn is_used(&self, bit: usize) -> (r: bool)
        requires bit < self.bits@.len(),
        ensures r == self.bits@[bit as int],
    { self.bits[bit] }

    pub fn is_cluster_range_unused(&self, clusters: std::ops::Range<ClusterID>) -> (r: Result<bool>)
        requires self.wf(), clusters.start <= clusters.end,
        ensures r is Ok ==> r->Ok_0 == self.free_range(clusters),
    {
        if !self.is_cluster_range_valid(clusters.start..clusters.end) {
            return Err(errno!(EINVAL, "invalid cluster ranges"));
        }
        for id in clusters.start..clusters.end
            invariant
                self.wf(), 2 <= clusters.start <= clusters.end <= self.num_clusters,
                forall|x: u32| clusters.start <= x < id ==> !#[trigger] used(self.bits@, x as int),
        {
            if self.is_used((id - EXFAT_RESERVED_CLUSTERS) as usize) {
                assert(used(self.bits@, id as int));
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub fn find_next_unused_cluster(&self, cluster: ClusterID) -> (r: Result<ClusterID>)
        requires self.wf(), cluster < u32::MAX,
        ensures
            r is Ok ==> cluster <= r->Ok_0 < self.num_clusters && 2 <= r->Ok_0 && !used(self.bits@, r->Ok_0 as int),
            r is Err ==> r->Err_0 == Error::ENOSPC,
    {
        let clusters = self.find_next_unused_cluster_range_by_bits(cluster, 1)?;
        assert(!used(self.bits@, clusters.start as int));
        Ok(clusters.start)
    }

    /// The byte-wise search for long ranges is replaced by the bit-wise one (see routes/exfat-bitmap).
    pub fn find_next_unused_cluster_range(&self, start: ClusterID, num_clusters: u32) -> (r: Result<std::ops::Range<ClusterID>>)
        requires self.wf(), start + num_clusters <= u32::MAX, num_clusters > 0,
        ensures
            r is Ok ==> self.free_range(r->Ok_0) && r->Ok_0.end - r->Ok_0.start == num_clusters,
            r is Err ==> r->Err_0 == Error::ENOSPC,
    { self.find_next_unused_cluster_range_by_bits(start, num_clusters) }

    fn find_next_unused_cluster_range_by_bits(
        &self,
        search_start_cluster: ClusterID,
        num_clusters: u32,
    ) -> (r: Result<std::ops::Range<ClusterID>>)
        requires self.wf(), search_start_cluster + num_clusters <= u32::MAX, num_clusters > 0,
        ensures
            r is Ok ==> self.free_range(r->Ok_0) && r->Ok_0.end - r->Ok_0.start == num_clusters
                && search_start_cluster <= r->Ok_0.start,
            r is Err ==> r->Err_0 == Error::ENOSPC,
    {
        if !self.is_cluster_range_valid(search_start_cluster..search_start_cluster + num_clusters) {
            return Err(errno!(ENOSPC, "free contiguous clusters not available"));
        }

        let mut cur_index = search_start_cluster - EXFAT_RESERVED_CLUSTERS;
        let end_index = self.num_clusters - EXFAT_RESERVED_CLUSTERS;
        let search_end_index = end_index - num_clusters + 1;
        let mut range_start_index: ClusterID;

        while cur_index < search_end_index
            invariant
                self.wf(), num_clusters > 0, end_index == self.num_clusters - 2, num_clusters <= end_index,
                search_end_index == end_index - num_clusters + 1, search_start_cluster - 2 <= cur_index <= end_index + 1,
                search_start_cluster >= 2,
            decreases end_index + 1 - cur_index,
        {
            if !self.is_used(cur_index as usize) {
                range_start_index = cur_index;
                let mut cnt: u32 = 0;
                while cnt < num_clusters
                    && cur_index < end_index
                    && !self.is_used(cur_index as usize)
                    invariant
                        self.wf(), end_index == self.num_clusters - 2, cnt <= num_clusters,
                        cur_index == range_start_index + cnt, cur_index <= end_index,
                        forall|x: u32| range_start_index + 2 <= x < cur_index + 2 ==> !#[trigger] used(self.bits@, x as int),
                    decreases end_index - cur_index,
                {
                    cnt += 1;
                    cur_index += 1;
                }
                if cnt >= num_clusters {
                    return Ok(range_start_index + EXFAT_RESERVED_CLUSTERS
                        ..range_start_index + EXFAT_RESERVED_CLUSTERS + num_clusters);
                }
            }
            cur_index += 1;
        }
        Err(errno!(ENOSPC))
    }

    pub open spec fn set_post(o: Self, f: Self, a: u32, b: u32, bit: bool, r: Result<()>) -> bool {
        &&& f.wf() && f.num_clusters == o.num_clusters
        &&& if 2 <= a && b <= o.num_clusters {
            f.bits@ == set_bits(o.bits@, a as int, b as int, bit) && (r is Err ==> r->Err_0 == Error::EIO)
        } else { f.bits@ == o.bits@ && r == Err::<(), Error>(Error::EINVAL) }
    }

    pub fn set_used(&mut self, cluster: u32, sync: bool) -> (r: Result<()>)
        requires old(self).wf(), cluster < u32::MAX,
        ensures Self::set_post(*old(self), *final(self), cluster, (cluster + 1) as u32, true, r),
    { self.set_range(cluster..cluster + 1, true, sync) }

    pub fn set_unused(&mut self, cluster: u32, sync: bool) -> (r: Result<()>)
        requires old(self).wf(), cluster < u32::MAX,
        ensures Self::set_post(*old(self), *final(self), cluster, (cluster + 1) as u32, false, r),
    { self.set_range(cluster..cluster + 1, false, sync) }

    pub fn set_range_used(&mut self, clusters: std::ops::Range<ClusterID>, sync: bool) -> (r: Result<()>)
        requires old(self).wf(), clusters.start <= clusters.end,
        ensures Self::set_post(*old(self), *final(self), clusters.start, clusters.end, true, r),
    { self.set_range(clusters, true, sync) }

    pub fn set_range_unused(&mut self, clusters: std::ops::Range<ClusterID>, sync: bool) -> (r: Result<()>)
        requires old(self).wf(), clusters.start <= clusters.end,
        ensures Self::set_post(*old(self), *final(self), clusters.start, clusters.end, false, r),
    { self.set_range(clusters, false, sync) }

    fn set_range(&mut self, clusters: std::ops::Range<ClusterID>, bit: bool, sync: bool) -> (r: Result<()>)
        requires old(self).wf(), clusters.start <= clusters.end,
        ensures Self::set_post(*old(self), *final(self), clusters.start, clusters.end, bit, r),
    {
        if !self.is_cluster_range_valid(clusters.start..clusters.end) {
            return Err(errno!(EINVAL, "invalid cluster ranges"));
        }

        proof { assert(self.bits@ =~= set_bits(old(self).bits@, clusters.start as int, clusters.start as int, bit)); }
        for cluster_id in clusters.start..clusters.end
            invariant
                self.wf(), self.num_clusters == old(self).num_clusters, 2 <= clusters.start <= clusters.end <= self.num_clusters,
                self.bits@ == set_bits(old(self).bits@, clusters.start as int, cluster_id as int, bit),
        {
            let index = (cluster_id - EXFAT_RESERVED_CLUSTERS) as usize;
            let old_bit = self.is_used(index);
            proof { lemma_count(self.bits@, index as int, bit); }
            self.bits.set(index, bit);
            assert(self.bits@ =~= set_bits(old(self).bits@, clusters.start as int, cluster_id + 1, bit));

            if !old_bit && bit {
                self.num_free_cluster -= 1;
            } else if old_bit && !bit {
                self.num_free_cluster += 1;
            }
        }

        self.write_to_disk(clusters.start, clusters.end, sync)?;

        Ok(())
    }
}

proof fn lemma_taken_range(b0: Seq<bool>, b1: Seq<bool>, a: u32, t: Seq<u32>)
    requires
        2 <= a, a + t.len() <= b0.len() + 2, b0.len() + 2 <= u32::MAX,
        forall|i: int| 0 <= i < t.len() ==> #[trigger] t[i] == a + i,
        forall|x: u32| a <= x < a + t.len() ==> !#[trigger] used(b0, x as int),
        b1 == set_bits(b0, a as int, a + t.len(), true),
    ensures taken(b0, b1, t),
{
    assert forall|c: u32| 2 <= c < b0.len() + 2 && !t.contains(c) implies #[trigger] used(b1, c as int) == used(b0, c as int) by {
        if a <= c < a + t.len() { assert(t[c - a] == c); }
    }
}
proof fn lemma_take_one(b0: Seq<bool>, b1: Seq<bool>, b2: Seq<bool>, t: Seq<u32>, c: u32)
    requires taken(b0, b1, t), 2 <= c < b0.len() + 2, !used(b1, c as int), b2 == set_bits(b1, c as int, c + 1, true),
    ensures taken(b0, b2, t.push(c)), !used(b0, c as int),
{
    let u = t.push(c);
    if t.contains(c) { let i = choose|i: int| 0 <= i < t.len() && t[i] == c; assert(used(b1, t[i] as int)); }
    assert forall|i: int| 0 <= i < u.len() implies 2 <= #[trigger] u[i] < b2.len() + 2 && used(b2, u[i] as int) && !used(b0, u[i] as int) by {
        if i < t.len() { assert(u[i] == t[i]); }
    }
    assert forall|x: u32| 2 <= x < b0.len() + 2 && !u.contains(x) implies #[trigger] used(b2, x as int) == used(b0, x as int) by {
        if t.contains(x) { let i = choose|i: int| 0 <= i < t.len() && t[i] == x; assert(u[i] == x); }
        assert(u[t.len() as int] == c);
        assert(used(b1, x as int) == used(b0, x as int));
    }
}
proof fn lemma_release_one(b0: Seq<bool>, b1: Seq<bool>, b2: Seq<bool>, t: Seq<u32>, i: int)
    requires released(b0, b1, t.take(i)), owned(b0, t), 0 <= i < t.len(), b2 == set_bits(b1, t[i] as int, t[i] + 1, false),
    ensures released(b0, b2, t.take(i + 1)),
{
    let u = t.take(i + 1);
    assert(u =~= t.take(i).push(t[i]));
    assert forall|j: int| 0 <= j < u.len() implies !used(b2, #[trigger] u[j] as int) by {
        assert(2 <= t[j] < b0.len() + 2);
        if j < i { assert(t.take(i)[j] == u[j]); }
    }
    assert forall|x: u32| 2 <= x < b0.len() + 2 && !u.contains(x) implies #[trigger] used(b2, x as int) == used(b0, x as int) by {
        if t.take(i).contains(x) { let j = choose|j: int| 0 <= j < i && t.take(i)[j] == x; assert(u[j] == x); }
        assert(u[i] == t[i]);
        assert(used(b1, x as int) == used(b0, x as int));
    }
}
/// A used chain followed by freshly taken clusters is a used chain.
proof fn lemma_append(b0: Seq<bool>, b1: Seq<bool>, s: Seq<u32>, t: Seq<u32>)
    requires owned(b0, s), taken(b0, b1, t),
    ensures owned(b1, s + t),
{
    let u = s + t;
    assert forall|i: int| 0 <= i < s.len() implies !#[trigger] t.contains(s[i]) by {
        if t.contains(s[i]) { let j = choose|j: int| 0 <= j < t.len() && t[j] == s[i]; assert(!used(b0, t[j] as int)); }
    }
    assert forall|i: int| 0 <= i < u.len() implies 2 <= #[trigger] u[i] < b1.len() + 2 && used(b1, u[i] as int) by {
        if i < s.len() { assert(u[i] == s[i]); assert(!t.contains(s[i])); assert(used(b1, s[i] as int) == used(b0, s[i] as int)); }
        else { assert(u[i] == t[i - s.len()]); }
    }
    assert forall|i: int, j: int| 0 <= i < j < u.len() implies u[i] != u[j] by {
        if i < s.len() && j >= s.len() { assert(!t.contains(s[i])); assert(t[j - s.len()] == u[j]); }
    }
}
/// Linking the tail of `s` to the head of `t` joins the two chains.
proof fn lemma_link(f0: FatMap, f1: FatMap, s: Seq<u32>, t: Seq<u32>)
    requires
        s.len() > 0, t.len() > 0, linked(f0, s), linked(f0, t), ended(f0, t), (s + t).no_duplicates(),
        f1 == f0.insert(s.last(), t[0]),
    ensures linked(f1, s + t), ended(f1, s + t),
{
    let u = s + t;
    let n = s.len() as int;
    assert(u[n - 1] == s.last() && u.last() == t.last() && u[u.len() - 1] == t.last());
    assert forall|j: int| 0 <= j < u.len() - 1 implies #[trigger] f1[u[j]] == u[j + 1] by {
        if j < n - 1 { assert(f0[s[j]] == s[j + 1]); assert(u[j] != u[n - 1]); }
        else if j >= n { assert(f0[t[j - n]] == t[j - n + 1]); assert(u[j] != u[n - 1]); }
    }
    assert(u[u.len() - 1] != u[n - 1]);
}
proof fn lemma_flags()
    ensures
        (FatChainFlags { bits: 3 }).has(FatChainFlags { bits: 3 }), !(FatChainFlags { bits: 1 }).has(FatChainFlags { bits: 3 }),
{
    assert(3u8 & 3u8 == 3u8) by (bit_vector);
    assert(1u8 & 3u8 != 3u8) by (bit_vector);
}

// ===== fat.rs: allocation and truncation =====
impl ExfatChain {
    pub open spec fn env(self, fs: ExfatFs, own: FatOwn, bm: ExfatBitmap) -> bool {
        self.wf(fs) && fs.fat_cached() && own.wf(fs) && bm.wf() && bm.num_clusters == fs.super_block.num_clusters
    }

    pub fn cluster_id(&self) -> (r: ClusterID)
        ensures r == self.current,
    { self.current }

    fn set_flags(&mut self, flags: FatChainFlags)
        ensures *final(self) == (ExfatChain { flags, ..*old(self) }),
    { self.flags = flags; }

    fn alloc_cluster_from_empty(
        &mut self,
        num_to_be_allocated: u32,
        bitmap: &mut ExfatBitmap,
        sync_bitmap: bool,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
        Tracked(own): Tracked<&mut FatOwn>,
    ) -> (r: Result<ClusterID>)
        requires
            old(self).env(**k, *old(own), *old(bitmap)), old(self).num_clusters == 0,
            0 < num_to_be_allocated <= old(bitmap).num_free_cluster,
        ensures
            final(own).wf(**k), final(own).bits@ == old(own).bits@, final(bitmap).wf(), final(bitmap).num_clusters == old(bitmap).num_clusters,
            final(self).fs == old(self).fs, final(self).num_clusters == 0,
            others_kept(old(own).fat(), final(own).fat(), old(bitmap).bits@, seq![]),
            kept(old(bitmap).bits@, final(bitmap).bits@),
            r is Ok ==> exists|t: Seq<u32>| {
                &&& t.len() == num_to_be_allocated && t[0] == r->Ok_0 && #[trigger] taken(old(bitmap).bits@, final(bitmap).bits@, t)
                &&& (ExfatChain { num_clusters: num_to_be_allocated, ..*final(self) }).repr(final(own).fat(), t)
                &&& !final(self).contiguous() ==> ended(final(own).fat(), t)
            },
            r is Err ==> r->Err_0 != Error::EINVAL,
    {
        proof { lemma_count_le(bitmap.bits@); lemma_flags(); }
        // Search for a continuous chunk big enough
        let search_result =
            bitmap.find_next_unused_cluster_range(EXFAT_FIRST_CLUSTER, num_to_be_allocated);

        if let Ok(clusters) = search_result {
            bitmap.set_range_used(clusters.start..clusters.end, sync_bitmap)?;
            self.current = clusters.start;
            self.flags = FatChainFlags::FAT_CHAIN_NOT_IN_USE;
            proof {
                let t = Seq::new(num_to_be_allocated as nat, |i: int| (clusters.start + i) as u32);
                lemma_taken_range(old(bitmap).bits@, bitmap.bits@, clusters.start, t);
            }
            Ok(clusters.start)
        } else {
            let allocated_start_cluster =
                self.alloc_cluster_fat(num_to_be_allocated, sync_bitmap, bitmap, Tracked(k), Tracked(own))?;
            self.current = allocated_start_cluster;
            self.flags = FatChainFlags::ALLOC_POSSIBLE;
            Ok(allocated_start_cluster)
        }
    }

    fn alloc_cluster_fat(
        &mut self,
        num_to_be_allocated: u32,
        sync: bool,
        bitmap: &mut ExfatBitmap,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
        Tracked(own): Tracked<&mut FatOwn>,
    ) -> (r: Result<ClusterID>)
        requires old(self).env(**k, *old(own), *old(bitmap)),
        ensures
            *final(self) == *old(self),
            final(own).wf(**k), final(own).bits@ == old(own).bits@, final(bitmap).wf(), final(bitmap).num_clusters == old(bitmap).num_clusters,
            others_kept(old(own).fat(), final(own).fat(), old(bitmap).bits@, seq![]),
            kept(old(bitmap).bits@, final(bitmap).bits@),
            r is Ok ==> exists|w: Seq<u32>| #[trigger] alloc_post(old(own).fat(), final(own).fat(), old(bitmap).bits@,
                final(bitmap).bits@, w, num_to_be_allocated as int) && w[0] == r->Ok_0,
            r is Err ==> r->Err_0 != Error::EINVAL,
    {
        let fs = self.fs(Tracked(k));
        let mut alloc_start_cluster = 0;
        let mut prev_cluster = 0;
        let mut cur_cluster = EXFAT_FIRST_CLUSTER;
        let ghost mut t: Seq<u32> = seq![];
        let ghost b0 = bitmap.bits@;
        let ghost f0 = own.fat();
        for i in 0..num_to_be_allocated
            invariant
                *fs == **k, *self == *old(self), self.env(**k, *own, *bitmap), own.bits@ == old(own).bits@,
                bitmap.num_clusters == old(bitmap).num_clusters, b0 == old(bitmap).bits@, f0 == old(own).fat(),
                t.len() == i, taken(b0, bitmap.bits@, t), linked(own.fat(), t), others_kept(f0, own.fat(), b0, seq![]),
                i > 0 ==> t[0] == alloc_start_cluster && t.last() == prev_cluster,
                i == 0 ==> prev_cluster == 0,
                2 <= cur_cluster < u32::MAX, kept(b0, bitmap.bits@),
        {
            cur_cluster = bitmap.find_next_unused_cluster(cur_cluster)?;
            let ghost b1 = bitmap.bits@;
            proof {
                let x = set_bits(b1, cur_cluster as int, cur_cluster + 1, true);
                assert forall|c: u32| 2 <= c < b0.len() + 2 && used(b0, c as int) implies #[trigger] used(x, c as int) by { assert(used(b1, c as int)); }
                assert(kept(b0, x));
            }
            bitmap.set_used(cur_cluster, sync)?;
            let ghost t1 = t.push(cur_cluster);
            let ghost f1 = own.fat();
            proof { lemma_take_one(b0, b1, bitmap.bits@, t, cur_cluster); }

            if i == 0 {
                alloc_start_cluster = cur_cluster;
            } else {
                assert(t1[i - 1] == prev_cluster && !used(b0, t[i - 1] as int));
                fs.write_next_fat(prev_cluster, FatValue::Next(cur_cluster), sync, Tracked(own))?;
            }
            proof {
                assert forall|j: int| 0 <= j < t1.len() - 1 implies #[trigger] own.fat()[t1[j]] == t1[j + 1] by {
                    if j < i - 1 { assert(f1[t[j]] == t[j + 1]); assert(t[j] != t[i - 1]); }
                }
                t = t1;
            }

            prev_cluster = cur_cluster;
        }
        let ghost f1 = own.fat();
        proof { if num_to_be_allocated > 0 { assert(!used(b0, t[t.len() - 1] as int)); } }
        fs.write_next_fat(prev_cluster, FatValue::EndOfChain, sync, Tracked(own))?;
        proof {
            assert forall|j: int| 0 <= j < t.len() - 1 implies #[trigger] own.fat()[t[j]] == t[j + 1] by {
                assert(f1[t[j]] == t[j + 1]); assert(t[j] != t[t.len() - 1]);
            }
            assert(alloc_post(f0, own.fat(), b0, bitmap.bits@, t, num_to_be_allocated as int));
        }
        Ok(alloc_start_cluster)
    }

    fn remove_cluster_fat(
        &mut self,
        start_physical_cluster: ClusterID,
        drop_num: u32,
        sync_bitmap: bool,
        bitmap: &mut ExfatBitmap,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
        Tracked(own): Tracked<&FatOwn>,
        Ghost(t): Ghost<Seq<u32>>,
    ) -> (r: Result<()>)
        requires
            old(self).env(**k, *own, *old(bitmap)), 
            owned(old(bitmap).bits@, t), linked(own.fat(), t), t.len() == drop_num,
            t.len() > 0 ==> t[0] == start_physical_cluster,
        ensures
            *final(self) == *old(self), final(bitmap).wf(), final(bitmap).num_clusters == old(bitmap).num_clusters,
            r is Ok ==> released(old(bitmap).bits@, final(bitmap).bits@, t) && ended(own.fat(), t),
            ended(own.fat(), t) && r is Err ==> r->Err_0 == Error::EIO,
    {
        let fs = self.fs(Tracked(k));

        let mut cur_cluster = start_physical_cluster;
        for i in 0..drop_num
            invariant
                *fs == **k, *self == *old(self), self.env(**k, *own, *bitmap), bitmap.num_clusters == old(bitmap).num_clusters,
                owned(old(bitmap).bits@, t), linked(own.fat(), t), t.len() == drop_num,
                i < drop_num ==> cur_cluster == t[i as int],
                released(old(bitmap).bits@, bitmap.bits@, t.take(i as int)),
                i == drop_num ==> ended(own.fat(), t),
        {
            let ghost b1 = bitmap.bits@;
            assert(2 <= t[i as int] < bitmap.num_clusters);
            if !fs.is_valid_cluster(cur_cluster) { // F15
                return Err(errno!(EIO, "invalid cluster in chain"));
            }
            bitmap.set_unused(cur_cluster, sync_bitmap)?;
            proof { lemma_release_one(old(bitmap).bits@, b1, bitmap.bits@, t, i as int); }
            assert(i < drop_num - 1 ==> own.fat()[t[i as int]] == t[i + 1]);
            assert(i < drop_num - 1 ==> 2 <= t[i + 1] < bitmap.num_clusters);
            match fs.read_next_fat(cur_cluster, Tracked(own))? {
                FatValue::Next(data) => {
                    cur_cluster = data;
                    if i == drop_num - 1 {
                        return Err(errno!(EINVAL, "invalid fat entry"));
                    }
                }
                FatValue::EndOfChain => {
                    if i != drop_num - 1 {
                        return Err(errno!(EINVAL, "invalid fat entry"));
                    }
                }
                _ => return Err(errno!(EINVAL, "invalid fat entry")),
            }
        }
        assert(t.take(drop_num as int) =~= t);

        Ok(())
    }

    /// Body of extend_clusters under the bitmap lock.
    fn extend_clusters_locked(
        &mut self,
        num_to_be_allocated: u32,
        sync: bool,
        bitmap: &mut ExfatBitmap,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
        Tracked(own): Tracked<&mut FatOwn>,
        Ghost(s): Ghost<Seq<u32>>,
    ) -> (r: Result<ClusterID>)
        requires
            old(self).env(**k, *old(own), *old(bitmap)), num_to_be_allocated > 0,
            old(self).repr(old(own).fat(), s), owned(old(bitmap).bits@, s),
        ensures
            final(self).wf(**k), final(own).wf(**k), final(own).bits@ == old(own).bits@,
            final(bitmap).wf(), final(bitmap).num_clusters == old(bitmap).num_clusters,
            r is Ok ==> exists|t: Seq<u32>| #[trigger] final(self).extended(final(own).fat(), old(bitmap).bits@, final(bitmap).bits@, s, t,
                num_to_be_allocated as int) && t[0] == r->Ok_0,
            r is Err ==> r->Err_0 != Error::EINVAL && final(self).repr(final(own).fat(), s),
            kept(old(bitmap).bits@, final(bitmap).bits@),
            others_kept(old(own).fat(), final(own).fat(), old(bitmap).bits@, s),
    {
        let ghost b0 = bitmap.bits@;
        let ghost f0 = own.fat();
        proof { lemma_flags(); lemma_count_le(b0); lemma_owned_len(b0, s); }
        let fs = self.fs(Tracked(k));

        if num_to_be_allocated > bitmap.num_free_clusters() {
            return Err(errno!(ENOSPC));
        }

        if self.num_clusters == 0 {
            let allocated =
                self.alloc_cluster_from_empty(num_to_be_allocated, bitmap, sync, Tracked(k), Tracked(own))?;
            let ghost t = choose|t: Seq<u32>| {
                    &&& t.len() == num_to_be_allocated && t[0] == allocated && #[trigger] taken(b0, bitmap.bits@, t)
                    &&& (ExfatChain { num_clusters: num_to_be_allocated, ..*self }).repr(own.fat(), t)
                    &&& !self.contiguous() ==> ended(own.fat(), t)
                };
            proof {
                assert(s + t =~= t);
                assert(2 <= t[0] && 2 <= t[t.len() - 1] < bitmap.num_clusters);
            }
            self.num_clusters += num_to_be_allocated;
            assert(self.extended(own.fat(), b0, bitmap.bits@, s, t, num_to_be_allocated as int));
            return Ok(allocated);
        }

        let start_cluster = self.cluster_id();
        let num_clusters = self.num_clusters;

        // Try to alloc contiguously otherwise break the chain.
        if !self.fat_in_use() {
            // First, check if there are enough following clusters.
            // If not, we can give up continuous allocation and turn to fat allocation.
            let current_end = start_cluster + num_clusters;
            let clusters = current_end..current_end.saturating_add(num_to_be_allocated); // F13: `+` could overflow
            if matches!(bitmap.is_cluster_range_unused(clusters.start..clusters.end), Ok(true)) { // F12: was `...?`
                bitmap.set_range_used(clusters, sync)?;
                self.num_clusters += num_to_be_allocated;
                proof {
                    let t = Seq::new(num_to_be_allocated as nat, |i: int| (current_end + i) as u32);
                    lemma_taken_range(b0, bitmap.bits@, current_end, t);
                    lemma_append(b0, bitmap.bits@, s, t);
                    assert(self.extended(own.fat(), b0, bitmap.bits@, s, t, num_to_be_allocated as int));
                }
                return Ok(current_end); // F14: was `start_cluster`
            } else {
                // Break the chain.
                for i in 0..num_clusters - 1
                    invariant
                        *fs == **k, *self == *old(self), self.env(**k, *own, *bitmap), own.bits@ == old(own).bits@,
                        *bitmap == *old(bitmap), b0 == bitmap.bits@, f0 == old(own).fat(), self.contiguous(), self.repr(f0, s), owned(b0, s),
                        start_cluster == self.current, num_clusters == self.num_clusters, num_clusters > 0,
                        forall|j: int| 0 <= j < i ==> #[trigger] own.fat()[s[j]] == s[j + 1],
                        forall|c: u32| !s.contains(c) ==> #[trigger] own.fat()[c] == f0[c],
                {
                    let ghost f1 = own.fat();
                    assert(s.contains(s[i as int]));
                    assert(s[i as int] == start_cluster + i && s[i + 1] == start_cluster + i + 1);
                    let ghost x = (start_cluster + i) as u32;
                    assert forall|c: u32, v: u32| !s.contains(c) implies #[trigger] f1.insert(x, v)[c] == f0[c] by {
                        assert(c != x);
                    }
                    fs.write_next_fat(
                        start_cluster + i,
                        FatValue::Next(start_cluster + i + 1),
                        sync,
                        Tracked(own),
                    )?;
                    assert forall|j: int| 0 <= j < i + 1 implies #[trigger] own.fat()[s[j]] == s[j + 1] by {
                        if j < i { assert(f1[s[j]] == s[j + 1]); }
                    }
                }
                let ghost f1 = own.fat();
                assert(s[num_clusters - 1] == start_cluster + num_clusters - 1);
                fs.write_next_fat(start_cluster + num_clusters - 1, FatValue::EndOfChain, sync, Tracked(own))?;
                assert forall|j: int| 0 <= j < s.len() - 1 implies #[trigger] own.fat()[s[j]] == s[j + 1] by {
                    assert(f1[s[j]] == s[j + 1]);
                }
                self.set_flags(FatChainFlags::ALLOC_POSSIBLE);
            }
        }
        let ghost f2 = own.fat();
        assert(linked(f2, s));

        // Allocate remaining clusters the tail.
        let allocated_start_cluster =
            self.alloc_cluster_fat(num_to_be_allocated, sync, bitmap, Tracked(k), Tracked(own))?;
        let ghost t = choose|t: Seq<u32>| #[trigger] alloc_post(f2, own.fat(), b0, bitmap.bits@, t, num_to_be_allocated as int) && t[0] == allocated_start_cluster;
        let ghost f3 = own.fat();
        proof {
            assert(linked(f3, s)) by {
                assert forall|j: int| 0 <= j < s.len() - 1 implies #[trigger] f3[s[j]] == s[j + 1] by { assert(f2[s[j]] == s[j + 1]); }
            }
            lemma_append(b0, bitmap.bits@, s, t);
            lemma_owned_len(bitmap.bits@, s + t);
            assert(owned(bitmap.bits@, s)) by {
                assert forall|i: int| 0 <= i < s.len() implies 2 <= #[trigger] s[i] < bitmap.bits@.len() + 2 && used(bitmap.bits@, s[i] as int) by {
                    assert((s + t)[i] == s[i]);
                }
            }
            self.lemma_repr_at(&**k, f3, bitmap.bits@, s, num_clusters - 1);
        }

        // Insert allocated clusters to the tail.
        let tail_cluster = self.walk(num_clusters - 1, Tracked(k), Tracked(&*own))?.cluster_id();
        fs.write_next_fat(tail_cluster, FatValue::Next(allocated_start_cluster), sync, Tracked(own))?;
        proof { lemma_link(f3, own.fat(), s, t); }

        self.num_clusters += num_to_be_allocated;
        assert(self.extended(own.fat(), b0, bitmap.bits@, s, t, num_to_be_allocated as int));

        Ok(allocated_start_cluster)
    }

    pub fn extend_clusters(
        &mut self,
        num_to_be_allocated: u32,
        sync: bool,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
        Tracked(own): Tracked<&mut FatOwn>,
        Ghost(s): Ghost<Seq<u32>>,
    ) -> (r: Result<ClusterID>)
        requires
            old(self).wf(**k), k.fat_cached(), old(own).wf(**k), num_to_be_allocated > 0,
            old(self).repr(old(own).fat(), s), owned(old(own).bits@, s),
        ensures
            final(self).wf(**k), final(own).wf(**k),
            r is Ok ==> exists|t: Seq<u32>| #[trigger] final(self).extended(final(own).fat(), old(own).bits@, final(own).bits@, s, t,
                num_to_be_allocated as int) && t[0] == r->Ok_0,
            r is Err ==> r->Err_0 != Error::EINVAL && final(self).repr(final(own).fat(), s),
            kept(old(own).bits@, final(own).bits@),
            // Other chains keep their FAT entries.
            others_kept(old(own).fat(), final(own).fat(), old(own).bits@, s),
    {
        let fs = self.fs(Tracked(k));

        let (mut cell, guard) = fs.bitmap.acquire_write();
        proof { cell.1.borrow().agree(&own.bits); }
        let r = self.extend_clusters_locked(num_to_be_allocated, sync, &mut cell.0, Tracked(k), Tracked(own), Ghost(s));
        let ghost f = own.fat();
        proof {
            cell.1.borrow_mut().update(&mut own.bits, cell.0.bits@);
            assert(own.fat() == f);
            if r is Ok {
                let t = choose|t: Seq<u32>| #[trigger] self.extended(f, old(own).bits@, cell.0.bits@, s, t, num_to_be_allocated as int) && t[0] == r->Ok_0;
                assert(self.extended(own.fat(), old(own).bits@, own.bits@, s, t, num_to_be_allocated as int));
            }
        }
        guard.release_write(cell);
        r
    }

    /// Body of remove_clusters_from_tail under the bitmap lock.
    fn remove_clusters_locked(
        &mut self,
        trunc_start_cluster: ClusterID,
        drop_num: u32,
        sync: bool,
        bitmap: &mut ExfatBitmap,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
        Tracked(own): Tracked<&mut FatOwn>,
        Ghost(s): Ghost<Seq<u32>>,
    ) -> (r: Result<()>)
        requires
            old(self).env(**k, *old(own), *old(bitmap)), old(own).bits@ == old(bitmap).bits@,
            old(self).repr(old(own).fat(), s), owned(old(bitmap).bits@, s), drop_num <= s.len(),
            drop_num > 0 ==> trunc_start_cluster == s[s.len() - drop_num],
            old(self).contiguous() ==> trunc_start_cluster == old(self).current + s.len() - drop_num,
        ensures
            final(self).wf(**k), final(own).wf(**k), final(own).bits@ == old(own).bits@,
            final(bitmap).wf(), final(bitmap).num_clusters == old(bitmap).num_clusters,
            r is Ok ==> {
                let n = s.len() - drop_num;
                &&& final(self).repr(final(own).fat(), s.take(n))
                &&& released(old(bitmap).bits@, final(bitmap).bits@, s.skip(n))
                &&& !final(self).contiguous() && drop_num > 0 ==> ended(final(own).fat(), s.take(n))
            },
            r is Err && drop_num > 0 && (old(self).contiguous() || ended(old(own).fat(), s)) ==> r->Err_0 == Error::EIO,
    {
        let fs = self.fs(Tracked(k));
        let num_clusters = self.num_clusters;
        let ghost n = (num_clusters - drop_num) as int;
        let ghost t = s.skip(n);
        let ghost b0 = bitmap.bits@;
        let ghost f0 = own.fat();
        proof {
            assert forall|i: int| 0 <= i < t.len() implies 2 <= #[trigger] t[i] < b0.len() + 2 && used(b0, t[i] as int) by { assert(t[i] == s[n + i]); }
            if drop_num > 0 { assert(t.last() == s.last()); assert(t[0] == s[n]); }
        }
        if !self.fat_in_use() {
            proof { if s.len() > 0 { assert(s[0] == self.current); } }
            bitmap.set_range_unused(trunc_start_cluster..trunc_start_cluster + drop_num, sync)?;
            proof {
                assert forall|i: int| 0 <= i < t.len() implies !used(bitmap.bits@, #[trigger] t[i] as int) by { assert(t[i] == s[n + i]); }
                assert forall|c: u32| 2 <= c < b0.len() + 2 && !t.contains(c) implies #[trigger] used(bitmap.bits@, c as int) == used(b0, c as int) by {
                    if trunc_start_cluster <= c < trunc_start_cluster + drop_num { assert(t[c - trunc_start_cluster] == s[n + c - trunc_start_cluster]); }
                }
            }
        } else {
            assert forall|j: int| 0 <= j < t.len() - 1 implies #[trigger] f0[t[j]] == t[j + 1] by { assert(f0[s[n + j]] == s[n + j + 1]); }
            self.remove_cluster_fat(trunc_start_cluster, drop_num, sync, bitmap, Tracked(k), Tracked(&*own), Ghost(t))?;
            if drop_num != num_clusters {
                proof { self.lemma_repr_at(&**k, f0, b0, s, n - 1); }
                let tail_cluster = self.walk(num_clusters - drop_num - 1, Tracked(k), Tracked(&*own))?.cluster_id();
                self.fs(Tracked(k))
                    .write_next_fat(tail_cluster, FatValue::EndOfChain, sync, Tracked(own))?;
                assert forall|j: int| 0 <= j < n - 1 implies #[trigger] own.fat()[s.take(n)[j]] == s.take(n)[j + 1] by {
                    assert(f0[s[j]] == s[j + 1]); assert(s[j] != s[n - 1]);
                }
            }
        }

        self.num_clusters -= drop_num;

        Ok(())
    }

    pub fn remove_clusters_from_tail(
        &mut self,
        drop_num: u32,
        sync: bool,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
        Tracked(own): Tracked<&mut FatOwn>,
        Ghost(s): Ghost<Seq<u32>>,
    ) -> (r: Result<()>)
        requires
            old(self).wf(**k), k.fat_cached(), old(own).wf(**k),
            old(self).repr(old(own).fat(), s), owned(old(own).bits@, s),
        ensures
            final(self).wf(**k), final(own).wf(**k),
            r is Ok ==> {
                let n = s.len() - drop_num;
                &&& n >= 0
                &&& final(self).repr(final(own).fat(), s.take(n))
                &&& released(old(own).bits@, final(own).bits@, s.skip(n))
                &&& !final(self).contiguous() && drop_num > 0 ==> ended(final(own).fat(), s.take(n))
            },
            r is Err && 0 < drop_num <= s.len() && (old(self).contiguous() || ended(old(own).fat(), s)) ==> r->Err_0 == Error::EIO,
    {
        let fs = self.fs(Tracked(k));

        let num_clusters = self.num_clusters;
        if drop_num > num_clusters {
            return Err(errno!(EINVAL, "invalid free_num"));
        }
        let ghost n = (num_clusters - drop_num) as int;
        let ghost t = s.skip(n);
        let ghost b0 = own.bits@;
        let ghost f0 = own.fat();
        proof { lemma_flags(); if drop_num > 0 { self.lemma_repr_at(&**k, f0, b0, s, n); } }

        let trunc_start_cluster = self.walk(num_clusters - drop_num, Tracked(k), Tracked(&*own))?.cluster_id();

        let (mut cell, guard) = fs.bitmap.acquire_write();
        proof { cell.1.borrow().agree(&own.bits); }
        let r = self.remove_clusters_locked(trunc_start_cluster, drop_num, sync, &mut cell.0, Tracked(k), Tracked(own), Ghost(s));
        proof { cell.1.borrow_mut().update(&mut own.bits, cell.0.bits@); }
        guard.release_write(cell);
        r
    }
}

// ===== the preconditions are satisfiable and the operations compose =====
#[verifier::external_body]
pub fn downgrade(a: &Arc<ExfatFs>) -> (r: Weak<ExfatFs>)
    ensures target(r) == **a,
{ Arc::downgrade(a) }

impl PageCache {
    /// Arbitrary initial contents: nothing is said about `bytes()`.
    #[verifier::external_body]
    pub fn new(size: usize) -> (r: (PageCache, Tracked<MetaOwn>))
        requires size % 4096 == 0,
        ensures r.1@.id() == r.0.id(), r.0.size() == size,
    { unimplemented!() }
}
impl LruCache {
    #[verifier::external_body]
    pub fn new() -> (r: LruCache)
        ensures r@.dom() == Set::<u32>::empty(),
    { unimplemented!() }
}

/// What the end of mount does: build the locks and the tokens over an arbitrary disk.
fn make_fs(super_block: ExfatSuperBlock, bitmap: ExfatBitmap, size: usize) -> (r: (ExfatFs, Tracked<FatOwn>))
    requires
        super_block.mount_ok(), bitmap.wf(), bitmap.num_clusters == super_block.num_clusters, size % 4096 == 0,
        super_block.fat1_start_sector * super_block.sector_size + 4 * super_block.num_clusters <= size,
    ensures r.0.wf(), r.0.fat_cached(), r.1@.wf(r.0), r.1@.bits@ == bitmap.bits@, r.0.super_block == super_block,
{
    let (meta_cache, Tracked(meta)) = PageCache::new(size);
    let ghost p0 = super_block.fat1_start_sector * super_block.sector_size;
    let ghost byte = |p: int| if p < size { meta.bytes()[p] } else { 0u8 };
    let ghost raw = |c: u32| vstd::bytes::spec_u32_from_le_bytes(
        seq![byte(p0 + 4 * c), byte(p0 + 4 * c + 1), byte(p0 + 4 * c + 2), byte(p0 + 4 * c + 3)]);
    let ghost dom = vstd::set_lib::set_int_range(2, super_block.num_clusters as int).map(|c: int| c as u32);
    proof {
        vstd::set_lib::lemma_int_range(2, super_block.num_clusters as int);
        assert forall|c: u32| #[trigger] dom.contains(c) <==> 2 <= c < super_block.num_clusters by {
            if 2 <= c < super_block.num_clusters {
                assert(vstd::set_lib::set_int_range(2, super_block.num_clusters as int).contains(c as int));
            }
        }
    }
    let tracked (fa, fv) = GhostVarAuth::<FatMap>::new(Map::new(dom, raw));
    let tracked (ba, bv) = GhostVarAuth::<Seq<bool>>::new(bitmap.bits@);
    let num = bitmap.num_clusters;
    let fs = ExfatFs {
        super_block,
        fat_cache: RwLock::new((LruCache::new(), Tracked(fa)), Ghost(CachePred { id: fv.id() })),
        bitmap: RwLock::new((bitmap, Tracked(ba)), Ghost(BitmapPred { id: bv.id(), num })),
        meta_cache,
    };
    let tracked own = FatOwn { meta, cached: fv, bits: bv };
    assert forall|c: u32| fs.valid(c as int) implies #[trigger] own.fat()[c] == fs.raw(own.meta.bytes(), c as int) by {
        assert(dom.contains(c));
        assert(raw(c) == fs.raw(own.meta.bytes(), c as int));
    }
    (fs, Tracked(own))
}

fn sat(bitmap: ExfatBitmap)
    requires bitmap.wf(), bitmap.num_clusters == 102,
{
    let boot = ExfatBootSector { fat_offset: 128, fat_length: 128, cluster_offset: 256, cluster_count: 100,
        root_cluster: 5, sector_size_bits: 9, sector_per_cluster_bits: 3, num_fats: 1 };
    let sb = match read_super_block(boot) { Ok(sb) => sb, Err(_) => return };
    if sb.fat1_start_sector != 128 || sb.sector_size != 512 || sb.num_clusters != 102 { return; }
    let (fs, Tracked(mut own)) = make_fs(sb, bitmap, 102 * 4096);
    let fs = Arc::new(fs);
    // An arbitrary root chain: no panic, terminates.
    let root = ExfatChain::new(downgrade(&fs), sb.root_dir, None, FatChainFlags::ALLOC_POSSIBLE, Tracked(&fs), Tracked(&own));
    if let Ok(c) = root { let _ = c.walk(1, Tracked(&fs), Tracked(&own)); }
    // A new file: extend twice, walk, truncate.
    let ghost s0: Seq<u32> = seq![];
    let mut c = match ExfatChain::new(downgrade(&fs), 0, Some(0), FatChainFlags::ALLOC_POSSIBLE, Tracked(&fs), Tracked(&own)) {
        Ok(c) => c, Err(_) => return };
    let ghost b0 = own.bits@;
    let x = match c.extend_clusters(3, false, Tracked(&fs), Tracked(&mut own), Ghost(s0)) { Ok(x) => x, Err(_) => return };
    let ghost s1 = choose|t: Seq<u32>| #[trigger] c.extended(own.fat(), b0, own.bits@, s0, t, 3);
    assert(s0 + s1 =~= s1);
    let ghost b1 = own.bits@;
    let y = match c.extend_clusters(2, false, Tracked(&fs), Tracked(&mut own), Ghost(s1)) { Ok(y) => y, Err(_) => return };
    let ghost t = choose|t: Seq<u32>| #[trigger] c.extended(own.fat(), b1, own.bits@, s1, t, 2);
    let ghost s2 = s1 + t;
    proof { c.lemma_repr_at(&*fs, own.fat(), own.bits@, s2, 1); }
    if let Ok(w) = c.walk(1, Tracked(&fs), Tracked(&own)) { assert(w.current == s1[1]); }
    if c.remove_clusters_from_tail(4, false, Tracked(&fs), Tracked(&mut own), Ghost(s2)).is_err() { return; }
    assert(c.num_clusters == 1 && c.current == s1[0]) by { assert(s2.take(1)[0] == s1[0]); }
}


// ===== inode.rs, direct I/O (asterinas 2912c5390) =====
// Everything above is the finished FAT proof (routes/exfat-fat/fat.rs). This part has contracts here; FIX n marks changes to the kernel code.
pub const BLOCK_SIZE: usize = 4096;

// ----- trusted environment -----
/// The block device below the data area.
#[verifier::external_body]
pub struct BlockDevice { p: std::sync::Mutex<Vec<u8>> }
/// Permission for the bytes of the data area of one device; `&` allows reads, `&mut` allows writes.
#[verifier::external_body]
pub tracked struct DataOwn { no_copy: NoCopy }
impl DataOwn {
    pub uninterp spec fn id(self) -> int;
    /// Device offsets start()..end() are the data area.
    pub uninterp spec fn start(self) -> int;
    pub uninterp spec fn end(self) -> int;
    pub uninterp spec fn bytes(self) -> Map<int, u8>;
}
impl BlockDevice {
    pub uninterp spec fn id(self) -> int;
    /// The device reports no I/O error.
    pub uninterp spec fn healthy(self) -> bool;
    /// `bid` is a number of a 4096-byte block.
    #[verifier::external_body]
    pub fn read_block(&self, bid: usize, buf: &mut [u8; BLOCK_SIZE], Tracked(d): Tracked<&DataOwn>) -> (r: Result<()>)
        requires d.id() == self.id(), d.start() <= bid * BLOCK_SIZE, bid * BLOCK_SIZE + BLOCK_SIZE <= d.end(),
        ensures
            r is Ok ==> forall|i: int| 0 <= i < BLOCK_SIZE ==> #[trigger] final(buf)@[i] == d.bytes()[bid * BLOCK_SIZE + i],
            r is Err ==> r->Err_0 == Error::EIO && !self.healthy(),
    { unimplemented!() }
    /// On an error the block may hold anything.
    #[verifier::external_body]
    pub fn write_block(&self, bid: usize, buf: &[u8; BLOCK_SIZE], Tracked(d): Tracked<&mut DataOwn>) -> (r: Result<()>)
        requires old(d).id() == self.id(), old(d).start() <= bid * BLOCK_SIZE, bid * BLOCK_SIZE + BLOCK_SIZE <= old(d).end(),
        ensures
            final(d).id() == old(d).id(), final(d).start() == old(d).start(), final(d).end() == old(d).end(),
            forall|p: int| !(bid * BLOCK_SIZE <= p < bid * BLOCK_SIZE + BLOCK_SIZE) ==> #[trigger] final(d).bytes()[p] == old(d).bytes()[p],
            r is Ok ==> forall|i: int| 0 <= i < BLOCK_SIZE ==> #[trigger] final(d).bytes()[bid * BLOCK_SIZE + i] == buf@[i],
            r is Err ==> r->Err_0 == Error::EIO && !self.healthy(),
    { unimplemented!() }
}

/// User buffer to be filled. The view is what has been written into it so far.
#[verifier::external_body]
pub struct VmWriter { v: Vec<u8>, a: usize }
impl VmWriter {
    pub uninterp spec fn view(self) -> Seq<u8>;
    pub uninterp spec fn spec_avail(self) -> nat;
    /// No access to the user memory faults.
    pub uninterp spec fn mapped(self) -> bool;
    #[verifier::external_body]
    pub fn avail(&self) -> (r: usize)
        ensures r == self.spec_avail(),
    { unimplemented!() }
    /// `bio_segment.reader().unwrap().read_fallible(writer)`: copies min(4096, avail) bytes.
    #[verifier::external_body]
    pub fn copy_from_block(&mut self, b: &[u8; BLOCK_SIZE]) -> (r: Result<()>)
        ensures
            final(self).mapped() == old(self).mapped(),
            r is Ok ==> ({
                let n = if old(self).spec_avail() < BLOCK_SIZE { old(self).spec_avail() as int } else { BLOCK_SIZE as int };
                final(self)@ == old(self)@ + b@.take(n) && final(self).spec_avail() == old(self).spec_avail() - n
            }),
            r is Err ==> r->Err_0 == Error::EFAULT && !old(self).mapped(),
    { unimplemented!() }
}
/// User buffer to be written to the file. The view is what has not been consumed yet.
#[verifier::external_body]
pub struct VmReader { v: Vec<u8> }
impl VmReader {
    pub uninterp spec fn view(self) -> Seq<u8>;
    pub uninterp spec fn mapped(self) -> bool;
    #[verifier::external_body]
    pub fn remain(&self) -> (r: usize)
        ensures r == self@.len(),
    { unimplemented!() }
    /// `bio_segment.writer().unwrap().write_fallible(reader)`: copies min(4096, remain) bytes.
    #[verifier::external_body]
    pub fn copy_to_block(&mut self, b: &mut [u8; BLOCK_SIZE]) -> (r: Result<()>)
        ensures
            final(self).mapped() == old(self).mapped(),
            r is Ok ==> ({
                let n = if old(self)@.len() < BLOCK_SIZE { old(self)@.len() as int } else { BLOCK_SIZE as int };
                &&& final(self)@ == old(self)@.skip(n)
                &&& forall|i: int| 0 <= i < BLOCK_SIZE ==> #[trigger] final(b)@[i] == (if i < n { old(self)@[i] } else { old(b)@[i] })
            }),
            r is Err ==> r->Err_0 == Error::EFAULT && !old(self).mapped(),
    { unimplemented!() }
}

/// Page cache of one file. ASSUMPTION: the file is only accessed with O_DIRECT, so there are no dirty pages and these
/// operations do not change the data area.
#[verifier::external_body]
pub struct FileCache { p: std::sync::Mutex<Vec<u8>> }
impl FileCache {
    pub uninterp spec fn healthy(self) -> bool;
    #[verifier::external_body]
    pub fn flush_range(&self, r: std::ops::Range<usize>) -> (res: Result<()>)
        ensures res is Err ==> res->Err_0 == Error::EIO && !self.healthy(),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn invalidate_range(&self, r: std::ops::Range<usize>) -> (res: Result<()>)
        ensures res is Err ==> res->Err_0 == Error::EIO && !self.healthy(),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn evict_range(&self, r: std::ops::Range<usize>) -> (res: Result<()>)
        ensures res is Err ==> res->Err_0 == Error::EIO && !self.healthy(),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn resize(&self, new_size: usize, old_size: usize) -> (res: Result<()>)
        ensures res is Err ==> res->Err_0 == Error::EIO && !self.healthy(),
    { unimplemented!() }
}

/// `bio_segment.reader().unwrap().limit(n).read_fallible(writer)`: copies min(n, avail) bytes. TRUSTED, needed by FIX 3.
impl VmWriter {
    #[verifier::external_body]
    pub fn copy_from_block_limited(&mut self, b: &[u8; BLOCK_SIZE], limit: usize) -> (r: Result<()>)
        requires limit <= BLOCK_SIZE,
        ensures
            final(self).mapped() == old(self).mapped(),
            r is Ok ==> ({
                let n = if old(self).spec_avail() < limit { old(self).spec_avail() as int } else { limit as int };
                final(self)@ == old(self)@ + b@.take(n) && final(self).spec_avail() == old(self).spec_avail() - n
            }),
            r is Err ==> r->Err_0 == Error::EFAULT && !old(self).mapped(),
    { unimplemented!() }
}

// ===== application-level specification (spec.rs, unchanged) =====
/// Contents after `pwrite(f, d, off)`: `d` at `off`, the rest kept, a gap behind the old end reads as zeros (POSIX).
pub open spec fn splice(s: Seq<u8>, off: int, d: Seq<u8>) -> Seq<u8> {
    Seq::new((if s.len() > off + d.len() { s.len() as int } else { off + d.len() }) as nat,
        |i: int| if off <= i < off + d.len() { d[i - off] } else if i < s.len() { s[i] } else { 0u8 })
}
/// What `pread(f, n, off)` returns: the bytes from `off` on, cut at the end of the file.
pub open spec fn slice(s: Seq<u8>, off: int, n: int) -> Seq<u8> {
    let a = if off < s.len() { off } else { s.len() as int };
    let b = if off + n < s.len() { off + n } else { s.len() as int };
    s.subrange(a, b)
}

// ===== files as bytes on disk =====
/// Device offset of byte `o` of cluster `c`.
pub open spec fn pos(sb: ExfatSuperBlock, c: int, o: int) -> int {
    (c - 2) * sb.cluster_size + sb.data_start_sector * sb.sector_size + o
}
/// Device offset of byte `p` of a file with clusters `s`.
pub open spec fn phys(sb: ExfatSuperBlock, s: Seq<u32>, p: int) -> int {
    pos(sb, s[p / sb.cluster_size as int] as int, p % sb.cluster_size as int)
}
/// Contents of a file with clusters `s` and size `size`, read from the device bytes `d`.
pub open spec fn content(sb: ExfatSuperBlock, d: Map<int, u8>, s: Seq<u32>, size: int) -> Seq<u8> {
    Seq::new(size as nat, |p: int| d[phys(sb, s, p)])
}

/// Mounted file system, its open files and the ghost tokens. `chains[g]` are the clusters of file `g`.
pub struct Volume {
    pub fs: Arc<ExfatFs>,
    pub dev: BlockDevice,
    pub inodes: Vec<ExfatInode>,
    pub own: Tracked<FatOwn>,
    pub data: Tracked<DataOwn>,
    pub chains: Ghost<Seq<Seq<u32>>>,
}

/// Geometry premises, established by mkfs / mount: G1 clusters are whole 4096-byte blocks, G2 the cluster heap starts at
/// a block boundary, G3 the device permission covers exactly the cluster heap.
pub open spec fn geo(fs: ExfatFs, dev: BlockDevice, d: DataOwn) -> bool {
    let sb = fs.super_block;
    &&& fs.wf() && fs.fat_cached()
    &&& sb.cluster_size % 4096 == 0
    &&& (sb.data_start_sector * sb.sector_size) % 4096 == 0
    &&& d.id() == dev.id()
    &&& d.start() == sb.data_start_sector * sb.sector_size
    &&& d.end() == d.start() + (sb.num_clusters - 2) * sb.cluster_size
}
/// Two files never share a cluster.
pub open spec fn disjoint(chains: Seq<Seq<u32>>) -> bool {
    forall|g: int, h: int, i: int, j: int| 0 <= g < chains.len() && 0 <= h < chains.len() && g != h
        && 0 <= i < chains[g].len() && 0 <= j < chains[h].len() ==> #[trigger] chains[g][i] != #[trigger] chains[h][j]
}

impl ExfatInode {
    /// A regular file that consists of the clusters `s`: exactly as many as the allocated size needs.
    pub open spec fn wf(self, fs: ExfatFs, own: FatOwn, s: Seq<u32>) -> bool {
        &&& !self.is_directory
        &&& self.start_chain.wf(fs) && self.start_chain.repr(own.fat(), s) && owned(own.bits@, s)
        &&& self.size <= self.size_allocated
        &&& s.len() == ceil(self.size_allocated as int, fs.super_block.cluster_size as int)
    }
}
pub open spec fn ceil(a: int, b: int) -> int { (a + b - 1) / b }

impl Volume {
    pub open spec fn wf(self) -> bool {
        &&& geo(*self.fs, self.dev, self.data@) && self.own@.wf(*self.fs)
        &&& self.chains@.len() == self.inodes@.len()
        &&& forall|g: int| 0 <= g < self.inodes@.len() ==> (#[trigger] self.inodes@[g]).wf(*self.fs, self.own@, self.chains@[g])
        &&& disjoint(self.chains@)
    }
    /// Contents of every file, computed from the bytes on disk.
    pub open spec fn files(self) -> Seq<Seq<u8>> {
        Seq::new(self.inodes@.len(), |g: int| content(self.fs.super_block, self.data@.bytes(), self.chains@[g], self.inodes@[g].size as int))
    }
    /// No component reports an I/O error.
    pub open spec fn healthy(self) -> bool {
        &&& self.dev.healthy() && self.fs.meta_cache.healthy()
        &&& forall|g: int| 0 <= g < self.inodes@.len() ==> (#[trigger] self.inodes@[g]).page_cache.healthy()
    }
}

// ===== the application =====
pub fn save_and_load(v: &mut Volume, f: usize, off: usize, r: &mut VmReader, w: &mut VmWriter) -> (res: Result<()>)
    requires
        old(v).wf(), f < old(v).files().len(), off % 4096 == 0, old(r)@.len() % 4096 == 0, old(r)@.len() > 0,
        off + old(r)@.len() <= i64::MAX, old(w).spec_avail() == old(r)@.len(), old(w)@.len() == 0,
    ensures
        res is Ok ==> final(w)@ == old(r)@,
        forall|g: int| 0 <= g < old(v).files().len() && g != f ==> #[trigger] final(v).files()[g] == old(v).files()[g],
        old(v).healthy() && old(r).mapped() && old(w).mapped() && off + old(r)@.len() <= old(v).files()[f as int].len() ==> res is Ok,
        final(v).wf(), final(v).files().len() == old(v).files().len(),
{
    let ghost d = r@;
    let ghost c0 = v.files()[f as int];
    pwrite(v, f, off, r)?;
    pread(v, f, off, w)?;
    assert(slice(splice(c0, off as int, d), off as int, d.len() as int) =~= d);
    Ok(())
}

pub fn pwrite(v: &mut Volume, f: usize, off: usize, r: &mut VmReader) -> (res: Result<usize>)
    requires
        old(v).wf(), f < old(v).files().len(), off % 4096 == 0, old(r)@.len() % 4096 == 0, old(r)@.len() > 0,
        off + old(r)@.len() <= i64::MAX,
    ensures
        final(v).wf(), final(v).files().len() == old(v).files().len(),
        forall|g: int| 0 <= g < old(v).files().len() && g != f ==> #[trigger] final(v).files()[g] == old(v).files()[g],
        res is Ok ==> res->Ok_0 == old(r)@.len() && final(v).files()[f as int] == splice(old(v).files()[f as int], off as int, old(r)@),
        old(v).healthy() && old(r).mapped() && off + old(r)@.len() <= old(v).files()[f as int].len() ==> res is Ok,
        final(v).healthy() == old(v).healthy(),
{
    let ghost s = v.chains@[f as int];
    let ghost o0 = v.own@;
    let ghost d0 = v.data@.bytes();
    let ghost ino0 = v.inodes@;
    assert(v.inodes@[f as int].wf(*v.fs, v.own@, s));
    let res = v.inodes[f].write_direct_at(off, r, &v.dev, Tracked(&v.fs), Tracked(v.own.borrow_mut()), Tracked(v.data.borrow_mut()), Ghost(s));
    proof {
        let ch0 = v.chains@;
        let s2 = choose|s2: Seq<u32>| #[trigger] safe(v.inodes@[f as int], *v.fs, o0, v.own@, d0, v.data@.bytes(), s, s2)
            && (res is Ok ==> content(v.fs.super_block, v.data@.bytes(), s2, v.inodes@[f as int].size as int)
                == splice(content(v.fs.super_block, d0, s, ino0[f as int].size as int), off as int, old(r)@));
        v.chains@ = ch0.update(f as int, s2);
        lemma_others(&*v.fs, ino0, v.inodes@, o0, v.own@, d0, v.data@.bytes(), ch0, s2, f as int);
        assert forall|g: int| 0 <= g < old(v).files().len() && g != f implies #[trigger] v.files()[g] == old(v).files()[g] by {
            assert(v.inodes@[g] == ino0[g]);
        }
        assert forall|g: int| 0 <= g < ino0.len() implies (#[trigger] v.inodes@[g]).page_cache == ino0[g].page_cache by {}
        if v.healthy() {
            assert forall|g: int| 0 <= g < ino0.len() implies (#[trigger] ino0[g]).page_cache.healthy() by { assert(v.inodes@[g].page_cache.healthy()); }
        }
    }
    res
}

pub fn pread(v: &Volume, f: usize, off: usize, w: &mut VmWriter) -> (res: Result<usize>)
    requires
        v.wf(), f < v.files().len(), off % 4096 == 0, old(w).spec_avail() % 4096 == 0, off + old(w).spec_avail() <= i64::MAX,
        old(w)@.len() == 0,
    ensures
        res is Ok ==> final(w)@ == slice(v.files()[f as int], off as int, old(w).spec_avail() as int) && res->Ok_0 == final(w)@.len(),
        v.healthy() && old(w).mapped() ==> res is Ok,
{
    assert(v.inodes@[f as int].wf(*v.fs, v.own@, v.chains@[f as int]));
    v.inodes[f].read_direct_at(off, w, &v.dev, Tracked(&v.fs), Tracked(v.own.borrow()), Tracked(v.data.borrow()), Ghost(v.chains@[f as int]))
}

// ===== what a write may do to the rest of the volume =====
/// Clusters `s` became `s2`: `s` followed by clusters that were free; used clusters stay used, other FAT entries are kept.
pub open spec fn grown(fs: ExfatFs, o0: FatOwn, o1: FatOwn, s: Seq<u32>, s2: Seq<u32>) -> bool {
    &&& o1.wf(fs) && kept(o0.bits@, o1.bits@) && others_kept(o0.fat(), o1.fat(), o0.bits@, s)
    &&& s2.len() >= s.len() && s2.take(s.len() as int) == s
    &&& forall|i: int| s.len() <= i < s2.len() ==> 2 <= #[trigger] s2[i] < o0.bits@.len() + 2 && !used(o0.bits@, s2[i] as int)
}
/// Bytes of clusters outside `s` are unchanged.
pub open spec fn foreign_kept(sb: ExfatSuperBlock, d0: Map<int, u8>, d1: Map<int, u8>, s: Seq<u32>) -> bool {
    forall|c: u32, o: int| !s.contains(c) && 0 <= o < sb.cluster_size ==> #[trigger] d1[pos(sb, c as int, o)] == d0[pos(sb, c as int, o)]
}
pub open spec fn safe(i1: ExfatInode, fs: ExfatFs, o0: FatOwn, o1: FatOwn, d0: Map<int, u8>, d1: Map<int, u8>, s: Seq<u32>, s2: Seq<u32>) -> bool {
    grown(fs, o0, o1, s, s2) && i1.wf(fs, o1, s2) && foreign_kept(fs.super_block, d0, d1, s2)
}
/// `cur` with offset `co` stands at block `j` of the file `s`; `co` may be the end of cluster number `q`.
pub open spec fn cursor(fs: ExfatFs, fat: FatMap, s: Seq<u32>, cur: ExfatChain, co: int, j: int, q: int) -> bool {
    &&& 0 <= q < s.len() && j * 4096 == q * fs.super_block.cluster_size + co
    &&& 0 <= co <= fs.super_block.cluster_size && co % 4096 == 0
    &&& cur.wf(fs) && cur.repr(fat, s.skip(q))
}

// ===== lemmas =====
/// The other files keep their invariant and their contents.
proof fn lemma_others(fs: &ExfatFs, i0: Seq<ExfatInode>, i1: Seq<ExfatInode>, o0: FatOwn, o1: FatOwn, d0: Map<int, u8>, d1: Map<int, u8>,
    ch: Seq<Seq<u32>>, s2: Seq<u32>, f: int)
    requires
        fs.wf(), o0.wf(*fs), ch.len() == i0.len(), i1.len() == i0.len(), 0 <= f < i0.len(), disjoint(ch),
        forall|g: int| 0 <= g < i0.len() ==> (#[trigger] i0[g]).wf(*fs, o0, ch[g]),
        forall|g: int| 0 <= g < i0.len() && g != f ==> #[trigger] i1[g] == i0[g],
        safe(i1[f], *fs, o0, o1, d0, d1, ch[f], s2),
    ensures
        disjoint(ch.update(f, s2)),
        forall|g: int| 0 <= g < i0.len() ==> (#[trigger] i1[g]).wf(*fs, o1, ch.update(f, s2)[g]),
        forall|g: int| 0 <= g < i0.len() && g != f ==>
            content(fs.super_block, d1, ch[g], (#[trigger] i1[g]).size as int) == content(fs.super_block, d0, ch[g], i0[g].size as int),
{
    let sb = fs.super_block;
    let c2 = ch.update(f, s2);
    let s = ch[f];
    // Clusters of other files are neither old nor new clusters of f.
    assert forall|g: int, i: int| 0 <= g < ch.len() && g != f && 0 <= i < ch[g].len() implies
        !s2.contains(#[trigger] ch[g][i]) && !s.contains(ch[g][i]) && used(o0.bits@, ch[g][i] as int) by {
        let c = ch[g][i];
        assert(i0[g].wf(*fs, o0, ch[g]));
        if s.contains(c) { let j = choose|j: int| 0 <= j < s.len() && s[j] == c; assert(ch[f][j] == c); }
        if s2.contains(c) {
            let j = choose|j: int| 0 <= j < s2.len() && s2[j] == c;
            if j < s.len() { assert(s2.take(s.len() as int)[j] == c); assert(ch[f][j] == c); }
        }
    }
    assert forall|g: int, h: int, i: int, j: int| 0 <= g < c2.len() && 0 <= h < c2.len() && g != h
        && 0 <= i < c2[g].len() && 0 <= j < c2[h].len() implies #[trigger] c2[g][i] != #[trigger] c2[h][j] by {
        if g == f { assert(!s2.contains(ch[h][j])); assert(s2.contains(s2[i])); }
        else if h == f { assert(!s2.contains(ch[g][i])); assert(s2.contains(s2[j])); }
        else { assert(ch[g][i] != ch[h][j]); }
    }
    assert forall|g: int| 0 <= g < i0.len() implies (#[trigger] i1[g]).wf(*fs, o1, c2[g]) by {
        if g != f {
            let u = ch[g];
            assert(i0[g].wf(*fs, o0, u));
            assert forall|i: int| 0 <= i < u.len() implies 2 <= #[trigger] u[i] < o1.bits@.len() + 2 && used(o1.bits@, u[i] as int) by {
                assert(used(o0.bits@, ch[g][i] as int));
            }
            if !i0[g].start_chain.contiguous() {
                assert forall|i: int| 0 <= i < u.len() - 1 implies #[trigger] o1.fat()[u[i]] == u[i + 1] by {
                    assert(!s.contains(ch[g][i])); assert(o0.fat()[u[i]] == u[i + 1]);
                }
            }
        }
    }
    assert forall|g: int| 0 <= g < i0.len() && g != f implies
        content(sb, d1, ch[g], (#[trigger] i1[g]).size as int) == content(sb, d0, ch[g], i0[g].size as int) by {
        let u = ch[g];
        assert(i0[g].wf(*fs, o0, u));
        let cs = sb.cluster_size as int;
        lemma_ceil(i0[g].size_allocated as int, cs);
        assert forall|p: int| 0 <= p < i0[g].size implies #[trigger] d1[phys(sb, u, p)] == d0[phys(sb, u, p)] by {
            lemma_index(p, u.len() as int, cs);
            assert(!s2.contains(ch[g][p / cs]));
        }
        assert(content(sb, d1, u, i1[g].size as int) =~= content(sb, d0, u, i0[g].size as int));
    }
}

proof fn lemma_ceil(a: int, b: int)
    requires 0 <= a, 1 <= b,
    ensures a <= ceil(a, b) * b < a + b, 0 <= ceil(a, b), (ceil(a, b) * b) / b == ceil(a, b),
        forall|c: int| a <= c ==> ceil(a, b) <= #[trigger] ceil(c, b),
{
    let n = ceil(a, b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a + b - 1, b);
    vstd::arithmetic::div_mod::lemma_mod_bound(a + b - 1, b);
    vstd::arithmetic::mul::lemma_mul_is_commutative(b, n);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(a + b - 1, b);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(n, b);
    assert forall|c: int| a <= c implies ceil(a, b) <= #[trigger] ceil(c, b) by {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(a + b - 1, c + b - 1, b);
    }
}
proof fn lemma_index(p: int, n: int, b: int)
    requires 0 <= p < n * b, 1 <= b,
    ensures 0 <= p / b < n, 0 <= p % b < b, p == (p / b) * b + p % b,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p, b);
    vstd::arithmetic::div_mod::lemma_mod_bound(p, b);
    let q = p / b;
    assert(b * q == q * b) by (nonlinear_arith);
    assert(0 <= q < n) by (nonlinear_arith) requires p == q * b + p % b, 0 <= p % b < b, 0 <= p < n * b, 1 <= b;
}
proof fn lemma_div_unique(p: int, b: int, q: int, r: int)
    requires p == q * b + r, 0 <= r < b,
    ensures p / b == q, p % b == r,
{ vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(p, b, q, r); }

/// Different (cluster, offset) pairs are different device offsets.
proof fn lemma_inj(sb: ExfatSuperBlock, c: int, o: int, d: int, u: int)
    requires pos(sb, c, o) == pos(sb, d, u), 0 <= o < sb.cluster_size, 0 <= u < sb.cluster_size,
    ensures c == d, o == u,
{
    let cs = sb.cluster_size as int;
    lemma_div_unique((c - 2) * cs + o, cs, c - 2, o);
    lemma_div_unique((d - 2) * cs + u, cs, d - 2, u);
}
/// Block `j` of a file is one block of the device, inside the cluster heap.
proof fn lemma_block(fs: &ExfatFs, bits: Seq<bool>, s: Seq<u32>, j: int)
    requires
        fs.wf(), fs.super_block.cluster_size % 4096 == 0,
        (fs.super_block.data_start_sector * fs.super_block.sector_size) % 4096 == 0,
        owned(bits, s), bits.len() + 2 == fs.super_block.num_clusters, 0 <= j, j * 4096 < s.len() * fs.super_block.cluster_size,
    ensures
        ({
            let sb = fs.super_block;
            let b = phys(sb, s, j * 4096);
            let start = sb.data_start_sector * sb.sector_size;
            &&& b % 4096 == 0 && start <= b && b + 4096 <= start + (sb.num_clusters - 2) * sb.cluster_size
            &&& j * 4096 + 4096 <= s.len() * sb.cluster_size && b + 4096 <= 0x400_0000_0000_0000
            &&& forall|i: int| 0 <= i < 4096 ==> #[trigger] phys(sb, s, j * 4096 + i) == b + i
        }),
{
    let sb = fs.super_block;
    let cs = sb.cluster_size as int;
    let start = sb.data_start_sector * sb.sector_size;
    let m = cs / 4096;
    let p = j * 4096;
    lemma_index(p, s.len() as int, cs);
    let q = p / cs;
    let r = p % cs;
    assert(q * cs == 4096 * (q * m)) by (nonlinear_arith) requires cs == 4096 * m;
    assert(r == 4096 * (j - q * m));
    assert(r + 4096 <= cs);
    let c = s[q] as int;
    assert((c - 2) * cs == 4096 * ((c - 2) * m)) by (nonlinear_arith) requires cs == 4096 * m;
    assert(0 <= (c - 2) * cs && (c - 2) * cs + cs <= (sb.num_clusters - 2) * cs) by (nonlinear_arith)
        requires 2 <= c, c + 1 <= sb.num_clusters, 0 <= cs;
    assert(q * cs + cs <= s.len() * cs) by (nonlinear_arith) requires q + 1 <= s.len(), 0 <= cs;
    assert((sb.num_clusters - 2) * cs <= 0x1_0000_0000 * 0x200_0000) by (nonlinear_arith)
        requires 0 <= sb.num_clusters - 2 <= 0x1_0000_0000, 0 <= cs <= 0x200_0000;
    assert(0 <= start <= 0x1_0000_0000 * 4096) by (nonlinear_arith)
        requires start == sb.data_start_sector * sb.sector_size, 0 <= sb.data_start_sector <= 0x1_0000_0000, 0 <= sb.sector_size <= 4096;
    assert forall|i: int| 0 <= i < 4096 implies #[trigger] phys(sb, s, p + i) == phys(sb, s, p) + i by {
        lemma_div_unique(p + i, cs, q, r + i);
    }
}
/// The bytes `d1` differ from `d0` in block `j` of the file only: other clusters are kept, and so are other bytes of the file.
proof fn lemma_block_frame(fs: &ExfatFs, bits: Seq<bool>, s: Seq<u32>, d0: Map<int, u8>, d1: Map<int, u8>, j: int)
    requires
        fs.wf(), fs.super_block.cluster_size % 4096 == 0,
        (fs.super_block.data_start_sector * fs.super_block.sector_size) % 4096 == 0,
        owned(bits, s), bits.len() + 2 == fs.super_block.num_clusters, 0 <= j, j * 4096 < s.len() * fs.super_block.cluster_size,
        ({
            let b = phys(fs.super_block, s, j * 4096);
            forall|x: int| !(b <= x < b + 4096) ==> #[trigger] d1[x] == d0[x]
        }),
    ensures
        foreign_kept(fs.super_block, d0, d1, s),
        forall|p: int| 0 <= p < s.len() * fs.super_block.cluster_size && !(j * 4096 <= p < j * 4096 + 4096) ==>
            #[trigger] d1[phys(fs.super_block, s, p)] == d0[phys(fs.super_block, s, p)],
{
    let sb = fs.super_block;
    let cs = sb.cluster_size as int;
    let b = phys(sb, s, j * 4096);
    lemma_block(fs, bits, s, j);
    assert forall|c: u32, o: int| !s.contains(c) && 0 <= o < sb.cluster_size implies #[trigger] d1[pos(sb, c as int, o)] == d0[pos(sb, c as int, o)] by {
        let x = pos(sb, c as int, o);
        if b <= x < b + 4096 {
            let p2 = j * 4096 + (x - b);
            assert(phys(sb, s, p2) == x);
            lemma_index(p2, s.len() as int, cs);
            lemma_inj(sb, c as int, o, s[p2 / cs] as int, p2 % cs);
            assert(s.contains(s[p2 / cs]));
        }
    }
    assert forall|p: int| 0 <= p < s.len() * sb.cluster_size && !(j * 4096 <= p < j * 4096 + 4096) implies
        #[trigger] d1[phys(sb, s, p)] == d0[phys(sb, s, p)] by {
        let x = phys(sb, s, p);
        lemma_index(p, s.len() as int, cs);
        if b <= x < b + 4096 {
            let p2 = j * 4096 + (x - b);
            assert(phys(sb, s, p2) == x);
            lemma_index(p2, s.len() as int, cs);
            lemma_inj(sb, s[p / cs] as int, p % cs, s[p2 / cs] as int, p2 % cs);
        }
    }
}
/// The result of `walk(n)` consists of the clusters from number `n` on.
proof fn lemma_walked(fs: &ExfatFs, fat: FatMap, bits: Seq<bool>, s: Seq<u32>, cur: ExfatChain, n: int, r: ExfatChain)
    requires
        cur.repr(fat, s), owned(bits, s), fs.wf(), bits.len() + 2 == fs.super_block.num_clusters, 0 <= n < s.len(),
        cur.at(*fs, fat, n, r.current), r.num_clusters == cur.num_clusters - n, r.flags == cur.flags,
    ensures r.repr(fat, s.skip(n)),
{
    cur.lemma_repr_at(fs, fat, bits, s, n);
    let t = s.skip(n);
    if !cur.contiguous() {
        assert forall|i: int| 0 <= i < t.len() - 1 implies #[trigger] fat[t[i]] == t[i + 1] by { assert(fat[s[n + i]] == s[n + i + 1]); }
    }
}
/// `walk(n)` meets no end of chain.
proof fn lemma_can_walk(fs: &ExfatFs, fat: FatMap, bits: Seq<bool>, s: Seq<u32>, cur: ExfatChain, n: int)
    requires cur.repr(fat, s), owned(bits, s), fs.wf(), bits.len() + 2 == fs.super_block.num_clusters, 0 <= n < s.len(),
    ensures cur.contiguous() || nth(*fs, fat, cur.current, n as nat) is Some, n <= cur.num_clusters,
{ cur.lemma_repr_at(fs, fat, bits, s, n); }
proof fn lemma_skip_owned(bits: Seq<bool>, s: Seq<u32>, q: int)
    requires owned(bits, s), 0 <= q <= s.len(),
    ensures owned(bits, s.skip(q)),
{
    let t = s.skip(q);
    assert forall|i: int| 0 <= i < t.len() implies 2 <= #[trigger] t[i] < bits.len() + 2 && used(bits, t[i] as int) by { assert(t[i] == s[q + i]); }
}
/// At the start: offset `off` of the file.
proof fn lemma_cursor_start(fs: &ExfatFs, fat: FatMap, bits: Seq<bool>, s: Seq<u32>, c0: ExfatChain, off: int)
    requires
        c0.repr(fat, s), owned(bits, s), fs.wf(), bits.len() + 2 == fs.super_block.num_clusters,
        fs.super_block.cluster_size % 4096 == 0, off % 4096 == 0, 0 <= off < s.len() * fs.super_block.cluster_size,
    ensures
        ({
            let cs = fs.super_block.cluster_size as int;
            &&& off / cs <= c0.num_clusters && (c0.contiguous() || nth(*fs, fat, c0.current, (off / cs) as nat) is Some)
            &&& forall|r: ExfatChain| r.wf(*fs) && #[trigger] c0.at(*fs, fat, off / cs, r.current) && r.num_clusters == c0.num_clusters - off / cs
                && r.flags == c0.flags ==> cursor(*fs, fat, s, r, off % cs, off / 4096, off / cs)
        }),
{
    let cs = fs.super_block.cluster_size as int;
    lemma_index(off, s.len() as int, cs);
    let q = off / cs;
    lemma_can_walk(fs, fat, bits, s, c0, q);
    let m = cs / 4096;
    assert(q * cs == 4096 * (q * m)) by (nonlinear_arith) requires cs == 4096 * m;
    assert forall|r: ExfatChain| r.wf(*fs) && #[trigger] c0.at(*fs, fat, q, r.current) && r.num_clusters == c0.num_clusters - q
        && r.flags == c0.flags implies cursor(*fs, fat, s, r, off % cs, off / 4096, q) by {
        lemma_walked(fs, fat, bits, s, c0, q, r);
    }
}
/// At the end of a cluster with another block of the file to come: `walk(1)` succeeds and gives the next cluster.
proof fn lemma_cursor_next(fs: &ExfatFs, fat: FatMap, bits: Seq<bool>, s: Seq<u32>, cur: ExfatChain, j: int, q: int)
    requires
        owned(bits, s), fs.wf(), bits.len() + 2 == fs.super_block.num_clusters,
        cursor(*fs, fat, s, cur, fs.super_block.cluster_size as int, j, q), j * 4096 < s.len() * fs.super_block.cluster_size,
    ensures
        1 <= cur.num_clusters && (cur.contiguous() || nth(*fs, fat, cur.current, 1) is Some),
        forall|r: ExfatChain| r.wf(*fs) && #[trigger] cur.at(*fs, fat, 1, r.current) && r.num_clusters == cur.num_clusters - 1
            && r.flags == cur.flags ==> cursor(*fs, fat, s, r, 0, j, q + 1),
{
    let cs = fs.super_block.cluster_size as int;
    assert(q * cs + cs == (q + 1) * cs) by (nonlinear_arith);
    assert(q + 1 < s.len()) by (nonlinear_arith) requires (q + 1) * cs < s.len() * cs, 0 <= cs;
    let t = s.skip(q);
    lemma_skip_owned(bits, s, q);
    lemma_can_walk(fs, fat, bits, t, cur, 1);
    assert forall|r: ExfatChain| r.wf(*fs) && #[trigger] cur.at(*fs, fat, 1, r.current) && r.num_clusters == cur.num_clusters - 1
        && r.flags == cur.flags implies cursor(*fs, fat, s, r, 0, j, q + 1) by {
        lemma_walked(fs, fat, bits, t, cur, 1, r);
        assert(t.skip(1) =~= s.skip(q + 1));
    }
}
/// Inside a cluster: the device offset the code computes is the one of block `j`, and the cursor can move by one block.
proof fn lemma_cursor_here(fs: &ExfatFs, fat: FatMap, bits: Seq<bool>, s: Seq<u32>, cur: ExfatChain, co: int, j: int, q: int)
    requires
        owned(bits, s), fs.wf(), bits.len() + 2 == fs.super_block.num_clusters, fs.super_block.cluster_size % 4096 == 0,
        (fs.super_block.data_start_sector * fs.super_block.sector_size) % 4096 == 0,
        cursor(*fs, fat, s, cur, co, j, q), co < fs.super_block.cluster_size, 0 <= j,
    ensures
        j * 4096 < s.len() * fs.super_block.cluster_size, 2 <= cur.current,
        pos(fs.super_block, cur.current as int, co) == phys(fs.super_block, s, j * 4096),
        cursor(*fs, fat, s, cur, co + 4096, j + 1, q),
{
    let cs = fs.super_block.cluster_size as int;
    assert(s.skip(q)[0] == s[q]);
    lemma_div_unique(j * 4096, cs, q, co);
    assert(q * cs + cs <= s.len() * cs) by (nonlinear_arith) requires q + 1 <= s.len(), 0 <= cs;
}

// ----- code under test -----
// Extraction: the RwMutex around the inode is dropped (`&mut self`), time stamps are dropped, one bio per block is a
// call of read_block / write_block, `for _ in Bid::from_offset(a)..Bid::from_offset(b)` is a range of block numbers.
// In three places the result of a call is bound to a variable before `?`, to put a proof block in between.
fn is_block_aligned(off: usize) -> (r: bool) ensures r == (off % 4096 == 0), { off % BLOCK_SIZE == 0 }
fn min(a: usize, b: usize) -> (r: usize) ensures r == (if a < b { a } else { b }), { if a < b { a } else { b } }
fn max(a: usize, b: usize) -> (r: usize) ensures r == (if a < b { b } else { a }), { if a < b { b } else { a } }
fn align_down(x: usize, a: usize) -> (r: usize)
    requires a > 0,
    ensures r == x as int / a as int * a, r <= x,
{
    proof { lemma_down(x as int, a as int); }
    x / a * a
}
proof fn lemma_down(x: int, a: int)
    requires 0 <= x, a > 0,
    ensures 0 <= x / a * a <= x,
{ assert(0 <= x / a * a <= x) by (nonlinear_arith) requires 0 <= x, a > 0; }
fn align_up(x: usize, a: usize) -> (r: usize)
    requires a > 0, x + a <= usize::MAX,
    ensures r == ceil(x as int, a as int) * a,
{
    proof { lemma_down(x + (a - 1), a as int); }
    (x + (a - 1)) / a * a
}

pub struct ExfatInode {
    pub is_directory: bool,
    pub start_chain: ExfatChain,
    /// Valid size of the file.
    pub size: usize,
    pub size_allocated: usize,
    pub page_cache: FileCache,
}

impl ExfatInode {
    fn resize(&mut self, new_size: usize, Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&mut FatOwn>, Ghost(s): Ghost<Seq<u32>>) -> (r: Result<()>)
        requires
            k.wf(), k.fat_cached(), old(own).wf(**k), old(self).wf(**k, *old(own), s), old(self).size_allocated < new_size <= i64::MAX,
        ensures
            final(self).size == old(self).size, final(self).page_cache == old(self).page_cache,
            exists|s2: Seq<u32>| #[trigger] grown(**k, *old(own), *final(own), s, s2) && final(self).wf(**k, *final(own), s2),
            r is Ok ==> final(self).size_allocated == new_size,
    {
        let cluster_size = self.start_chain.cluster_size(Tracked(k));
        let num_clusters = self.start_chain.num_clusters;
        proof {
            lemma_ceil(new_size as int, cluster_size as int);
            lemma_ceil(self.size_allocated as int, cluster_size as int);
            assert(s.take(s.len() as int) =~= s);
            assert(grown(**k, *old(own), *own, s, s));
        }
        let new_num_clusters = align_up(new_size, cluster_size) / cluster_size;
        if new_num_clusters > u32::MAX as usize { // FIX 6: `as u32` truncated the number of clusters
            return Err(errno!(ENOSPC));
        }
        let new_num_clusters = new_num_clusters as u32;
        if new_num_clusters > num_clusters {
            // New clusters should be allocated.
            let r = self.start_chain.extend_clusters(new_num_clusters - num_clusters, false, Tracked(k), Tracked(own), Ghost(s));
            proof {
                let b0 = old(own).bits@;
                let b1 = own.bits@;
                if r is Ok {
                    let t = choose|t: Seq<u32>| #[trigger] self.start_chain.extended(own.fat(), b0, b1, s, t, new_num_clusters - num_clusters);
                    let s2 = s + t;
                    assert(s2.take(s.len() as int) =~= s);
                    assert forall|i: int| s.len() <= i < s2.len() implies 2 <= #[trigger] s2[i] < b0.len() + 2 && !used(b0, s2[i] as int) by {
                        assert(s2[i] == t[i - s.len()]);
                    }
                    assert(grown(**k, *old(own), *own, s, s2));
                } else {
                    assert forall|i: int| 0 <= i < s.len() implies 2 <= #[trigger] s[i] < b1.len() + 2 && used(b1, s[i] as int) by { assert(used(b0, s[i] as int)); }
                    assert(grown(**k, *old(own), *own, s, s));
                }
            }
            r?;
        } else if new_num_clusters < num_clusters {
            // Some exist clusters should be truncated.
            self.start_chain.remove_clusters_from_tail(num_clusters - new_num_clusters, false, Tracked(k), Tracked(own), Ghost(s))?;
            if new_size < self.size {
                // Valid data is truncated.
                self.size = new_size;
            }
        }
        self.size_allocated = new_size;
        Ok(())
    }

    // The offset and the length of buffer must be multiples of the block size.
    pub fn read_direct_at(&self, offset: usize, writer: &mut VmWriter, dev: &BlockDevice,
        Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&FatOwn>, Tracked(data): Tracked<&DataOwn>, Ghost(s): Ghost<Seq<u32>>) -> (r: Result<usize>)
        requires
            geo(**k, *dev, *data), own.wf(**k), self.wf(**k, *own, s), offset % 4096 == 0, old(writer).spec_avail() % 4096 == 0,
            offset + old(writer).spec_avail() <= i64::MAX, old(writer)@.len() == 0,
        ensures
            r is Ok ==> r->Ok_0 == final(writer)@.len() && final(writer)@
                == slice(content(k.super_block, data.bytes(), s, self.size as int), offset as int, old(writer).spec_avail() as int),
            dev.healthy() && k.meta_cache.healthy() && self.page_cache.healthy() && old(writer).mapped() ==> r is Ok,
    {
        if self.is_directory {
            return Err(errno!(EISDIR));
        }
        if !is_block_aligned(offset) || !is_block_aligned(writer.avail()) {
            return Err(errno!(EINVAL, "not block-aligned"));
        }
        let sector_size = self.start_chain.fs(Tracked(k)).super_block().sector_size as usize;
        let (read_off, read_len) = {
            let file_size = self.size;
            let start = min(file_size, offset); // FIX 3: was rounded down to a sector, which cut the end of the file off
            let end = min(file_size, offset + writer.avail()); // FIX 3: likewise
            (start, end - start)
        };
        let ghost cont = content(k.super_block, data.bytes(), s, self.size as int);
        let ghost avail = writer.spec_avail() as int;
        let ghost end = read_off + read_len;

        self.page_cache.flush_range(read_off..read_off + read_len)?;
        if read_len == 0 { // FIX 4: walking to the end of a full last cluster is an error in a FAT chain
            assert(writer@ =~= slice(cont, offset as int, avail));
            return Ok(0);
        }

        let mut bio_segment = [0u8; BLOCK_SIZE];

        proof {
            lemma_ceil(self.size_allocated as int, k.super_block.cluster_size as int);
            lemma_cursor_start(&**k, own.fat(), own.bits@, s, self.start_chain, read_off as int);
            lemma_ceil(end, 4096);
        }
        let start_pos = self.start_chain.walk_to_cluster_at_offset(read_off, Tracked(k), Tracked(own))?;
        let cluster_size = self.start_chain.cluster_size(Tracked(k));
        let mut cur_cluster = start_pos.0;
        let mut cur_offset = start_pos.1;
        let ghost mut q = read_off as int / cluster_size as int;
        for _i in read_off / BLOCK_SIZE..align_up(read_off + read_len, BLOCK_SIZE) / BLOCK_SIZE // FIX 3: was rounded down
            invariant
                geo(**k, *dev, *data), own.wf(**k), self.wf(**k, *own, s), cluster_size == k.super_block.cluster_size,
                cont == content(k.super_block, data.bytes(), s, self.size as int),
                read_off % 4096 == 0, 0 < read_len, end == read_off + read_len, end <= self.size, read_len <= avail,
                self.size <= s.len() * cluster_size, self.size <= usize::MAX,
                _i * 4096 < end + 4096, read_off <= _i * 4096, ceil(end, 4096) * 4096 < end + 4096,
                cursor(**k, own.fat(), s, cur_cluster, cur_offset as int, _i as int, q),
                writer@ == cont.subrange(read_off as int, if _i * 4096 < end { _i * 4096 } else { end }),
                writer.spec_avail() == avail - writer@.len(), writer.mapped() == old(writer).mapped(),
        {
            assert(_i < ceil(end, 4096));
            assert(_i * 4096 < end);
            if cur_offset >= cluster_size { // FIX 2: moved here from the end of the body, where it ran past the last cluster
                proof { lemma_cursor_next(&**k, own.fat(), own.bits@, s, cur_cluster, _i as int, q); }
                cur_cluster = cur_cluster.walk(1, Tracked(k), Tracked(own))?;
                cur_offset %= BLOCK_SIZE;
                proof { q = q + 1; }
            }
            proof {
                lemma_cursor_here(&**k, own.fat(), own.bits@, s, cur_cluster, cur_offset as int, _i as int, q);
                lemma_block(&**k, own.bits@, s, _i as int);
            }
            let physical_bid = (cur_cluster.physical_cluster_start_offset(Tracked(k))? + cur_offset) / BLOCK_SIZE; // FIX 1: was cluster_id * cluster_size
            dev.read_block(physical_bid, &mut bio_segment, Tracked(data))?;
            let ghost w0 = writer@;
            writer.copy_from_block_limited(&bio_segment, min(BLOCK_SIZE, read_off + read_len - _i * BLOCK_SIZE))?; // FIX 3: whole block
            proof {
                let e2 = if (_i + 1) * 4096 < end { (_i + 1) * 4096 } else { end };
                let n = e2 - _i * 4096;
                assert forall|x: int| 0 <= x < n implies #[trigger] bio_segment@[x] == cont[_i * 4096 + x] by {
                    assert(phys(k.super_block, s, _i * 4096 + x) == physical_bid * 4096 + x);
                }
                assert(w0 + bio_segment@.take(n) =~= cont.subrange(read_off as int, e2));
            }

            cur_offset += BLOCK_SIZE;
        }
        assert(writer@ =~= slice(cont, offset as int, avail));
        Ok(read_len)
    }

    /// FIX 5, new: fills the bytes from..to of the file with zeros on the device.
    fn zero_range(&self, from: usize, to: usize, dev: &BlockDevice,
        Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&FatOwn>, Tracked(data): Tracked<&mut DataOwn>, Ghost(s): Ghost<Seq<u32>>) -> (r: Result<()>)
        requires
            geo(**k, *dev, *old(data)), own.wf(**k), self.wf(**k, *own, s), from < to, to % 4096 == 0, to <= s.len() * k.super_block.cluster_size,
        ensures
            geo(**k, *dev, *final(data)), foreign_kept(k.super_block, old(data).bytes(), final(data).bytes(), s),
            r is Ok ==> forall|p: int| 0 <= p < s.len() * k.super_block.cluster_size ==> #[trigger] final(data).bytes()[phys(k.super_block, s, p)]
                == (if from <= p < to { 0u8 } else { old(data).bytes()[phys(k.super_block, s, p)] }),
    {
        let start = from - from % BLOCK_SIZE;
        proof { lemma_cursor_start(&**k, own.fat(), own.bits@, s, self.start_chain, start as int); }
        let start_pos = self.start_chain.walk_to_cluster_at_offset(start, Tracked(k), Tracked(own))?;
        let cluster_size = self.start_chain.cluster_size(Tracked(k));
        let mut cur_cluster = start_pos.0;
        let mut cur_offset = start_pos.1;
        let ghost mut q = start as int / cluster_size as int;
        let ghost d0 = data.bytes();
        for _i in start / BLOCK_SIZE..to / BLOCK_SIZE
            invariant
                geo(**k, *dev, *data), own.wf(**k), self.wf(**k, *own, s), cluster_size == k.super_block.cluster_size,
                start == from - from % 4096, start <= _i * 4096 <= to, to % 4096 == 0, to <= s.len() * cluster_size, from < to,
                d0 == old(data).bytes(), foreign_kept(k.super_block, d0, data.bytes(), s),
                cursor(**k, own.fat(), s, cur_cluster, cur_offset as int, _i as int, q),
                forall|p: int| 0 <= p < s.len() * cluster_size ==> #[trigger] data.bytes()[phys(k.super_block, s, p)]
                    == (if from <= p < _i * 4096 { 0u8 } else { d0[phys(k.super_block, s, p)] }),
        {
            if cur_offset >= cluster_size {
                proof { lemma_cursor_next(&**k, own.fat(), own.bits@, s, cur_cluster, _i as int, q); }
                cur_cluster = cur_cluster.walk(1, Tracked(k), Tracked(own))?;
                cur_offset %= BLOCK_SIZE;
                proof { q = q + 1; }
            }
            proof {
                lemma_cursor_here(&**k, own.fat(), own.bits@, s, cur_cluster, cur_offset as int, _i as int, q);
                lemma_block(&**k, own.bits@, s, _i as int);
            }
            let bid = (cur_cluster.physical_cluster_start_offset(Tracked(k))? + cur_offset) / BLOCK_SIZE;
            let ghost d1 = data.bytes();
            let mut buf = [0u8; BLOCK_SIZE];
            if _i * BLOCK_SIZE < from {
                dev.read_block(bid, &mut buf, Tracked(&*data))?;
                let ghost b0 = buf@;
                for x in from - _i * BLOCK_SIZE..BLOCK_SIZE
                    invariant
                        _i * 4096 < from < _i * 4096 + 4096, buf@.len() == 4096, b0.len() == 4096,
                        forall|y: int| 0 <= y < 4096 ==> #[trigger] buf@[y] == (if from - _i * 4096 <= y < x { 0u8 } else { b0[y] }),
                { buf[x] = 0; }
            }
            let r = dev.write_block(bid, &buf, Tracked(&mut *data));
            proof {
                lemma_block_frame(&**k, own.bits@, s, d1, data.bytes(), _i as int);
                if r is Ok {
                    assert forall|p: int| 0 <= p < s.len() * cluster_size implies #[trigger] data.bytes()[phys(k.super_block, s, p)]
                        == (if from <= p < (_i + 1) * 4096 { 0u8 } else { d0[phys(k.super_block, s, p)] }) by {
                        if _i * 4096 <= p < _i * 4096 + 4096 {
                            let y = p - _i * 4096;
                            assert(phys(k.super_block, s, _i * 4096 + y) == bid * 4096 + y);
                            assert(d1[phys(k.super_block, s, p)] == d0[phys(k.super_block, s, p)] || from <= p);
                            assert(data.bytes()[bid * 4096 + y] == buf@[y]);
                        }
                    }
                }
            }
            r?;

            cur_offset += BLOCK_SIZE;
        }
        Ok(())
    }

    pub fn write_direct_at(&mut self, offset: usize, reader: &mut VmReader, dev: &BlockDevice,
        Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&mut FatOwn>, Tracked(data): Tracked<&mut DataOwn>, Ghost(s): Ghost<Seq<u32>>) -> (r: Result<usize>)
        requires
            geo(**k, *dev, *old(data)), old(own).wf(**k), old(self).wf(**k, *old(own), s), offset % 4096 == 0,
            old(reader)@.len() % 4096 == 0, old(reader)@.len() > 0, offset + old(reader)@.len() <= i64::MAX,
        ensures
            geo(**k, *dev, *final(data)), final(own).wf(**k), final(self).page_cache == old(self).page_cache,
            r is Ok ==> r->Ok_0 == old(reader)@.len(),
            exists|s2: Seq<u32>| #[trigger] safe(*final(self), **k, *old(own), *final(own), old(data).bytes(), final(data).bytes(), s, s2)
                && (r is Ok ==> content(k.super_block, final(data).bytes(), s2, final(self).size as int)
                    == splice(content(k.super_block, old(data).bytes(), s, old(self).size as int), offset as int, old(reader)@)),
            dev.healthy() && k.meta_cache.healthy() && old(self).page_cache.healthy() && old(reader).mapped()
                && offset + old(reader)@.len() <= old(self).size ==> r is Ok,
    {
        let ghost d = reader@;
        let ghost sb = k.super_block;
        let ghost d0 = data.bytes();
        let ghost mut s2 = s;
        proof {
            assert(s.take(s.len() as int) =~= s);
            assert(safe(*self, **k, *old(own), *own, d0, data.bytes(), s, s));
        }
        let write_len = reader.remain();
        if self.is_directory {
            return Err(errno!(EISDIR));
        }
        if write_len == 0 {
            return Ok(0);
        }
        if !is_block_aligned(offset) || !is_block_aligned(write_len) {
            return Err(errno!(EINVAL, "not block-aligned"));
        }
        let file_size = self.size;
        let file_allocated_size = self.size_allocated;
        let end_offset = offset + write_len;

        let start = min(offset, file_size);
        let end = min(end_offset, file_size);

        self.page_cache.invalidate_range(start..end)?;

        if end_offset > file_size {
            if end_offset > file_allocated_size {
                let r = self.resize(end_offset, Tracked(k), Tracked(own), Ghost(s));
                proof {
                    s2 = choose|s2: Seq<u32>| #[trigger] grown(**k, *old(own), *own, s, s2) && self.wf(**k, *own, s2);
                    assert(safe(*self, **k, *old(own), *own, d0, data.bytes(), s, s2));
                }
                r?;
            }
            self.page_cache.resize(end_offset, file_size)?;
        }
        let new_size = max(file_size, end_offset);
        proof {
            lemma_ceil(self.size_allocated as int, sb.cluster_size as int);
            lemma_ceil(old(self).size_allocated as int, sb.cluster_size as int);
        }
        if file_size < offset { // FIX 5: the gap behind the old end showed the old contents of the clusters
            let r = self.zero_range(file_size, offset, dev, Tracked(k), Tracked(&*own), Tracked(&mut *data), Ghost(s2));
            proof { assert(safe(*self, **k, *old(own), *own, d0, data.bytes(), s, s2)); }
            r?;
        }
        let ghost d1 = data.bytes();

        let mut bio_segment = [0u8; BLOCK_SIZE];
        proof { lemma_cursor_start(&**k, own.fat(), own.bits@, s2, self.start_chain, offset as int); }
        let start_pos = self.start_chain.walk_to_cluster_at_offset(offset, Tracked(k), Tracked(&*own))?;
        let cluster_size = self.start_chain.cluster_size(Tracked(k));
        let mut cur_cluster = start_pos.0;
        let mut cur_offset = start_pos.1;
        let ghost mut q = offset as int / cluster_size as int;
        for _i in offset / BLOCK_SIZE..end_offset / BLOCK_SIZE
            invariant
                geo(**k, *dev, *data), own.wf(**k), self.wf(**k, *own, s2), cluster_size == sb.cluster_size, sb == k.super_block,
                self.page_cache == old(self).page_cache, self.size == old(self).size,
                offset % 4096 == 0, end_offset % 4096 == 0, end_offset == offset + d.len(), d.len() == write_len, end_offset <= s2.len() * cluster_size,
                offset <= _i * 4096 <= end_offset, d == old(reader)@, d0 == old(data).bytes(),
                reader@ == d.skip(_i * 4096 - offset), reader.mapped() == old(reader).mapped(),
                safe(*self, **k, *old(own), *own, d0, data.bytes(), s, s2),
                cursor(**k, own.fat(), s2, cur_cluster, cur_offset as int, _i as int, q),
                forall|p: int| 0 <= p < s2.len() * cluster_size ==> #[trigger] data.bytes()[phys(sb, s2, p)]
                    == (if offset <= p < _i * 4096 { d[p - offset] } else { d1[phys(sb, s2, p)] }),
        {
            if cur_offset >= cluster_size { // FIX 2: moved here from the end of the body
                proof { lemma_cursor_next(&**k, own.fat(), own.bits@, s2, cur_cluster, _i as int, q); }
                cur_cluster = cur_cluster.walk(1, Tracked(k), Tracked(&*own))?;
                cur_offset %= BLOCK_SIZE;
                proof { q = q + 1; }
            }
            proof {
                lemma_cursor_here(&**k, own.fat(), own.bits@, s2, cur_cluster, cur_offset as int, _i as int, q);
                lemma_block(&**k, own.bits@, s2, _i as int);
            }
            reader.copy_to_block(&mut bio_segment)?;
            let physical_bid = (cur_cluster.physical_cluster_start_offset(Tracked(k))? + cur_offset) / BLOCK_SIZE; // FIX 1: was cluster_id * cluster_size
            let ghost dd = data.bytes();
            let r = dev.write_block(physical_bid, &bio_segment, Tracked(&mut *data));
            proof {
                lemma_block_frame(&**k, own.bits@, s2, dd, data.bytes(), _i as int);
                assert(safe(*self, **k, *old(own), *own, d0, data.bytes(), s, s2));
                if r is Ok {
                    assert forall|p: int| 0 <= p < s2.len() * cluster_size implies #[trigger] data.bytes()[phys(sb, s2, p)]
                        == (if offset <= p < (_i + 1) * 4096 { d[p - offset] } else { d1[phys(sb, s2, p)] }) by {
                        if _i * 4096 <= p < _i * 4096 + 4096 {
                            let y = p - _i * 4096;
                            assert(phys(sb, s2, _i * 4096 + y) == physical_bid * 4096 + y);
                            assert(data.bytes()[physical_bid * 4096 + y] == bio_segment@[y]);
                        }
                    }
                    assert(reader@ =~= d.skip((_i + 1) * 4096 - offset));
                }
            }
            r?;

            cur_offset += BLOCK_SIZE;
        }

        self.size = new_size;
        proof {
            assert(safe(*self, **k, *old(own), *own, d0, data.bytes(), s, s2));
            let c0 = content(sb, d0, s, old(self).size as int);
            let c1 = content(sb, data.bytes(), s2, self.size as int);
            assert forall|p: int| 0 <= p < self.size implies #[trigger] c1[p] == splice(c0, offset as int, d)[p] by {
                assert(data.bytes()[phys(sb, s2, p)] == (if offset <= p < end_offset { d[p - offset] } else { d1[phys(sb, s2, p)] }));
                if p < old(self).size {
                    lemma_index(p, s.len() as int, sb.cluster_size as int);
                    assert(s2.take(s.len() as int)[p / sb.cluster_size as int] == s2[p / sb.cluster_size as int]);
                    assert(phys(sb, s2, p) == phys(sb, s, p));
                }
            }
            assert(c1 =~= splice(c0, offset as int, d));
        }
        self.page_cache.evict_range(start..end_offset)?;
        Ok(write_len)
    }
}

proof fn lemma_no_next(fs: &ExfatFs, fat: FatMap, bits: Seq<bool>, s: Seq<u32>, c: ExfatChain)
    requires c.repr(fat, s), owned(bits, s), fs.wf(), bits.len() + 2 == fs.super_block.num_clusters, s.len() > 0, !c.contiguous(), ended(fat, s),
    ensures nth(*fs, fat, c.current, s.len()) is None,
{ c.lemma_repr_at(fs, fat, bits, s, s.len() - 1); }
fn defect4(c: &ExfatChain, size: usize, Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&FatOwn>, Ghost(s): Ghost<Seq<u32>>) -> (r: Result<ExfatChainPosition>)
    requires c.wf(**k), own.wf(**k), c.repr(own.fat(), s), owned(own.bits@, s), !c.contiguous(), ended(own.fat(), s), s.len() > 0,
        size == s.len() * k.super_block.cluster_size,
    ensures r is Err,
{
    proof { lemma_no_next(&**k, own.fat(), own.bits@, s, *c); lemma_div_unique(size as int, k.super_block.cluster_size as int, s.len() as int, 0); }
    c.walk_to_cluster_at_offset(size, Tracked(k), Tracked(own))
}
fn defect2(last: &ExfatChain, Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&FatOwn>, Ghost(s): Ghost<Seq<u32>>) -> (r: Result<ExfatChain>)
    requires last.wf(**k), own.wf(**k), last.repr(own.fat(), s), owned(own.bits@, s), !last.contiguous(), ended(own.fat(), s), s.len() == 1,
    ensures r is Err,
{
    proof { lemma_no_next(&**k, own.fat(), own.bits@, s, *last); }
    last.walk(1, Tracked(k), Tracked(own))
}
// ===== Volume.wf is satisfiable and the calls compose =====
/// Builds a volume with two empty files over a device and page caches that are given; their contents are arbitrary.
fn make_volume(dev: BlockDevice, data: Tracked<DataOwn>, pc0: FileCache, pc1: FileCache, bitmap: ExfatBitmap, super_block: ExfatSuperBlock) -> (r: Volume)
    requires
        super_block.mount_ok(), super_block.cluster_size == 4096, super_block.sector_size == 512, super_block.fat1_start_sector == 128,
        super_block.data_start_sector == 256, super_block.num_clusters == 102, bitmap.wf(), bitmap.num_clusters == 102,
        data@.id() == dev.id(), data@.start() == 256 * 512, data@.end() == 256 * 512 + 100 * 4096,
    ensures r.wf(), r.files().len() == 2, r.files()[0].len() == 0, r.files()[1].len() == 0,
{
    let (fs, own) = make_fs(super_block, bitmap, 102 * 4096);
    let fs = Arc::new(fs);
    let c0 = ExfatChain { current: 0, num_clusters: 0, flags: FatChainFlags::ALLOC_POSSIBLE, fs: downgrade(&fs) };
    let c1 = ExfatChain { current: 0, num_clusters: 0, flags: FatChainFlags::ALLOC_POSSIBLE, fs: downgrade(&fs) };
    let mut inodes: Vec<ExfatInode> = Vec::new();
    inodes.push(ExfatInode { is_directory: false, start_chain: c0, size: 0, size_allocated: 0, page_cache: pc0 });
    inodes.push(ExfatInode { is_directory: false, start_chain: c1, size: 0, size_allocated: 0, page_cache: pc1 });
    let ghost e: Seq<u32> = seq![];
    let ghost ch = seq![e, e];
    let chains = Ghost(ch);
    let v = Volume { fs, dev, inodes, own, data, chains };
    assert(ceil(0, 4096) == 0) by (compute);
    v
}
/// An application: two files are written, one behind its end; both keep what was written to them.
fn sat_volume(dev: BlockDevice, data: Tracked<DataOwn>, pc0: FileCache, pc1: FileCache, bitmap: ExfatBitmap, sb: ExfatSuperBlock,
    r0: &mut VmReader, r1: &mut VmReader, w: &mut VmWriter)
    requires
        sb.mount_ok(), sb.cluster_size == 4096, sb.sector_size == 512, sb.fat1_start_sector == 128,
        sb.data_start_sector == 256, sb.num_clusters == 102, bitmap.wf(), bitmap.num_clusters == 102,
        data@.id() == dev.id(), data@.start() == 256 * 512, data@.end() == 256 * 512 + 100 * 4096,
        old(r0)@.len() == 8192, old(r1)@.len() == 4096, old(w).spec_avail() == 4096, old(w)@.len() == 0,
{
    let mut v = make_volume(dev, data, pc0, pc1, bitmap, sb);
    let ghost d0 = r0@;
    if pwrite(&mut v, 0, 0, r0).is_err() { return; }
    assert(v.files()[0] =~= d0);
    if save_and_load(&mut v, 1, 4096, r1, w).is_err() { return; }
    assert(w@ == old(r1)@ && v.wf() && v.files()[0] == d0);
}

} // verus!
