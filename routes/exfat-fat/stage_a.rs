// SPDX-License-Identifier: MPL-2.0
// Panic freedom and termination of the exFAT FAT code on arbitrary disks (asterinas 2912c5390), stages A and B
// for the walk and the first half of stage D for allocation and truncation, with fixes F1..F15.
// No ownership tokens: the cache lock has a trivial invariant and every read returns arbitrary bytes, so
// the result holds for any disk contents and any concurrent readers and writers.
#![feature(allocator_api)]
#![allow(unused_imports, dead_code, unused_variables)]
use std::sync::{Arc, Weak};
use vstd::prelude::*;
use vstd::rwlock::*;
use vstd::std_specs::convert::FromSpecImpl;

macro_rules! errno { ($e:ident $(, $m:expr)?) => { Error::$e } }

verus! {

global size_of usize == 8;

broadcast use vstd::layout::group_layout_axioms;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Error { EIO, EINVAL, ENOSPC }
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

impl PageCache {
    /// Any bytes, or an error.
    #[verifier::external_body]
    pub fn read_bytes(&self, offset: usize, buf: &mut [u8; FAT_ENTRY_SIZE]) -> (r: Result<()>) { unimplemented!() }
    #[verifier::external_body]
    pub fn write_bytes(&self, offset: usize, buf: &[u8; FAT_ENTRY_SIZE]) -> (r: Result<()>) { unimplemented!() }
    #[verifier::external_body]
    pub fn flush_range(&self, range: std::ops::Range<usize>) -> (r: Result<()>) { unimplemented!() }
}

#[verifier::external_body]
pub struct LruCache { m: std::collections::HashMap<u32, u32> }

impl LruCache {
    #[verifier::external_body]
    pub fn get(&mut self, k: &u32) -> (r: Option<&u32>) { unimplemented!() }
    #[verifier::external_body]
    pub fn put(&mut self, k: u32, v: u32) { unimplemented!() }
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

pub struct AnyCache;
impl RwLockPredicate<LruCache> for AnyCache {
    open spec fn inv(self, v: LruCache) -> bool { true }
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
        &&& 512 <= self.sector_size <= 4096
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
        assert(9 <= b <= 12 ==> 512 <= 1u32 << b <= 4096) by (bit_vector);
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
    pub fat_cache: RwLock<LruCache, AnyCache>,
    pub bitmap: RwLock<ExfatBitmap, BitmapPred>,
    pub meta_cache: PageCache,
}

impl ExfatFs {
    pub open spec fn wf(self) -> bool {
        self.super_block.mount_ok() && self.bitmap.pred().num == self.super_block.num_clusters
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

    fn sync_meta_at(&self, range: std::ops::Range<usize>) -> Result<()> {
        self.meta_cache.flush_range(range)?;
        Ok(())
    }
    fn write_meta_at(&self, offset: usize, buf: &[u8; FAT_ENTRY_SIZE]) -> Result<()> {
        self.meta_cache.write_bytes(offset, buf)?;
        Ok(())
    }
    fn read_meta_at(&self, offset: usize, buf: &mut [u8; FAT_ENTRY_SIZE]) -> Result<()> {
        self.meta_cache.read_bytes(offset, buf)?;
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

    pub fn read_next_fat(&self, cluster: ClusterID) -> (r: Result<FatValue>)
        requires self.wf(),
    {
        {
            let (mut cache_inner, guard) = self.fat_cache.acquire_write();

            let cache = cache_inner.get(&cluster);
            if let Some(value) = cache {
                let value = *value;
                guard.release_write(cache_inner);
                return Ok(FatValue::from(value));
            }
            guard.release_write(cache_inner);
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
        self.read_meta_at(position as usize, &mut buf)?;

        let value = u32::from_le_bytes(buf);
        let (mut cache_inner, guard) = self.fat_cache.acquire_write();
        cache_inner.put(cluster, value);
        guard.release_write(cache_inner);

        Ok(FatValue::from(value))
    }

    pub fn write_next_fat(&self, cluster: ClusterID, value: FatValue, sync: bool) -> (r: Result<()>)
        requires self.wf(),
    {
        let sb: ExfatSuperBlock = self.super_block();
        let sector_size = sb.sector_size;
        if !self.is_valid_cluster(cluster) { // F3
            return Err(errno!(EIO, "invalid access to FAT"));
        }
        let raw_value: u32 = value.into();

        proof { self.lemma_position(cluster as int); }
        let position =
            sb.fat1_start_sector * sector_size as u64 + (cluster as u64) * FAT_ENTRY_SIZE as u64;
        assert(self.in_fat(cluster as int, position as int)); // P2: the write stays inside the FAT

        self.write_meta_at(position as usize, &raw_value.to_le_bytes())?;
        if sync {
            self.sync_meta_at(position as usize..position as usize + FAT_ENTRY_SIZE)?;
        }

        if sb.fat1_start_sector != sb.fat2_start_sector {
            let mirror_position = sb.fat2_start_sector * sector_size as u64
                + (cluster as u64) * FAT_ENTRY_SIZE as u64;
            assert(self.in_mirror(mirror_position as int)); // P3: the mirror write stays out of the data area
            self.write_meta_at(mirror_position as usize, &raw_value.to_le_bytes())?;
            if sync {
                self.sync_meta_at(
                    mirror_position as usize..mirror_position as usize + FAT_ENTRY_SIZE,
                )?;
            }
        }

        let (mut cache_inner, guard) = self.fat_cache.acquire_write();
        cache_inner.put(cluster, raw_value);
        guard.release_write(cache_inner);

        Ok(())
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

pub struct ExfatChain {
    pub current: ClusterID,
    pub num_clusters: u32,
    pub flags: FatChainFlags,
    pub fs: Weak<ExfatFs>,
}

pub type ExfatChainPosition = (ExfatChain, usize);

impl ExfatChain {
    pub open spec fn contiguous(self) -> bool { self.flags.has(FatChainFlags { bits: 3 }) }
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
    ) -> (r: Result<Self>)
        requires target(fs) == **k, k.wf(),
        ensures r is Ok ==> r->Ok_0.wf(**k) && r->Ok_0.current == current && r->Ok_0.flags == flags,
            r is Ok && num_clusters is Some ==> r->Ok_0.num_clusters == num_clusters->0,
    {
        let mut chain = Self { current, num_clusters: 0, flags, fs };

        let clusters = {
            if let Some(clu) = num_clusters {
                clu
            } else {
                chain.count_clusters(Tracked(k))?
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

    pub fn walk_to_cluster_at_offset(&self, offset: usize, Tracked(k): Tracked<&Arc<ExfatFs>>) -> (r: Result<ExfatChainPosition>)
        requires self.wf(**k),
        ensures
            r is Ok ==> r->Ok_0.0.wf(**k) && offset / k.super_block.cluster_size as usize <= self.num_clusters
                && r->Ok_0.0.num_clusters == self.num_clusters - offset / k.super_block.cluster_size as usize,
    {
        let cluster_size = self.fs(Tracked(k)).cluster_size();
        let steps = offset / cluster_size;
        if steps > self.num_clusters as usize { // F8: `steps as u32` truncated
            return Err(errno!(EINVAL, "invalid walking steps for FAT chain"));
        }
        let result_chain = self.walk(steps as u32, Tracked(k))?;
        let result_offset = offset % cluster_size;
        Ok((result_chain, result_offset))
    }

    fn count_clusters(&self, Tracked(k): Tracked<&Arc<ExfatFs>>) -> (r: Result<u32>)
        requires target(self.fs) == **k, k.wf(),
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
                invariant target(self.fs) == **k, k.wf(), 1 <= cnt <= k.super_block.num_clusters,
                decreases k.super_block.num_clusters - cnt,
            {
                let fat = self.fs(Tracked(k)).read_next_fat(cluster)?;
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

    pub fn walk(&self, steps: u32, Tracked(k): Tracked<&Arc<ExfatFs>>) -> (r: Result<ExfatChain>)
        requires self.wf(**k),
        ensures
            r is Ok ==> r->Ok_0.wf(**k) && steps <= self.num_clusters
                && r->Ok_0.num_clusters == self.num_clusters - steps && r->Ok_0.flags == self.flags
                && (self.contiguous() ==> r->Ok_0.current == self.current + steps),
    {
        if steps > self.num_clusters {
            return Err(errno!(EINVAL, "invalid walking steps for FAT chain"));
        }

        let mut result_cluster = self.current;
        if !self.fat_in_use() {
            result_cluster = (result_cluster + steps) as ClusterID;
        } else {
            for _i in 0..steps
                invariant self.wf(**k),
            {
                let fat = self.fs(Tracked(k)).read_next_fat(result_cluster)?;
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
        )
    }
}

pub open spec fn used(bits: Seq<bool>, c: int) -> bool { bits[c - 2] }
/// Bits of the clusters `a..b` replaced by `v`.
pub open spec fn set_bits(bits: Seq<bool>, a: int, b: int, v: bool) -> Seq<bool> {
    Seq::new(bits.len(), |i: int| if a <= i + 2 < b { v } else { bits[i] })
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


// ===== Stage D, panic freedom and termination on arbitrary disks =====
pub struct BitmapPred { pub num: u32 }
impl RwLockPredicate<ExfatBitmap> for BitmapPred {
    open spec fn inv(self, v: ExfatBitmap) -> bool { v.wf() && v.num_clusters == self.num }
}

impl ExfatChain {
    pub open spec fn env(self, fs: ExfatFs, bm: ExfatBitmap) -> bool {
        self.wf(fs) && bm.wf() && bm.num_clusters == fs.super_block.num_clusters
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
    ) -> (r: Result<ClusterID>)
        requires
            old(self).env(**k, *old(bitmap)), old(self).num_clusters == 0,
            0 < num_to_be_allocated <= old(bitmap).num_free_cluster,
        ensures
            final(self).env(**k, *final(bitmap)), final(self).num_clusters == 0,
            r is Ok && final(self).contiguous() ==> 2 <= final(self).current && final(self).current + num_to_be_allocated <= k.super_block.num_clusters,
    {
        proof { lemma_count_le(bitmap.bits@); }
        // Search for a continuous chunk big enough
        let search_result =
            bitmap.find_next_unused_cluster_range(EXFAT_FIRST_CLUSTER, num_to_be_allocated);

        if let Ok(clusters) = search_result {
            bitmap.set_range_used(clusters.start..clusters.end, sync_bitmap)?;
            self.current = clusters.start;
            self.flags = FatChainFlags::FAT_CHAIN_NOT_IN_USE;
            Ok(clusters.start)
        } else {
            let allocated_start_cluster =
                self.alloc_cluster_fat(num_to_be_allocated, sync_bitmap, bitmap, Tracked(k))?;
            self.current = allocated_start_cluster;
            self.flags = FatChainFlags::ALLOC_POSSIBLE;
            assert(1u8 & 3u8 != 3u8) by (bit_vector);
            Ok(allocated_start_cluster)
        }
    }

    fn alloc_cluster_fat(
        &mut self,
        num_to_be_allocated: u32,
        sync: bool,
        bitmap: &mut ExfatBitmap,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
    ) -> (r: Result<ClusterID>)
        requires old(self).env(**k, *old(bitmap)),
        ensures *final(self) == *old(self), final(self).env(**k, *final(bitmap)),
    {
        let fs = self.fs(Tracked(k));
        let mut alloc_start_cluster = 0;
        let mut prev_cluster = 0;
        let mut cur_cluster = EXFAT_FIRST_CLUSTER;
        for i in 0..num_to_be_allocated
            invariant *fs == **k, *self == *old(self), self.env(**k, *bitmap), 2 <= cur_cluster < u32::MAX,
        {
            cur_cluster = bitmap.find_next_unused_cluster(cur_cluster)?;
            bitmap.set_used(cur_cluster, sync)?;

            if i == 0 {
                alloc_start_cluster = cur_cluster;
            } else {
                fs.write_next_fat(prev_cluster, FatValue::Next(cur_cluster), sync)?;
            }

            prev_cluster = cur_cluster;
        }
        fs.write_next_fat(prev_cluster, FatValue::EndOfChain, sync)?;
        Ok(alloc_start_cluster)
    }

    fn remove_cluster_fat(
        &mut self,
        start_physical_cluster: ClusterID,
        drop_num: u32,
        sync_bitmap: bool,
        bitmap: &mut ExfatBitmap,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
    ) -> (r: Result<()>)
        requires old(self).env(**k, *old(bitmap)),
        ensures *final(self) == *old(self), final(self).env(**k, *final(bitmap)),
    {
        let fs = self.fs(Tracked(k));

        let mut cur_cluster = start_physical_cluster;
        for i in 0..drop_num
            invariant *fs == **k, *self == *old(self), self.env(**k, *bitmap),
        {
            if !fs.is_valid_cluster(cur_cluster) { // F15
                return Err(errno!(EIO, "invalid cluster in chain"));
            }
            bitmap.set_unused(cur_cluster, sync_bitmap)?;
            match fs.read_next_fat(cur_cluster)? {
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

        Ok(())
    }

    fn extend_clusters_locked(
        &mut self,
        num_to_be_allocated: u32,
        sync: bool,
        bitmap: &mut ExfatBitmap,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
    ) -> (r: Result<ClusterID>)
        requires
            old(self).env(**k, *old(bitmap)), num_to_be_allocated > 0,
            old(self).num_clusters + num_to_be_allocated <= u32::MAX,
        ensures final(self).env(**k, *final(bitmap)),
    {
        let fs = self.fs(Tracked(k));

        if num_to_be_allocated > bitmap.num_free_clusters() {
            return Err(errno!(ENOSPC));
        }

        if self.num_clusters == 0 {
            let allocated =
                self.alloc_cluster_from_empty(num_to_be_allocated, bitmap, sync, Tracked(k))?;
            self.num_clusters += num_to_be_allocated;
            return Ok(allocated);
        }

        let start_cluster = self.cluster_id();
        let num_clusters = self.num_clusters;

        // Try to alloc contiguously otherwise break the chain.
        if !self.fat_in_use() {
            let current_end = start_cluster + num_clusters;
            let clusters = current_end..current_end.saturating_add(num_to_be_allocated); // F13
            if matches!(bitmap.is_cluster_range_unused(clusters.start..clusters.end), Ok(true)) { // F12
                bitmap.set_range_used(clusters, sync)?;
                self.num_clusters += num_to_be_allocated;
                return Ok(current_end); // F14
            } else {
                // Break the chain.
                for i in 0..num_clusters - 1
                    invariant
                        *fs == **k, *self == *old(self), self.env(**k, *bitmap), self.contiguous(),
                        start_cluster == self.current, num_clusters == self.num_clusters, num_clusters > 0,
                {
                    fs.write_next_fat(
                        start_cluster + i,
                        FatValue::Next(start_cluster + i + 1),
                        sync,
                    )?;
                }
                fs.write_next_fat(start_cluster + num_clusters - 1, FatValue::EndOfChain, sync)?;
                self.set_flags(FatChainFlags::ALLOC_POSSIBLE);
                assert(1u8 & 3u8 != 3u8) by (bit_vector);
            }
        }

        // Allocate remaining clusters the tail.
        let allocated_start_cluster =
            self.alloc_cluster_fat(num_to_be_allocated, sync, bitmap, Tracked(k))?;

        // Insert allocated clusters to the tail.
        let tail_cluster = self.walk(num_clusters - 1, Tracked(k))?.cluster_id();
        fs.write_next_fat(tail_cluster, FatValue::Next(allocated_start_cluster), sync)?;

        self.num_clusters += num_to_be_allocated;

        Ok(allocated_start_cluster)
    }

    pub fn extend_clusters(&mut self, num_to_be_allocated: u32, sync: bool, Tracked(k): Tracked<&Arc<ExfatFs>>) -> (r: Result<ClusterID>)
        requires old(self).wf(**k), num_to_be_allocated > 0, old(self).num_clusters + num_to_be_allocated <= u32::MAX,
        ensures final(self).wf(**k),
    {
        let fs = self.fs(Tracked(k));

        let (mut bitmap, guard) = fs.bitmap.acquire_write();
        let r = self.extend_clusters_locked(num_to_be_allocated, sync, &mut bitmap, Tracked(k));
        guard.release_write(bitmap);
        r
    }

    fn remove_clusters_locked(
        &mut self,
        trunc_start_cluster: ClusterID,
        drop_num: u32,
        sync: bool,
        bitmap: &mut ExfatBitmap,
        Tracked(k): Tracked<&Arc<ExfatFs>>,
    ) -> (r: Result<()>)
        requires
            old(self).env(**k, *old(bitmap)), drop_num <= old(self).num_clusters,
            old(self).contiguous() ==> trunc_start_cluster == old(self).current + old(self).num_clusters - drop_num,
        ensures final(self).env(**k, *final(bitmap)),
    {
        let num_clusters = self.num_clusters;
        if !self.fat_in_use() {
            bitmap.set_range_unused(trunc_start_cluster..trunc_start_cluster + drop_num, sync)?;
        } else {
            self.remove_cluster_fat(trunc_start_cluster, drop_num, sync, bitmap, Tracked(k))?;
            if drop_num != num_clusters {
                let tail_cluster = self.walk(num_clusters - drop_num - 1, Tracked(k))?.cluster_id();
                self.fs(Tracked(k))
                    .write_next_fat(tail_cluster, FatValue::EndOfChain, sync)?;
            }
        }

        self.num_clusters -= drop_num;

        Ok(())
    }

    pub fn remove_clusters_from_tail(&mut self, drop_num: u32, sync: bool, Tracked(k): Tracked<&Arc<ExfatFs>>) -> (r: Result<()>)
        requires old(self).wf(**k),
        ensures final(self).wf(**k),
    {
        let fs = self.fs(Tracked(k));

        let num_clusters = self.num_clusters;
        if drop_num > num_clusters {
            return Err(errno!(EINVAL, "invalid free_num"));
        }

        let trunc_start_cluster = self.walk(num_clusters - drop_num, Tracked(k))?.cluster_id();

        let (mut bitmap, guard) = fs.bitmap.acquire_write();
        let r = self.remove_clusters_locked(trunc_start_cluster, drop_num, sync, &mut bitmap, Tracked(k));
        guard.release_write(bitmap);
        r
    }
}

// ===== the preconditions are satisfiable, and an exec Arc can serve as the keep-alive witness =====
fn sat(meta_cache: PageCache, lru: LruCache, bm: ExfatBitmap)
    requires bm.wf(),
{
    let boot = ExfatBootSector { fat_offset: 128, fat_length: 128, cluster_offset: 256, cluster_count: 100,
        root_cluster: 5, sector_size_bits: 9, sector_per_cluster_bits: 3, num_fats: 1 };
    if let Ok(super_block) = read_super_block(boot) {
        let num = bm.num_clusters;
        if num != super_block.num_clusters { return; }
        let fs = Arc::new(ExfatFs { super_block, fat_cache: RwLock::new(lru, Ghost(AnyCache)),
            bitmap: RwLock::new(bm, Ghost(BitmapPred { num })), meta_cache });
        let w = downgrade(&fs);
        let c = ExfatChain::new(w, super_block.root_dir, None, FatChainFlags::ALLOC_POSSIBLE, Tracked(&fs));
        if let Ok(mut c) = c {
            let _ = c.walk(1, Tracked(&fs));
            if c.num_clusters > 100 { return; }
            if c.extend_clusters(3, false, Tracked(&fs)).is_err() { return; }
            let _ = c.remove_clusters_from_tail(2, false, Tracked(&fs));
        }
    }
}

#[verifier::external_body]
pub fn downgrade(a: &Arc<ExfatFs>) -> (r: Weak<ExfatFs>)
    ensures target(r) == **a,
{ Arc::downgrade(a) }

} // verus!
