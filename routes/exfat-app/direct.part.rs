
// ===== inode.rs, direct I/O (asterinas 2912c5390) =====
// Everything above is the finished FAT proof (routes/exfat-fat/fat.rs). This part is new and has no contracts yet.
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

// ----- code under test -----
// Extraction: the RwMutex around the inode is dropped (`&mut self`), time stamps are dropped, one bio per block is a
// call of read_block / write_block, `for _ in Bid::from_offset(a)..Bid::from_offset(b)` is a range of block numbers.
fn is_block_aligned(off: usize) -> bool { off % BLOCK_SIZE == 0 }
fn min(a: usize, b: usize) -> usize { if a < b { a } else { b } }
fn max(a: usize, b: usize) -> usize { if a < b { b } else { a } }
fn align_down(x: usize, a: usize) -> usize { x / a * a }
fn align_up(x: usize, a: usize) -> usize { (x + (a - 1)) / a * a }

pub struct ExfatInode {
    pub is_directory: bool,
    pub start_chain: ExfatChain,
    /// Valid size of the file.
    pub size: usize,
    pub size_allocated: usize,
    pub page_cache: FileCache,
}

impl ExfatInode {
    fn resize(&mut self, new_size: usize, Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&mut FatOwn>, Ghost(s): Ghost<Seq<u32>>) -> Result<()> {
        let cluster_size = self.start_chain.cluster_size(Tracked(k));
        let num_clusters = self.start_chain.num_clusters;
        let new_num_clusters = (align_up(new_size, cluster_size) / cluster_size) as u32;
        if new_num_clusters > num_clusters {
            // New clusters should be allocated.
            self.start_chain.extend_clusters(new_num_clusters - num_clusters, false, Tracked(k), Tracked(own), Ghost(s))?;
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
        Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&FatOwn>, Tracked(data): Tracked<&DataOwn>) -> Result<usize>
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
            let start = align_down(min(file_size, offset), sector_size);
            let end = align_down(min(file_size, offset + writer.avail()), sector_size);
            (start, end - start)
        };

        self.page_cache.flush_range(read_off..read_off + read_len)?;

        let mut bio_segment = [0u8; BLOCK_SIZE];

        let start_pos = self.start_chain.walk_to_cluster_at_offset(read_off, Tracked(k), Tracked(own))?;
        let cluster_size = self.start_chain.cluster_size(Tracked(k));
        let mut cur_cluster = start_pos.0;
        let mut cur_offset = start_pos.1;
        for _i in read_off / BLOCK_SIZE..(read_off + read_len) / BLOCK_SIZE {
            let physical_bid = (cur_cluster.cluster_id() as usize * cluster_size + cur_offset) / BLOCK_SIZE;
            dev.read_block(physical_bid, &mut bio_segment, Tracked(data))?;
            writer.copy_from_block(&bio_segment)?;

            cur_offset += BLOCK_SIZE;
            if cur_offset >= cluster_size {
                cur_cluster = cur_cluster.walk(1, Tracked(k), Tracked(own))?;
                cur_offset %= BLOCK_SIZE;
            }
        }
        Ok(read_len)
    }

    pub fn write_direct_at(&mut self, offset: usize, reader: &mut VmReader, dev: &BlockDevice,
        Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&mut FatOwn>, Tracked(data): Tracked<&mut DataOwn>, Ghost(s): Ghost<Seq<u32>>) -> Result<usize>
    {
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
                self.resize(end_offset, Tracked(k), Tracked(own), Ghost(s))?;
            }
            self.page_cache.resize(end_offset, file_size)?;
        }
        let new_size = max(file_size, end_offset);

        let mut bio_segment = [0u8; BLOCK_SIZE];
        let start_pos = self.start_chain.walk_to_cluster_at_offset(offset, Tracked(k), Tracked(&*own))?;
        let cluster_size = self.start_chain.cluster_size(Tracked(k));
        let mut cur_cluster = start_pos.0;
        let mut cur_offset = start_pos.1;
        for _i in offset / BLOCK_SIZE..end_offset / BLOCK_SIZE {
            reader.copy_to_block(&mut bio_segment)?;
            let physical_bid = (cur_cluster.cluster_id() as usize * cluster_size + cur_offset) / BLOCK_SIZE;
            dev.write_block(physical_bid, &bio_segment, Tracked(data))?;

            cur_offset += BLOCK_SIZE;
            if cur_offset >= cluster_size {
                cur_cluster = cur_cluster.walk(1, Tracked(k), Tracked(&*own))?;
                cur_offset %= BLOCK_SIZE;
            }
        }

        self.size = new_size;
        self.page_cache.evict_range(start..end_offset)?;
        Ok(write_len)
    }
}

} // verus!
