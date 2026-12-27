// SPDX-License-Identifier: MPL-2.0
// Verus proof for ../bitmap.rs (exFAT free-cluster search, asterinas 2912c5390) as extracted, bug included: must be rejected.
// Bit i of the bitmap (LSB first) belongs to cluster i + 2; 1 means used.
use std::ops::Range;
use vstd::prelude::*;
use vstd::std_specs::bits::{axiom_u8_leading_zeros, axiom_u8_trailing_zeros};

fn main() {}

macro_rules! errno { ($($t:tt)*) => { () } }

verus! {

broadcast use vstd::layout::group_layout_axioms;

type BitStore = u8;
type ClusterID = u32;
type Result<T> = std::result::Result<T, ()>;
const BITS_PER_BYTE: usize = 8;
const EXFAT_RESERVED_CLUSTERS: u32 = 2;

pub struct ExfatBitmap { bytes: Vec<u8>, num_clusters: u32 }

// ===== spec =====
/// Bit `i` is set.
pub open spec fn used(b: Seq<u8>, i: int) -> bool { (b[i / 8] >> ((i % 8) as u8)) & 1u8 == 1u8 }

/// `n` clear bits start at `i`, all below `total`.
pub open spec fn fits(b: Seq<u8>, total: int, i: int, n: int) -> bool {
    i + n <= total && forall|k: int| i <= k < i + n ==> !#[trigger] used(b, k)
}

/// One of the 8 bits from `i` on is set, so no run longer than 8 starts at `i`.
pub open spec fn blocked(b: Seq<u8>, i: int) -> bool {
    exists|k: int| i <= k < i + 8 && #[trigger] used(b, k)
}

impl ExfatBitmap {
    /// Well-formed: every cluster has a bit.
    pub closed spec fn wf(self) -> bool {
        self.num_clusters >= 2 && self.num_clusters - 2 <= 8 * self.bytes@.len()
    }
    pub closed spec fn num(self) -> int { self.num_clusters as int }
    pub closed spec fn cluster_used(self, c: int) -> bool { used(self.bytes@, c - 2) }
    /// `s..s + n` lies in the valid clusters and all of it is free.
    pub open spec fn free_range(self, s: int, n: int) -> bool {
        2 <= s && s + n <= self.num() && forall|c: int| s <= c < s + n ==> !#[trigger] self.cluster_used(c)
    }
    /// Soundness, completeness, and first fit.
    pub open spec fn search_post(self, start: int, n: int, r: Result<Range<ClusterID>>) -> bool {
        match r {
            Ok(c) => {
                &&& c.end - c.start == n
                &&& start <= c.start
                &&& self.free_range(c.start as int, n)
                &&& forall|s: int| start <= s < c.start ==> !#[trigger] self.free_range(s, n)
            },
            // A start below 2 is an invalid argument; the code then returns Err without searching.
            Err(_) => start >= 2 ==> forall|s: int| start <= s ==> !#[trigger] self.free_range(s, n),
        }
    }
}

// ===== lemmas =====
proof fn lemma_bit1(x: u8)
    ensures x & 1u8 == 0u8 || x & 1u8 == 1u8,
{ assert(x & 1u8 == 0u8 || x & 1u8 == 1u8) by (bit_vector); }

proof fn lemma_zero_byte(j: u8)
    ensures (0u8 >> j) & 1u8 == 0u8,
{ assert((0u8 >> j) & 1u8 == 0u8) by (bit_vector); }

proof fn lemma_shl(r: u8)
    requires r < 8,
    ensures 1u8 << r >= 1u8,
{ assert(r < 8 ==> 1u8 << r >= 1u8) by (bit_vector); }

/// The tail byte: bits from `r` on are forced to 1.
proof fn lemma_tail_mask(b: u8, r: u8, j: u8)
    requires r < 8, j < 8,
    ensures
        ((0u8 | sub(0xFFu8, sub(1u8 << r, 1u8))) >> j) & 1u8 == 0u8 <==> j < r,
        (((0u8 | sub(0xFFu8, sub(1u8 << r, 1u8))) | b) >> j) & 1u8 == 0u8 <==> j < r && (b >> j) & 1u8 == 0u8,
        0u8 | b == b,
{
    assert(r < 8 && j < 8 ==> (((0u8 | sub(0xFFu8, sub(1u8 << r, 1u8))) >> j) & 1u8 == 0u8 <==> j < r)) by (bit_vector);
    assert(r < 8 && j < 8 ==> ((((0u8 | sub(0xFFu8, sub(1u8 << r, 1u8))) | b) >> j) & 1u8 == 0u8
        <==> j < r && (b >> j) & 1u8 == 0u8)) by (bit_vector);
    assert(0u8 | b == b) by (bit_vector);
}

/// Bits of unit `u` in terms of the byte.
proof fn lemma_unit(b: Seq<u8>, u: int, j: int)
    requires 0 <= j < 8,
    ensures used(b, 8 * u + j) <==> (b[u] >> (j as u8)) & 1u8 == 1u8,
{
    assert((8 * u + j) / 8 == u && (8 * u + j) % 8 == j);
}

proof fn lemma_zero_unit(b: Seq<u8>, u: int)
    requires b[u] == 0,
    ensures forall|k: int| 8 * u <= k < 8 * u + 8 ==> !#[trigger] used(b, k),
{
    assert forall|k: int| 8 * u <= k < 8 * u + 8 implies !#[trigger] used(b, k) by {
        lemma_unit(b, u, k - 8 * u);
        lemma_zero_byte((k - 8 * u) as u8);
    }
}

proof fn lemma_nonzero_unit(b: Seq<u8>, u: int)
    requires b[u] != 0,
    ensures exists|k: int| 8 * u <= k < 8 * u + 8 && #[trigger] used(b, k),
{
    axiom_u8_trailing_zeros(b[u]);
    let z = b[u].trailing_zeros() as int;
    lemma_unit(b, u, z);
    assert(used(b, 8 * u + z));
}

/// What `leading_zeros` says about the bits of unit `u`.
proof fn lemma_leading(b: Seq<u8>, u: int)
    ensures
        0 <= b[u].leading_zeros() <= 8,
        b[u].leading_zeros() < 8 ==> used(b, 8 * u + 7 - b[u].leading_zeros()),
        forall|k: int| 8 * u + 8 - b[u].leading_zeros() <= k < 8 * u + 8 ==> !#[trigger] used(b, k),
{
    axiom_u8_leading_zeros(b[u]);
    let z = b[u].leading_zeros() as int;
    if z < 8 {
        lemma_unit(b, u, 7 - z);
        lemma_bit1(b[u] >> ((7 - z) as u8));
    }
    assert forall|k: int| 8 * u + 8 - z <= k < 8 * u + 8 implies !#[trigger] used(b, k) by {
        lemma_unit(b, u, k - 8 * u);
        let j = (k - 8 * u) as u8;
        assert((b[u] >> j) & 1u8 == 0u8);
    }
}

impl ExfatBitmap {
    proof fn lemma_free_range(self, i: int, n: int)
        requires self.wf(), 0 <= i,
        ensures self.free_range(i + 2, n) <==> fits(self.bytes@, self.num() - 2, i, n),
    {
        if self.free_range(i + 2, n) {
            assert forall|k: int| i <= k < i + n implies !#[trigger] used(self.bytes@, k) by {
                assert(!self.cluster_used(k + 2));
            }
        }
    }

    /// Bit-index form of the result to `search_post`.
    proof fn lemma_post(self, start: int, n: int, r: Result<Range<ClusterID>>)
        requires
            self.wf(),
            2 <= start,
            match r {
                Ok(c) => c.end - c.start == n && start <= c.start
                    && fits(self.bytes@, self.num() - 2, c.start - 2, n)
                    && forall|i: int| start - 2 <= i < c.start - 2 ==> !#[trigger] fits(self.bytes@, self.num() - 2, i, n),
                Err(_) => forall|i: int| start - 2 <= i ==> !#[trigger] fits(self.bytes@, self.num() - 2, i, n),
            },
        ensures self.search_post(start, n, r),
    {
        assert forall|s: int| start <= s && (r matches Ok(c) ==> s < c.start) implies !#[trigger] self.free_range(s, n) by {
            self.lemma_free_range(s - 2, n);
        }
        if let Ok(c) = r { self.lemma_free_range(c.start - 2, n); }
    }
}

// ===== code under test =====
impl ExfatBitmap {
    fn is_cluster_range_valid(&self, clusters: Range<ClusterID>) -> (r: bool)
        ensures r == (clusters.start >= 2 && clusters.end <= self.num()),
    {
        clusters.start >= EXFAT_RESERVED_CLUSTERS && clusters.end <= self.num_clusters
    }
    fn is_used(&self, bit: usize) -> (r: bool)
        requires bit < 8 * self.bytes@.len(),
        ensures r == used(self.bytes@, bit as int),
    { self.bytes[bit / 8] >> (bit % 8) & 1 == 1 }

    fn find_next_unused_cluster_range_by_bits(&self, search_start_cluster: ClusterID, num_clusters: u32) -> (r: Result<Range<ClusterID>>)
        requires
            self.wf(),
            num_clusters >= 1,
            search_start_cluster + num_clusters <= u32::MAX,
        ensures
            self.search_post(search_start_cluster as int, num_clusters as int, r),
    {
        if !self.is_cluster_range_valid(search_start_cluster..search_start_cluster + num_clusters) {
            return Err(errno!(ENOSPC, "free contiguous clusters not available"));
        }
        let mut cur_index = search_start_cluster - EXFAT_RESERVED_CLUSTERS;
        let end_index = self.num_clusters - EXFAT_RESERVED_CLUSTERS;
        let search_end_index = end_index - num_clusters + 1;
        let mut range_start_index: ClusterID;
        let ghost b = self.bytes@;
        let ghost n = num_clusters as int;
        let ghost start = search_start_cluster - 2;
        while cur_index < search_end_index
            invariant
                self.wf(), b == self.bytes@, n == num_clusters, n >= 1, start == search_start_cluster - 2, start >= 0,
                end_index == self.num_clusters - 2, search_end_index == end_index - n + 1,
                start <= cur_index <= end_index + 1,
                forall|i: int| start <= i < cur_index ==> !#[trigger] fits(b, end_index as int, i, n),
            decreases end_index + 1 - cur_index,
        {
            if !self.is_used(cur_index as usize) {
                range_start_index = cur_index;
                let mut cnt = 0;
                while cnt < num_clusters && cur_index < end_index && !self.is_used(cur_index as usize)
                    invariant
                        self.wf(), b == self.bytes@, end_index == self.num_clusters - 2,
                        cnt <= num_clusters, cur_index == range_start_index + cnt, cur_index <= end_index,
                        forall|k: int| range_start_index <= k < cur_index ==> !#[trigger] used(b, k),
                    decreases num_clusters - cnt,
                {
                    cnt += 1;
                    cur_index += 1;
                }
                if cnt >= num_clusters {
                    proof {
                        self.lemma_post(start + 2, n, Ok((range_start_index + 2) as u32..(range_start_index + 2 + n) as u32));
                    }
                    return Ok(range_start_index + EXFAT_RESERVED_CLUSTERS
                        ..range_start_index + EXFAT_RESERVED_CLUSTERS + num_clusters);
                }
            }
            cur_index += 1;
        }
        proof { self.lemma_post(start + 2, n, Err(())); }
        Err(errno!(ENOSPC))
    }

    fn adjust_head_pos(&self, bytes: &[BitStore], mut cur_unit_index: u32, mut cur_unit_offset: u32, total_cluster_num: u32) -> (r: (u32, u32))
        requires
            total_cluster_num <= 8 * bytes@.len(),
            cur_unit_index < total_cluster_num / 8,
            cur_unit_offset < 8,
        ensures
            cur_unit_index <= r.0 <= total_cluster_num / 8,
            r.1 < 8,
            8 * r.0 + r.1 >= 8 * cur_unit_index + cur_unit_offset,
            r.0 < total_cluster_num / 8 ==> forall|k: int| 8 * r.0 + r.1 <= k < 8 * r.0 + 8 ==> !#[trigger] used(bytes@, k),
            forall|i: int| 8 * cur_unit_index + cur_unit_offset <= i < 8 * r.0 + r.1 ==> #[trigger] blocked(bytes@, i),
    {
        let unit_size: u32 = (BITS_PER_BYTE * size_of::<BitStore>()) as u32;
        let ghost from = 8 * cur_unit_index + cur_unit_offset;
        let ghost u0 = cur_unit_index;
        while cur_unit_index < total_cluster_num
            invariant_except_break
                cur_unit_index <= total_cluster_num / 8,
            invariant
                unit_size == 8,
                total_cluster_num <= 8 * bytes@.len(),
                u0 <= cur_unit_index,
                cur_unit_offset < 8,
                from <= 8 * cur_unit_index + cur_unit_offset,
                forall|i: int| from <= i < 8 * cur_unit_index + cur_unit_offset ==> #[trigger] blocked(bytes@, i),
            ensures
                cur_unit_index <= total_cluster_num / 8,
                cur_unit_index < total_cluster_num / 8 ==> forall|k: int|
                    8 * cur_unit_index + cur_unit_offset <= k < 8 * cur_unit_index + 8 ==> !#[trigger] used(bytes@, k),
            decreases total_cluster_num - cur_unit_index,
        {
            let leading_zeros = bytes[cur_unit_index as usize].leading_zeros();
            let ghost pos = 8 * cur_unit_index + cur_unit_offset;
            let ghost last = 8 * cur_unit_index + 7 - leading_zeros;
            proof {
                lemma_leading(bytes@, cur_unit_index as int);
                assert forall|i: int| pos <= i <= last implies #[trigger] blocked(bytes@, i) by {
                    assert(used(bytes@, last));
                }
            }
            if leading_zeros == 0 {
                cur_unit_index += 1;
                cur_unit_offset = 0;
            } else {
                cur_unit_offset = cur_unit_offset.max(unit_size - leading_zeros);
                break;
            }
        }
        (cur_unit_index, cur_unit_offset)
    }

    fn check_mid_units(&self, bytes: &[BitStore], cur_unit_index: u32, mid_unit_num: u32) -> (r: u32)
        requires
            cur_unit_index + mid_unit_num < bytes@.len(),
            cur_unit_index + mid_unit_num < u32::MAX,
        ensures
            r == cur_unit_index || r == cur_unit_index + 1,
            r == cur_unit_index ==> forall|k: int|
                8 * cur_unit_index + 8 <= k < 8 * (cur_unit_index + mid_unit_num) + 8 ==> !#[trigger] used(bytes@, k),
            r != cur_unit_index ==> exists|k: int|
                8 * cur_unit_index + 8 <= k < 8 * (cur_unit_index + mid_unit_num) + 8 && #[trigger] used(bytes@, k),
    {
        for i in 1..mid_unit_num + 1
            invariant
                cur_unit_index + mid_unit_num < bytes@.len(),
                cur_unit_index + mid_unit_num < u32::MAX,
                forall|k: int| 8 * cur_unit_index + 8 <= k < 8 * (cur_unit_index + i) ==> !#[trigger] used(bytes@, k),
        {
            if bytes[(cur_unit_index + i) as usize] != 0 {
                proof { lemma_nonzero_unit(bytes@, cur_unit_index + i); }
                return cur_unit_index + 1;
            }
            proof { lemma_zero_unit(bytes@, cur_unit_index + i); }
        }
        cur_unit_index
    }

    fn make_range(&self, cur_unit_index: u32, cur_unit_offset: u32, num_clusters: u32) -> (r: Range<ClusterID>)
        requires 8 * cur_unit_index + cur_unit_offset + 2 + num_clusters <= u32::MAX,
        ensures
            r.start == 8 * cur_unit_index + cur_unit_offset + 2,
            r.end == r.start + num_clusters,
    {
        let unit_size: u32 = (BITS_PER_BYTE * size_of::<BitStore>()) as u32;
        let result_bit_index = cur_unit_index * unit_size + cur_unit_offset;
        result_bit_index + EXFAT_RESERVED_CLUSTERS..result_bit_index + EXFAT_RESERVED_CLUSTERS + num_clusters
    }

    pub fn find_next_unused_cluster_range(&self, search_start_cluster: ClusterID, num_clusters: u32) -> (r: Result<Range<ClusterID>>)
        requires
            self.wf(),
            num_clusters >= 1,
            search_start_cluster + num_clusters <= u32::MAX,
        ensures
            self.search_post(search_start_cluster as int, num_clusters as int, r),
    {
        if !self.is_cluster_range_valid(search_start_cluster..search_start_cluster + num_clusters) {
            return Err(errno!(ENOSPC));
        }
        let bytes: &[BitStore] = &self.bytes;
        let unit_size: u32 = (BITS_PER_BYTE * size_of::<BitStore>()) as u32;
        let start_cluster_index = search_start_cluster - EXFAT_RESERVED_CLUSTERS;
        let mut cur_unit_index = start_cluster_index / unit_size;
        let mut cur_unit_offset = start_cluster_index % unit_size;
        let total_cluster_num = self.num_clusters - EXFAT_RESERVED_CLUSTERS;
        let complete_unit_num = total_cluster_num / unit_size;
        let rest_cluster_num = total_cluster_num % unit_size;
        let valid_bytes_num = if rest_cluster_num > 0 { complete_unit_num + 1 } else { complete_unit_num };
        if num_clusters <= unit_size {
            return self.find_next_unused_cluster_range_by_bits(search_start_cluster, num_clusters);
        }
        let ghost b = bytes@;
        let ghost n = num_clusters as int;
        let ghost t = total_cluster_num as int;
        let ghost start = start_cluster_index as int;
        while cur_unit_index < complete_unit_num
            invariant_except_break
                start <= 8 * cur_unit_index + cur_unit_offset,
                cur_unit_offset < 8,
                cur_unit_index <= valid_bytes_num,
                forall|i: int| start <= i < 8 * cur_unit_index + cur_unit_offset ==> !#[trigger] fits(b, t, i, n),
            invariant
                self.wf(), b == self.bytes@, b == bytes@, t == self.num() - 2, t == total_cluster_num,
                n == num_clusters, n > 8, n <= t, start == search_start_cluster - 2, start >= 0,
                unit_size == 8,
                complete_unit_num == t / 8, rest_cluster_num == t % 8,
                valid_bytes_num == complete_unit_num + (if rest_cluster_num > 0 { 1int } else { 0 }),
            ensures
                forall|i: int| start <= i ==> !#[trigger] fits(b, t, i, n),
            decreases 8 * complete_unit_num + 8 - (8 * cur_unit_index + cur_unit_offset),
        {
            let ghost pos0 = 8 * cur_unit_index + cur_unit_offset;
            (cur_unit_index, cur_unit_offset) =
                self.adjust_head_pos(bytes, cur_unit_index, cur_unit_offset, total_cluster_num);
            let ghost pos = 8 * cur_unit_index + cur_unit_offset;
            proof {
                assert forall|i: int| start <= i < pos implies !#[trigger] fits(b, t, i, n) by {
                    if i >= pos0 { assert(blocked(b, i)); }
                }
            }
            let head_cluster_num = unit_size - cur_unit_offset;
            let mid_unit_num = (num_clusters - head_cluster_num) / unit_size;
            let tail_cluster_num = (num_clusters - head_cluster_num) % unit_size;
            assert(pos + n == 8 * (cur_unit_index + mid_unit_num) + 8 + tail_cluster_num);
            if cur_unit_index + mid_unit_num >= complete_unit_num {
                break;
            }
            let ret = self.check_mid_units(bytes, cur_unit_index, mid_unit_num);
            if ret != cur_unit_index {
                proof {
                    let k = choose|k: int| 8 * cur_unit_index + 8 <= k < 8 * (cur_unit_index + mid_unit_num) + 8 && #[trigger] used(b, k);
                    assert forall|i: int| start <= i < 8 * cur_unit_index + 8 implies !#[trigger] fits(b, t, i, n) by {
                        if i >= pos { assert(i <= k < i + n && used(b, k)); }
                    }
                }
                cur_unit_index = ret;
                cur_unit_offset = 0;
                continue;
            }
            if tail_cluster_num == 0 {
                proof {
                    assert(fits(b, t, pos, n));
                    self.lemma_post(start + 2, n, Ok((pos + 2) as u32..(pos + 2 + n) as u32));
                }
                return Ok(self.make_range(cur_unit_index, cur_unit_offset, num_clusters));
            }
            let mut tail_byte: u8 = 0;
            let tail_idx = cur_unit_index + mid_unit_num + 1;
            proof { lemma_shl(rest_cluster_num as u8); }
            if tail_idx == complete_unit_num {
                tail_byte |= 0xFF_u8 - ((1_u8 << rest_cluster_num) - 1);
            }
            if tail_idx < valid_bytes_num {
                tail_byte |= bytes[tail_idx as usize];
            }
            let tailing_zeros = tail_byte.trailing_zeros();
            let ghost tail = 8 * tail_idx;
            proof {
                assert forall|j: int| 0 <= j < 8 implies
                    ((#[trigger] (tail_byte >> (j as u8)) & 1u8 == 0u8) <==> (tail + j < t && !used(b, tail + j))) by {
                    lemma_tail_mask(b[tail_idx as int], rest_cluster_num as u8, j as u8);
                    lemma_unit(b, tail_idx as int, j);
                    lemma_bit1(b[tail_idx as int] >> (j as u8));
                }
                axiom_u8_trailing_zeros(tail_byte);
            }
            if tail_cluster_num > tailing_zeros {
                proof {
                    let k = tail + tailing_zeros;
                    assert((tail_byte >> (tailing_zeros as u8)) & 1u8 == 1u8);
                    assert(k >= t || used(b, k));
                    assert forall|i: int| start <= i < k + 1 implies !#[trigger] fits(b, t, i, n) by {
                        if i >= pos { assert(i <= k < i + n); }
                    }
                }
                cur_unit_index = tail_idx;
                cur_unit_offset = tailing_zeros + 1;
                continue;
            }
            proof {
                assert forall|k: int| tail <= k < tail + tail_cluster_num implies k < t && !#[trigger] used(b, k) by {
                    let j = (k - tail) as u8;
                    assert((tail_byte >> j) & 1u8 == 0u8);
                    assert(k == tail + j as int);
                }
                assert(tail + tail_cluster_num - 1 < t) by {
                    let j = (tail_cluster_num - 1) as u8;
                    assert((tail_byte >> j) & 1u8 == 0u8);
                }
                assert(fits(b, t, pos, n));
                self.lemma_post(start + 2, n, Ok((pos + 2) as u32..(pos + 2 + n) as u32));
            }
            return Ok(self.make_range(cur_unit_index, cur_unit_offset, num_clusters));
        }
        proof { self.lemma_post(start + 2, n, Err(())); }
        Err(errno!(ENOSPC))
    }
}

// ===== satisfiability tests =====
/// First case on which the original panics; the fixed code returns Err.
fn test_panic_input() {
    let b = ExfatBitmap { bytes: vec![0x02, 0x80], num_clusters: 18 };
    assert(b.bytes@ =~= seq![0x02u8, 0x80u8]);
    let r = b.find_next_unused_cluster_range(2, 14);
    proof {
        assert((0x02u8 >> 1u8) & 1u8 == 1u8 && (0x80u8 >> 7u8) & 1u8 == 1u8) by (bit_vector);
        assert(b.cluster_used(3) && b.cluster_used(17));
        if r is Ok {
            assert(!b.cluster_used(if r->Ok_0.start <= 3 { 3 } else { 17 }));
        }
    }
    assert(r is Err);
}

/// Only bit 0 is set: the answer is the range right after it.
fn test_found() {
    let b = ExfatBitmap { bytes: vec![0x01, 0x00, 0x00], num_clusters: 22 };
    assert(b.bytes@ =~= seq![0x01u8, 0x00u8, 0x00u8]);
    let r = b.find_next_unused_cluster_range(2, 10);
    proof {
        assert((0x01u8 >> 0u8) & 1u8 == 1u8) by (bit_vector);
        assert(b.cluster_used(2));
        assert forall|c: int| 3 <= c < 13 implies !#[trigger] b.cluster_used(c) by {
            let j = ((c - 2) % 8) as u8;
            assert(1u8 <= j < 8 ==> (0x01u8 >> j) & 1u8 == 0u8) by (bit_vector);
            lemma_zero_byte(j);
        }
        assert(b.free_range(3, 10));
    }
    assert(r matches Ok(c) && c.start == 3 && c.end == 13);
}

} // verus!
