// SPDX-License-Identifier: MPL-2.0
// Allocation search of kernel/core/src/fs/fs_impls/exfat/bitmap.rs at asterinas 2912c5390.
// Changes: `BitVec<u8>` is a byte vector (LSB first, as Lsb0), the file system is only its `num_clusters`,
// errors are `()`. The bodies are otherwise verbatim.
//   rustc -O bitmap.rs && ./bitmap [max clusters]     compare with a naive search on every small bitmap
//   kani bitmap.rs --harness no_panic                 every bitmap of N bytes
use std::ops::Range;
type BitStore = u8;
type ClusterID = u32;
type Result<T> = std::result::Result<T, ()>;
const BITS_PER_BYTE: usize = 8;
const EXFAT_RESERVED_CLUSTERS: u32 = 2;
macro_rules! errno { ($($t:tt)*) => { () } }

pub struct ExfatBitmap { bytes: Vec<u8>, num_clusters: u32 }

impl ExfatBitmap {
    fn is_cluster_range_valid(&self, clusters: Range<ClusterID>) -> bool {
        clusters.start >= EXFAT_RESERVED_CLUSTERS && clusters.end <= self.num_clusters
    }
    fn is_used(&self, bit: usize) -> bool { self.bytes[bit / 8] >> (bit % 8) & 1 == 1 }

    fn find_next_unused_cluster_range_by_bits(&self, search_start_cluster: ClusterID, num_clusters: u32) -> Result<Range<ClusterID>> {
        if !self.is_cluster_range_valid(search_start_cluster..search_start_cluster + num_clusters) {
            return Err(errno!(ENOSPC, "free contiguous clusters not available"));
        }
        let mut cur_index = search_start_cluster - EXFAT_RESERVED_CLUSTERS;
        let end_index = self.num_clusters - EXFAT_RESERVED_CLUSTERS;
        let search_end_index = end_index - num_clusters + 1;
        let mut range_start_index: ClusterID;
        while cur_index < search_end_index {
            if !self.is_used(cur_index as usize) {
                range_start_index = cur_index;
                let mut cnt = 0;
                while cnt < num_clusters && cur_index < end_index && !self.is_used(cur_index as usize) {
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

    fn adjust_head_pos(&self, bytes: &[BitStore], mut cur_unit_index: u32, mut cur_unit_offset: u32, total_cluster_num: u32) -> (u32, u32) {
        let unit_size: u32 = (BITS_PER_BYTE * size_of::<BitStore>()) as u32;
        while cur_unit_index < total_cluster_num {
            let leading_zeros = bytes[cur_unit_index as usize].leading_zeros();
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

    fn check_mid_units(&self, bytes: &[BitStore], cur_unit_index: u32, mid_unit_num: u32) -> u32 {
        for i in 1..mid_unit_num + 1 {
            if bytes[(cur_unit_index + i) as usize] != 0 {
                return cur_unit_index + 1;
            }
        }
        cur_unit_index
    }

    fn make_range(&self, cur_unit_index: u32, cur_unit_offset: u32, num_clusters: u32) -> Range<ClusterID> {
        let unit_size: u32 = (BITS_PER_BYTE * size_of::<BitStore>()) as u32;
        let result_bit_index = cur_unit_index * unit_size + cur_unit_offset;
        result_bit_index + EXFAT_RESERVED_CLUSTERS..result_bit_index + EXFAT_RESERVED_CLUSTERS + num_clusters
    }

    pub fn find_next_unused_cluster_range(&self, search_start_cluster: ClusterID, num_clusters: u32) -> Result<Range<ClusterID>> {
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
        while cur_unit_index < complete_unit_num {
            (cur_unit_index, cur_unit_offset) =
                self.adjust_head_pos(bytes, cur_unit_index, cur_unit_offset, total_cluster_num);
            let head_cluster_num = unit_size - cur_unit_offset;
            let mid_unit_num = (num_clusters - head_cluster_num) / unit_size;
            let tail_cluster_num = (num_clusters - head_cluster_num) % unit_size;
            if cur_unit_index + mid_unit_num >= complete_unit_num {
                break;
            }
            let ret = self.check_mid_units(bytes, cur_unit_index, mid_unit_num);
            if ret != cur_unit_index {
                cur_unit_index = ret;
                cur_unit_offset = 0;
                continue;
            }
            if tail_cluster_num == 0 {
                return Ok(self.make_range(cur_unit_index, cur_unit_offset, num_clusters));
            }
            let mut tail_byte: u8 = 0;
            let tail_idx = cur_unit_index + mid_unit_num + 1;
            if tail_idx == complete_unit_num {
                tail_byte |= 0xFF_u8 - ((1_u8 << rest_cluster_num) - 1);
            }
            if tail_idx < valid_bytes_num {
                tail_byte |= bytes[tail_idx as usize];
            }
            let tailing_zeros = tail_byte.trailing_zeros();
            if tail_cluster_num > tailing_zeros {
                cur_unit_index = tail_idx;
                cur_unit_offset = tailing_zeros + 1;
                continue;
            }
            return Ok(self.make_range(cur_unit_index, cur_unit_offset, num_clusters));
        }
        Err(errno!(ENOSPC))
    }
}

#[cfg(not(kani))]
fn main() {
    let max: u32 = std::env::args().nth(1).map_or(20, |a| a.parse().unwrap());
    std::panic::set_hook(Box::new(|_| {}));
    let (mut n, mut same) = (0u64, 0u64);
    let mut bad: std::collections::BTreeMap<&str, (u64, String)> = Default::default();
    for total in 9..=max {
        for bits in 0u64..1 << total {
            let bytes = bits.to_le_bytes()[..total.div_ceil(8) as usize].to_vec();
            let b = ExfatBitmap { bytes, num_clusters: total + 2 };
            for want in 9..=total {
                // The caller starts at the first cluster and has checked the number of free clusters.
                if total - (bits.count_ones()) < want { continue }
                n += 1;
                let naive = b.find_next_unused_cluster_range_by_bits(2, want);
                let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| b.find_next_unused_cluster_range(2, want)));
                let kind = match (&got, &naive) {
                    (Err(_), _) => "panic",
                    (Ok(g), e) if g == e => { same += 1; continue }
                    (Ok(Err(_)), Ok(_)) => "misses a free range",
                    (Ok(Ok(g)), _) if (g.start - 2..g.end - 2).any(|i| b.is_used(i as usize)) => "returns used clusters",
                    _ => "returns another free range",
                };
                bad.entry(kind).or_insert((0, format!("clusters={total} used={bits:#b} want={want} got={got:?} naive={naive:?}"))).0 += 1;
            }
        }
    }
    println!("calls={n} same_as_naive={same}");
    for (k, (c, e)) in bad { println!("{k}: {c}, first: {e}"); }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(18)]
fn no_panic() {
    const N: usize = 2;
    let bytes: [u8; N] = kani::any();
    let total: u32 = kani::any();
    kani::assume(total as usize > 8 * (N - 1) && total as usize <= 8 * N);
    let b = ExfatBitmap { bytes: bytes.to_vec(), num_clusters: total + 2 };
    let want: u32 = kani::any();
    kani::assume(want > 8 && want <= total);
    kani::assume(bytes[0].count_zeros() + bytes[1].count_zeros() >= want);
    let _ = b.find_next_unused_cluster_range(2, want);
}
