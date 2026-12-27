// Native check of F15 and F13: set_range / write_to_disk / is_cluster_range_unused as in bitmap.rs, BitVec replaced by Vec<u8>.
use std::ops::Range;
const R: u32 = 2;
struct B { bytes: Vec<u8>, n: u32 }
impl B {
    fn valid(&self, c: &Range<u32>) -> bool { c.start >= R && c.end <= self.n }
    fn set_unused(&mut self, cluster: u32) -> Result<(), ()> { self.set_range(cluster..cluster + 1) }
    fn set_range(&mut self, c: Range<u32>) -> Result<(), ()> {
        if !self.valid(&c) { return Err(()); }
        for id in c.clone() { let i = (id - R) as usize; self.bytes[i / 8] &= !(1 << (i % 8)); }
        let start = (c.start - R) as usize / 8;
        let end = ((c.end - R) as usize).next_multiple_of(8) / 8;
        let chunk = &self.bytes[start..end];
        println!("chunk {}", chunk.len());
        Ok(())
    }
    fn range_unused(&self, c: Range<u32>) -> Result<bool, ()> {
        if !self.valid(&c) { return Err(()); }
        for id in c { let i = (id - R) as usize; if self.bytes[i / 8] >> (i % 8) & 1 == 1 { return Ok(false); } }
        Ok(true)
    }
}
fn main() {
    let mut b = B { bytes: vec![0xff; 13], n: 102 };
    println!("F12 append behind the last cluster: {:?}", b.range_unused(102..103));
    let c: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    println!("F15 set_unused({c}): {:?}", b.set_unused(c));
}
