// f1 and f3 are false when n > u32::MAX and must be rejected; f2 (truncation only shrinks) and g are true.
#[flux_rs::sig(fn(n: usize) -> u32[n])]
pub fn f1(n: usize) -> u32 { n as u32 }
#[flux_rs::sig(fn(n: usize) -> u32{v: v <= n})]
pub fn f2(n: usize) -> u32 { n as u32 }
#[flux_rs::sig(fn(&[u8][@n]) -> u32[n])]
pub fn f3(s: &[u8]) -> u32 { s.len() as u32 }
#[flux_rs::sig(fn(n: usize) -> u32{v: n <= 0xffff_ffff => v == n})]
pub fn g(n: usize) -> u32 { n as u32 }
