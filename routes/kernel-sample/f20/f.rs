// SPDX-License-Identifier: MPL-2.0
// emit_options, libs/aster-bigtcp/src/iface/wire/tcp.rs:210
#![allow(unused_imports, dead_code, unused_variables)]
use vstd::prelude::*;
verus! {
global size_of usize == 8;

#[derive(Clone, Copy)]
pub struct TcpTimestampRepr { pub tsval: u32, pub tsecr: u32 }
/// smoltcp wire::tcp::Repr; the fields not used here are omitted.
pub struct TcpRepr {
    pub window_scale: Option<u8>,
    pub max_seg_size: Option<u16>,
    pub sack_permitted: bool,
    pub sack_ranges: [Option<(u32, u32)>; 3],
    pub timestamp: Option<TcpTimestampRepr>,
}

// ===== spec =====
pub open spec fn some_count(r: Seq<Option<(u32, u32)>>) -> nat
    decreases r.len(),
{ if r.len() == 0 { 0 } else { some_count(r.drop_last()) + (if r.last() is Some { 1nat } else { 0 }) } }

/// Option bytes before padding.
pub open spec fn raw_len(r: TcpRepr) -> int {
    let n = some_count(r.sack_ranges@);
    (if r.max_seg_size is Some { 4int } else { 0 }) + (if r.window_scale is Some { 3int } else { 0 })
    + (if r.sack_permitted { 2int } else { 0 }) + (if r.timestamp is Some { 10int } else { 0 })
    + (if n > 0 { 8 * n + 2 } else { 0 })
}

proof fn lemma_count(r: Seq<Option<(u32, u32)>>)
    requires r.len() == 3,
    ensures
        some_count(r) == (if r[0] is Some { 1int } else { 0 }) + (if r[1] is Some { 1int } else { 0 }) + (if r[2] is Some { 1int } else { 0 }),
{
    reveal_with_fuel(some_count, 4);
    assert(r.drop_last().drop_last().drop_last().len() == 0);
}

// ===== trusted environment =====
#[derive(Clone, Copy)] #[verifier::external_body] pub struct Be16 { x: [u8; 2] }
#[derive(Clone, Copy)] #[verifier::external_body] pub struct Be32 { x: [u8; 4] }
impl Be16 { #[verifier::external_body] pub fn from(v: u16) -> Self { unimplemented!() } }
impl Be32 { #[verifier::external_body] pub fn from(v: u32) -> Self { unimplemented!() } }
#[derive(Debug)]
pub struct IoErr;

pub trait Pod: Sized { spec fn size() -> int; }
impl Pod for Be16 { open spec fn size() -> int { 2 } }
impl Pod for Be32 { open spec fn size() -> int { 4 } }
impl<const N: usize> Pod for [u8; N] { open spec fn size() -> int { N as int } }

#[verifier::external_body] pub struct VmWriter { x: u8 }
impl VmWriter {
    pub uninterp spec fn room(self) -> int;
    /// ostd/src/mm/io/mod.rs:690: Err exactly when the value does not fit.
    #[verifier::external_body]
    pub fn write_val<T: Pod>(&mut self, v: &T) -> (r: Result<(), IoErr>)
        ensures
            r is Ok <==> old(self).room() >= T::size(),
            final(self).room() == (if r is Ok { old(self).room() - T::size() } else { old(self).room() }),
    { unimplemented!() }
    #[verifier::external_body]
    pub fn avail(&self) -> (r: usize) ensures r == self.room() { unimplemented!() }
    #[verifier::external_body]
    pub fn fill_zeros(&mut self, len: usize) -> usize { unimplemented!() }
}

#[repr(u8)]
#[derive(Clone, Copy)]
pub enum OptionKind { End = 0, Nop = 1, MaxSegmentSize = 2, WindowScale = 3, SackPermitted = 4, SackRange = 5, Timestamp = 8 }

// ===== code =====
/// smoltcp 56ab837 src/wire/tcp.rs:953. CHANGED: the closure sum over sack_ranges is a loop.
pub fn header_len(repr: &TcpRepr) -> (length: usize)
    ensures raw_len(*repr) + 20 <= length <= 20 + 48, length % 4 == 0,
{
    let mut length: usize = 20;
    if repr.max_seg_size.is_some() { length += 4 }
    if repr.window_scale.is_some() { length += 3 }
    if repr.sack_permitted { length += 2; }
    if repr.timestamp.is_some() { length += 10; }
    let mut sack_range_len: usize = 0;
    proof { lemma_count(repr.sack_ranges@); }
    if repr.sack_ranges[0].is_some() { sack_range_len += 8; }
    if repr.sack_ranges[1].is_some() { sack_range_len += 8; }
    if repr.sack_ranges[2].is_some() { sack_range_len += 8; }
    if sack_range_len > 0 { length += sack_range_len + 2; }
    if length % 4 != 0 { length += 4 - length % 4; }
    length
}

/// TxPacket::prepend_writer (packet.rs:278): a writer with exactly n bytes of room. Its own assert
/// (enough head room) belongs to `emit`, not to emit_options.
#[verifier::external_body]
fn prepend_writer(n: usize) -> (w: VmWriter) ensures w.room() == n { unimplemented!() }

/// The part of `emit` (tcp.rs:153, the only caller) that calls emit_options.
fn emit_part(tcp_repr: &TcpRepr) {
    let header_len = header_len(tcp_repr);
    let option_len = header_len - 20; // size_of::<Header>() == 20
    if option_len != 0 {
        let writer = prepend_writer(option_len);
        emit_options(writer, tcp_repr);
    }
}

fn emit_options(writer: VmWriter, repr: &TcpRepr) // CHANGED: `mut writer` parameter is rebound below
    requires writer.room() >= raw_len(*repr),
{
    let mut writer = writer;
    proof { lemma_count(repr.sack_ranges@); }
    if let Some(value) = repr.max_seg_size {
        writer
            .write_val(&[OptionKind::MaxSegmentSize as u8, 4])
            .unwrap();
        writer.write_val(&Be16::from(value)).unwrap();
    }

    if let Some(value) = repr.window_scale {
        writer
            .write_val(&[OptionKind::WindowScale as u8, 3, value])
            .unwrap();
    }

    if repr.sack_permitted {
        writer
            .write_val(&[OptionKind::SackPermitted as u8, 2])
            .unwrap();
    }

    // CHANGED: `.iter().any(Option::is_some)` and `.iter().flatten().count()` as one counting loop
    let mut range_count: usize = 0;
    let mut i: usize = 0;
    while i < 3
        invariant i <= 3, range_count <= i, range_count == some_count(repr.sack_ranges@.take(i as int)),
        decreases 3 - i,
    {
        assert(repr.sack_ranges@.take(i + 1).drop_last() =~= repr.sack_ranges@.take(i as int));
        if repr.sack_ranges[i].is_some() { range_count += 1; }
        i += 1;
    }
    assert(repr.sack_ranges@.take(3) =~= repr.sack_ranges@);
    if range_count > 0 {
        writer
            .write_val(&[OptionKind::SackRange as u8, (range_count * 8 + 2) as u8])
            .unwrap();
        // CHANGED: `for &(left, right) in repr.sack_ranges.iter().flatten()` as an index loop
        let ghost before = writer.room();
        let mut i: usize = 0;
        while i < 3
            invariant
                i <= 3,
                before >= 8 * some_count(repr.sack_ranges@) + (if repr.timestamp is Some { 10int } else { 0 }),
                writer.room() == before - 8 * some_count(repr.sack_ranges@.take(i as int)),
            decreases 3 - i,
        {
            assert(repr.sack_ranges@.take(i + 1).drop_last() =~= repr.sack_ranges@.take(i as int));
            proof { lemma_count(repr.sack_ranges@); reveal_with_fuel(some_count, 4); }
            if let Some((left, right)) = repr.sack_ranges[i] {
                writer.write_val(&Be32::from(left)).unwrap();
                writer.write_val(&Be32::from(right)).unwrap();
            }
            i += 1;
        }
        assert(repr.sack_ranges@.take(3) =~= repr.sack_ranges@);
    }

    if let Some(timestamp) = repr.timestamp {
        writer
            .write_val(&[OptionKind::Timestamp as u8, 10])
            .unwrap();
        writer.write_val(&Be32::from(timestamp.tsval)).unwrap();
        writer.write_val(&Be32::from(timestamp.tsecr)).unwrap();
    }

    let padding_len = writer.avail();
    writer.fill_zeros(padding_len);
}
}
