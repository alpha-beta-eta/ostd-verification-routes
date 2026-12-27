// Standalone Verus development for ostd/src/mm/heap/{slot_list,slab,slot}.rs, asterinas 2912c5390.
// Checked with Verus 0.2026.12.20.7c69201. No assume, no admit.
//
// Layout: 1. trusted stubs (everything below the heap)  2. ghost resources and arithmetic
//         3. slot.rs   4. slot_list.rs   5. slab.rs     6. clients and defect witnesses
// "CHANGED" marks each place where executable code differs from the original.
#![allow(unused_imports, unused_variables, dead_code, unused_unsafe)]
use core::marker::PhantomData;
use core::ops::Range;
use core::ptr::NonNull;
use vstd::arithmetic::power2::is_pow2;
use vstd::layout::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;
use vstd::resource::map::*;
use vstd::resource::Loc;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::std_specs::ptr::axiom_nonnull_addr_nonzero};

// x86_64 only.
global layout usize is size == 8, align == 8;

// ===========================================================================
// 1. Trusted stubs. `external_body` functions are trusted; the others are models
//    whose bodies Verus checks, so their contracts are at least satisfiable.
// ===========================================================================

pub type Paddr = usize;
pub type Vaddr = usize;
pub const PAGE_SIZE: usize = 4096;
// kspace/mod.rs:134,125 with ADDR_WIDTH_SHIFT = 9 on x86_64.
pub const LINEAR_MAPPING_BASE_VADDR: Vaddr = 0xffff_8000_0000_0000;
pub const VMALLOC_BASE_VADDR: Vaddr = 0xffff_c000_0000_0000;

pub struct AllocError;  // CHANGED: core::alloc::AllocError is unstable
pub struct Error;

/// kspace/mod.rs:141-144. The debug_assert is the precondition.
pub fn paddr_to_vaddr(pa: Paddr) -> (r: usize)
    requires pa < VMALLOC_BASE_VADDR - LINEAR_MAPPING_BASE_VADDR,
    ensures r == pa + LINEAR_MAPPING_BASE_VADDR,
{
    pa + LINEAR_MAPPING_BASE_VADDR
}

/// Provenance of the linear mapping (one mapping, set up at boot, kspace/mod.rs:243-262).
pub uninterp spec fn linear_prov() -> Provenance;

/// Every physical page owns one ghost map "live slots starting in this page". The frame
/// allocator holds it while the page is unused, the owner of the page holds it otherwise.
pub uninterp spec fn page_id(pa: int) -> Loc;

pub type PageAuth = GhostMapAuth<usize, SlotInfo>;

/// What owning the unused pages `[start, start + size)` means.
pub tracked struct PageRes {
    pub mem: PointsToRaw,
    pub exposed: IsExposed,
    pub auths: Map<int, PageAuth>,
}

pub open spec fn is_page_of(p: int, start: int, size: int) -> bool {
    start <= p < start + size && p % 4096 == 0
}

pub open spec fn good_range(start: int, size: int) -> bool {
    &&& 0 <= start && 0 < size
    &&& start % 4096 == 0 && size % 4096 == 0
    &&& start + size <= VMALLOC_BASE_VADDR - LINEAR_MAPPING_BASE_VADDR
}

impl PageRes {
    pub open spec fn wf(self, start: int, size: int) -> bool {
        &&& good_range(start, size)
        &&& self.mem.is_range(LINEAR_MAPPING_BASE_VADDR + start, size)
        &&& self.mem.provenance() == linear_prov()
        &&& self.exposed@ == linear_prov()
        &&& forall|p: int| #[trigger] self.auths.contains_key(p) <==> is_page_of(p, start, size)
        &&& forall|p: int| #[trigger] self.auths.contains_key(p) ==>
                self.auths[p].id() == page_id(p) && self.auths[p]@ == Map::<usize, SlotInfo>::empty()
    }
}

/// frame/linked_list.rs:485. The two link cells are not touched by the heap.
/// CHANGED: `Deref`/`DerefMut` (509-521) are written as the field access they perform.
pub struct Link<M> { pub meta: M }

impl<M> Link<M> {
    pub fn new(meta: M) -> (r: Self) ensures r.meta == meta { Link { meta } }
}

/// frame/mod.rs. Only a frame's address, metadata and reference count matter here.
pub struct Frame<M> { pub pa: Paddr, pub m: M, pub ref_count: Ghost<nat> }

/// frame/unique.rs:18. Model: the metadata is stored inline instead of in the MetaSlot.
pub struct UniqueFrame<M> { pub pa: Paddr, pub m: M }

impl<M> Frame<M> {
    /// frame/unique.rs:189-205: succeeds iff the reference count is 1.
    #[verifier::external_body]
    pub fn try_into(self) -> (r: Result<UniqueFrame<M>, Frame<M>>)
        ensures match r {
            Ok(u) => self.ref_count@ == 1 && u.pa == self.pa && u.m == self.m,
            Err(f) => self.ref_count@ != 1 && f == self,
        },
    { unimplemented!() }
}

impl<M> UniqueFrame<M> {
    /// frame/unique.rs:149-151
    pub fn paddr(&self) -> (r: Paddr) ensures r == self.pa { self.pa }
    /// frame/unique.rs:155-157
    pub fn size(&self) -> (r: usize) ensures r == PAGE_SIZE { PAGE_SIZE }
    /// frame/unique.rs:45-48
    pub fn meta(&self) -> (r: &M) ensures *r == self.m { &self.m }
    /// frame/unique.rs:51-55. Public and safe: the caller may overwrite the whole metadata.
    pub fn meta_mut(&mut self) -> (r: &mut M)
        ensures
            *r == old(self).m,
            *final(r) == final(self).m,
            final(self).pa == old(self).pa,
    { &mut self.m }
}

/// frame/allocator.rs:20-46
pub struct FrameAllocOptions { zeroed: bool }

impl FrameAllocOptions {
    pub fn new() -> Self { Self { zeroed: true } }
    pub fn zeroed(&mut self, zeroed: bool) -> (r: &mut Self) { self.zeroed = zeroed; self }

    /// frame/allocator.rs:54-68: one page, reference count 1, metadata as given.
    #[verifier::external_body]
    pub fn alloc_frame_with<M>(&self, metadata: M) -> (r: Result<(Frame<M>, Tracked<PageRes>), Error>)
        ensures r matches Ok(p) ==> {
            &&& p.0.m == metadata
            &&& p.0.ref_count@ == 1
            &&& p.1@.wf(p.0.pa as int, 4096)
        },
    { unimplemented!() }

    /// frame/allocator.rs:79-105. Line 90 is `Layout::from_size_align(..).unwrap()`, hence
    /// the precondition: without it this function panics.
    #[verifier::external_body]
    pub fn alloc_segment_with(&self, nframes: usize) -> (r: Result<(Segment, Tracked<PageRes>), Error>)
        requires nframes > 0 ==> nframes * 4096 <= usize::MAX && valid_layout((nframes * 4096) as usize, 4096),
        ensures
            nframes == 0 ==> r is Err,
            r matches Ok(p) ==> p.0.range.end - p.0.range.start == nframes * 4096
                && p.1@.wf(p.0.range.start as int, nframes * 4096),
    { unimplemented!() }
}

/// frame/segment.rs:31, for `M = LargeAllocFrameMeta` (a unit struct, dropped here).
pub struct Segment { pub range: Range<Paddr> }

/// Evidence that `Segment::into_raw` forgot exactly this range.
#[verifier::external_body]
pub tracked struct Forgotten { no_copy: NoCopy }

impl Forgotten { pub uninterp spec fn view(self) -> Range<Paddr>; }

impl Segment {
    /// frame/segment.rs:224-228
    #[verifier::external_body]
    pub fn into_raw(self) -> (r: (Range<Paddr>, Tracked<Forgotten>))
        ensures r.0 == self.range, r.1@@ == self.range,
    { unimplemented!() }

    /// frame/segment.rs:134-152. "The range must be a forgotten Segment", non-empty; the
    /// debug_asserts follow from `PageRes::wf`.
    #[verifier::external_body]
    pub unsafe fn from_raw(range: Range<Paddr>, Tracked(f): Tracked<Forgotten>) -> (r: Self)
        requires f@ == range, range.start < range.end,
        ensures r.range == range,
    { unimplemented!() }

    /// `Drop`, frame/segment.rs:52-69: gives the pages back, so it takes everything that
    /// was handed out with them.
    #[verifier::external_body]
    pub fn drop(self, Tracked(res): Tracked<PageRes>)
        requires res.wf(self.range.start as int, self.range.end - self.range.start),
    { unimplemented!() }
}

/// `Drop for UniqueFrame` after `on_drop`, frame/unique.rs:161-168: gives the page back.
#[verifier::external_body]
pub fn free_unique_frame<M>(f: UniqueFrame<M>, Tracked(res): Tracked<PageRes>)
    requires res.wf(f.pa as int, 4096),
{ unimplemented!() }

// ===========================================================================
// 2. Ghost resources and arithmetic
// ===========================================================================

/// The const assertions of `Slab::new` (slab.rs:88-94).
pub open spec fn valid_slot_size(s: int) -> bool { 8 <= s <= 4096 && 4096int % s == 0 }

/// `a % s == 0`, opaque to keep the nonlinear term away from the solver.
#[verifier::opaque]
pub open spec fn aligned(a: int, s: int) -> bool { a % s == 0 }

pub open spec fn page_of(va: int) -> int { (va - LINEAR_MAPPING_BASE_VADDR) / 4096 * 4096 }

pub tracked struct LargeRes { pub auths: Map<int, PageAuth>, pub forgotten: Forgotten }

/// What owning a `HeapSlot` means.
pub tracked struct SlotRes {
    pub mem: PointsToRaw,
    pub exposed: IsExposed,
    pub tok: GhostPointsTo<usize, SlotInfo>,
    pub large: Option<LargeRes>,
}

pub open spec fn slab_addr_ok(a: int, s: int) -> bool {
    &&& valid_slot_size(s)
    &&& aligned(a, s)
    &&& LINEAR_MAPPING_BASE_VADDR <= a
    &&& a + s <= VMALLOC_BASE_VADDR
}

impl SlotRes {
    pub open spec fn wf(self, ptr: *mut u8, info: SlotInfo) -> bool {
        let a = ptr@.addr;
        let pa = a - LINEAR_MAPPING_BASE_VADDR;
        &&& ptr@.provenance == linear_prov()
        &&& self.mem.provenance() == linear_prov()
        &&& self.exposed@ == linear_prov()
        &&& self.mem.is_range(a as int, info.spec_size() as int)
        &&& self.tok.id() == page_id(page_of(a as int))
        &&& self.tok@ == (a, info)
        &&& match info {
            SlotInfo::SlabSlot(s) => slab_addr_ok(a as int, s as int),
            SlotInfo::LargeSlot(s) => {
                &&& good_range(pa, s as int)
                &&& self.large matches Some(l) && {
                    &&& l.forgotten@ == (Range { start: pa as usize, end: (pa + s) as usize })
                    &&& forall|p: int| #[trigger] l.auths.contains_key(p) <==> is_page_of(p, pa, s as int)
                    &&& forall|p: int| #[trigger] l.auths.contains_key(p) ==> l.auths[p].id() == page_id(p)
                            && l.auths[p]@ == if p == pa { map![a => info] } else { Map::empty() }
                }
            },
        }
    }
}

proof fn lemma_page_pow2()
    ensures is_pow2(4096),
{
    reveal_with_fuel(is_pow2, 13);
}

proof fn lemma_size_mul8(s: int)
    requires valid_slot_size(s),
    ensures s % 8 == 0,
{
    let t = s as u64;
    assert(8 <= t <= 4096 && 4096u64 % t == 0 ==> t % 8 == 0) by (bit_vector);
}

proof fn lemma_aligned8(a: int, s: int)
    requires valid_slot_size(s), aligned(a, s),
    ensures a % 8 == 0,
{
    reveal(aligned);
    lemma_size_mul8(s);
    assert(a == s * (a / s)) by (nonlinear_arith) requires a % s == 0, s > 0;
    assert(s == 8 * (s / 8));
    let (x, y) = (s / 8, a / s);
    assert(a == 8 * (x * y)) by (nonlinear_arith) requires a == s * y, s == 8 * x;
}

/// Two aligned slots of one size are equal or do not overlap.
pub proof fn lemma_slots_disjoint(a: int, b: int, s: int)
    requires s > 0, aligned(a, s), aligned(b, s), a < b,
    ensures a + s <= b,
{
    reveal(aligned);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, s);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(b, s);
    let (x, y) = (a / s, b / s);
    assert(x < y) by (nonlinear_arith) requires s > 0, a == s * x, b == s * y, a < b;
    assert(s * (x + 1) <= s * y) by (nonlinear_arith) requires s > 0, x + 1 <= y;
    assert(s * (x + 1) == s * x + s) by (nonlinear_arith);
}

/// Rounding down to a slot boundary.
proof fn lemma_round_down(b: int, x: int, s: int)
    requires s > 0, aligned(b, s), b <= x,
    ensures aligned(x - x % s, s), b <= x - x % s <= x < x - x % s + s,
{
    reveal(aligned);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, s);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(b, s);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(x / s, s);
    let (q, r) = (x / s, b / s);
    assert(s * q == q * s) by (nonlinear_arith);
    assert(s * (q + 1) == s * q + s) by (nonlinear_arith);
    assert(r < q + 1) by (nonlinear_arith) requires s * r < s * (q + 1), s > 0;
    assert(s * r <= s * q) by (nonlinear_arith) requires r <= q, s > 0;
}

/// Address of slot `i`; opaque for the same reason.
#[verifier::opaque]
pub open spec fn slot_at(b: int, i: int, s: int) -> int { b + i * s }

/// Loop arithmetic of `Slab::new`: from slot `k` at offset `off` to slot `k + 1`.
proof fn lemma_step(b: int, k: int, s: int, off: int)
    requires valid_slot_size(s), b % 4096 == 0, slot_at(b, k, s) == b + off, 0 <= k, off <= 4096 - s,
    ensures
        aligned(b + off, s),
        slot_at(b, k + 1, s) == b + off + s,
        k + 1 <= 4096int / s,
{
    reveal(slot_at);
    lemma_slot_addr(b, k, s);
    let cap = 4096int / s;
    assert((k + 1) * s == k * s + s) by (nonlinear_arith);
    assert(k + 1 <= cap) by (nonlinear_arith) requires (k + 1) * s <= s * cap, s > 0;
}

/// The loop stops after exactly `4096 / s` slots, at the end of the page.
proof fn lemma_last(b: int, k: int, s: int, off: int)
    requires valid_slot_size(s), b % 4096 == 0, slot_at(b, k, s) == b + off, 4096 - s < off <= 4096, k <= 4096int / s,
    ensures k == 4096int / s, off == 4096,
{
    reveal(slot_at);
    lemma_slot_addr(b, k, s);
    let cap = 4096int / s;
    assert((k + 1) * s == k * s + s) by (nonlinear_arith);
    assert(k + 1 > cap) by (nonlinear_arith) requires (k + 1) * s > s * cap, s > 0;
    assert(cap * s == s * cap) by (nonlinear_arith);
}

proof fn lemma_slot_at(b: int, i: int, s: int)
    requires valid_slot_size(s), b % 4096 == 0, 0 <= i < 4096int / s,
    ensures aligned(slot_at(b, i, s), s), b <= slot_at(b, i, s) < b + 4096,
{
    reveal(slot_at);
    lemma_slot_addr(b, i, s);
    let cap = 4096int / s;
    assert(0 <= i * s && i * s < 4096) by (nonlinear_arith) requires 0 <= i < cap, 4096 == s * cap, s > 0;
}

proof fn lemma_pop_set(f: Seq<usize>)
    requires f.no_duplicates(), f.len() > 0,
    ensures
        f.to_set().contains(f.last()),
        f.drop_last().to_set() == f.to_set().remove(f.last()),
{
    let g = f.drop_last();
    f.to_set_ensures();
    g.to_set_ensures();
    assert(f[f.len() - 1] == f.last());
    assert forall|x: usize| g.to_set().contains(x) <==> f.to_set().contains(x) && x != f.last() by {
        if f.contains(x) && x != f.last() {
            let i = choose|i: int| 0 <= i < f.len() && f[i] == x;
            assert(g[i] == x);
        }
        if g.contains(x) {
            let i = choose|i: int| 0 <= i < g.len() && g[i] == x;
            assert(f[i] == x);
        }
    }
    assert(g.to_set() =~= f.to_set().remove(f.last()));
}

/// Pigeonhole for `dealloc`: the free slots plus one that is not free fit in the slab.
proof fn lemma_push_set(f: Seq<usize>, a: usize, all: Set<usize>)
    requires
        f.no_duplicates(), !f.contains(a), all.contains(a),
        forall|i: int| 0 <= i < f.len() ==> all.contains(#[trigger] f[i]),
    ensures
        f.push(a).to_set() == f.to_set().insert(a),
        !f.to_set().contains(a),
        f.len() + 1 <= all.len(),
{
    let g = f.push(a);
    f.to_set_ensures();
    g.to_set_ensures();
    f.unique_seq_to_set();
    assert forall|x: usize| g.to_set().contains(x) <==> f.to_set().contains(x) || x == a by {
        if f.contains(x) {
            let i = choose|i: int| 0 <= i < f.len() && f[i] == x;
            assert(g[i] == x);
        }
        assert(g[f.len() as int] == a);
    }
    assert(g.to_set() =~= f.to_set().insert(a));
    assert(f.to_set().insert(a).subset_of(all));
    vstd::set_lib::lemma_len_subset(f.to_set().insert(a), all);
}

/// `base + i * s` is aligned, for a page base.
proof fn lemma_slot_addr(base: int, i: int, s: int)
    requires valid_slot_size(s), base % 4096 == 0,
    ensures aligned(base + i * s, s), aligned(base, s), 4096 == s * (4096int / s),
{
    reveal(aligned);
    let (n, m) = (4096int / s, base / 4096);
    assert(4096 == s * n) by (nonlinear_arith) requires 4096int % s == 0, s > 0, n == 4096int / s;
    assert(base == 4096 * m);
    assert(base == s * (n * m)) by (nonlinear_arith) requires base == 4096 * m, 4096 == s * n;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(n * m, s);
    assert(base + i * s == (n * m + i) * s) by (nonlinear_arith) requires base == s * (n * m);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(n * m + i, s);
    assert(s * (n * m) == (n * m) * s) by (nonlinear_arith);
}

/// An aligned address in a page starts a slot that ends in the page.
proof fn lemma_slot_in_page(base: int, a: int, s: int)
    requires valid_slot_size(s), base % 4096 == 0, base <= a < base + 4096, aligned(a, s),
    ensures a + s <= base + 4096,
{
    lemma_slot_addr(base, 4096int / s, s);
    assert((4096int / s) * s == 4096) by (nonlinear_arith) requires 4096 == s * (4096int / s);
    lemma_slots_disjoint(a, base + 4096, s);
}

// ===========================================================================
// 3. slot.rs
// ===========================================================================

pub struct HeapSlot {
    addr: NonNull<u8>,
    info: SlotInfo,
    // CHANGED: ghost field, the permission that owning a slot stands for.
    res: Tracked<SlotRes>,
}

#[derive(Clone, Copy)]
pub enum SlotInfo { SlabSlot(usize), LargeSlot(usize) }

impl SlotInfo {
    pub open spec fn spec_size(self) -> usize {
        match self { SlotInfo::SlabSlot(s) => s, SlotInfo::LargeSlot(s) => s }
    }

    pub fn size(&self) -> (r: usize) ensures r == self.spec_size() {
        match self {
            Self::SlabSlot(size) => *size,
            Self::LargeSlot(size) => *size,
        }
    }
}

impl HeapSlot {
    pub closed spec fn ptr(self) -> *mut u8 { self.addr.as_ptr() }
    pub open spec fn va(self) -> usize { self.ptr()@.addr }
    pub closed spec fn spec_info(self) -> SlotInfo { self.info }
    pub closed spec fn mem(self) -> PointsToRaw { self.res@.mem }
    /// Validity of a slot. Only `new` (unsafe) and `alloc_large` build slots, the fields are
    /// private and the type is not Clone, so safe code cannot break it.
    pub closed spec fn wf(self) -> bool { self.res@.wf(self.addr.as_ptr(), self.info) }

    /// What `wf` gives a user of the slot.
    pub proof fn lemma_wf(tracked &self)
        requires self.wf(),
        ensures
            self.mem().is_range(self.va() as int, self.spec_info().spec_size() as int),
            self.mem().provenance() == self.ptr()@.provenance,
            self.va() + self.spec_info().spec_size() <= VMALLOC_BASE_VADDR,
            LINEAR_MAPPING_BASE_VADDR <= self.va(),
            self.spec_info() matches SlotInfo::SlabSlot(s) ==> valid_slot_size(s as int) && self.va() % s == 0,
            self.spec_info() matches SlotInfo::LargeSlot(s) ==> self.va() % 4096 == 0 && s > 0,
    {
        reveal(aligned);
    }

    /// # Safety: the pointer is a free slot of a slab or segment, `info` has its size.
    pub unsafe fn new(addr: NonNull<u8>, info: SlotInfo, Tracked(res): Tracked<SlotRes>) -> (r: Self)
        requires res.wf(addr.as_ptr(), info),
        ensures r.wf(), r.ptr() == addr.as_ptr(), r.spec_info() == info,
    {
        Self { addr, info, res: Tracked(res) }
    }

    /// `size % PAGE_SIZE == 0` is the documented panic. The second precondition is NOT
    /// documented: see `defect_alloc_large_panics`.
    pub fn alloc_large(size: usize) -> (r: Result<Self, AllocError>)
        requires
            size % 4096 == 0,
            valid_layout(size, 4096),
        ensures
            size == 0 ==> r is Err,
            r matches Ok(slot) ==> slot.wf() && slot.spec_info() == SlotInfo::LargeSlot(size),
    {
        // CHANGED: assert_eq! as a checked static assertion.
        assert(size % PAGE_SIZE == 0);
        let nframes = size / PAGE_SIZE;
        // CHANGED: the metadata closure is dropped, map_err + `?` is a match, no logging.
        let mut options = FrameAllocOptions::new();
        let (segment, Tracked(pages)) = match options.zeroed(false).alloc_segment_with(nframes) {
            Ok(s) => s,
            Err(_) => return Err(AllocError),
        };
        let (paddr_range, Tracked(forgotten)) = segment.into_raw();
        let vaddr = paddr_to_vaddr(paddr_range.start);

        let ghost pa = paddr_range.start as int;
        let ghost info = SlotInfo::LargeSlot(size);
        let tracked PageRes { mem, exposed, mut auths } = pages;
        let tracked res;
        proof {
            assert(is_page_of(pa, pa, size as int));
            assert(auths.contains_key(pa));
            let tracked mut first = auths.tracked_remove(pa);
            let tracked tok = first.insert(vaddr, info);
            assert(first@ =~= map![vaddr => info]);
            auths.tracked_insert(pa, first);
            res = SlotRes { mem, exposed, tok, large: Some(LargeRes { auths, forgotten }) };
        }
        // CHANGED: `vaddr as *mut u8` is an exposed-provenance cast.
        let ptr = with_exposed_provenance::<u8>(vaddr, Tracked(exposed));
        // CHANGED: NonNull::new(..).unwrap() as a match; the None arm is proved dead.
        let addr = match NonNull::new(ptr) { Some(p) => p, None => { assert(false); return Err(AllocError) } };
        Ok(Self { addr, info: SlotInfo::LargeSlot(size), res: Tracked(res) })
    }

    /// Aborts (documented) if the slot is not a large one.
    pub fn dealloc_large(self)
        requires self.wf(), self.spec_info() is LargeSlot,
    {
        let SlotInfo::LargeSlot(size) = self.info else {
            // CHANGED: crate::panic::abort(), proved unreachable.
            assert(false);
            return;
        };
        // CHANGED: debug_assert_eq! as static assertions.
        assert(size % PAGE_SIZE == 0);
        let start = self.paddr();
        assert(start % PAGE_SIZE == 0);
        let range = self.paddr()..self.paddr() + size;

        let tracked pages;
        let tracked f;
        proof {
            let tracked SlotRes { mem, exposed, tok, large } = self.res.get();
            let tracked LargeRes { mut auths, forgotten } = large.tracked_unwrap();
            let pa = start as int;
            assert(is_page_of(pa, pa, size as int));
            assert(auths.contains_key(pa));
            let tracked mut first = auths.tracked_remove(pa);
            first.delete_points_to(tok);
            assert(first@ =~= Map::<usize, SlotInfo>::empty());
            auths.tracked_insert(pa, first);
            pages = PageRes { mem, exposed, auths };
            f = forgotten;
        }
        // CHANGED: `drop(..)` is the explicit drop of the stub.
        unsafe { Segment::from_raw(range, Tracked(f)) }.drop(Tracked(pages));
    }

    pub fn paddr(&self) -> (r: Paddr)
        requires self.wf(),
        ensures r == self.va() - LINEAR_MAPPING_BASE_VADDR,
    {
        self.addr.as_ptr() as Vaddr - LINEAR_MAPPING_BASE_VADDR
    }

    pub fn size(&self) -> (r: usize) ensures r == self.spec_info().spec_size() {
        match self.info {
            SlotInfo::SlabSlot(size) => size,
            SlotInfo::LargeSlot(size) => size,
        }
    }

    pub fn info(&self) -> (r: SlotInfo) ensures r == self.spec_info() { self.info }

    pub fn as_ptr(&self) -> (r: *mut u8) ensures r == self.ptr() { self.addr.as_ptr() }
}

// ===========================================================================
// 4. slot_list.rs
// ===========================================================================

/// The resource of a slot while it is in a list: its first word is the next pointer.
pub tracked struct FreeSlot {
    pub next: PointsTo<usize>,
    pub rest: PointsToRaw,
    pub exposed: IsExposed,
    pub tok: GhostPointsTo<usize, SlotInfo>,
}

impl FreeSlot {
    pub open spec fn va(self) -> usize { self.tok.key() }

    pub open spec fn wf(self, s: usize) -> bool {
        let a = self.va();
        &&& slab_addr_ok(a as int, s as int)
        &&& self.exposed@ == linear_prov()
        &&& self.next.ptr()@ == (PtrData::<usize> { addr: a, provenance: linear_prov(), metadata: () })
        &&& self.next.is_init()
        &&& self.rest.provenance() == linear_prov()
        &&& self.rest.is_range(a + 8, s - 8)
        &&& self.tok.id() == page_id(page_of(a as int))
        &&& self.tok.value() == SlotInfo::SlabSlot(s)
    }
}

/// The word stored in slot `i` is the address of the slot below it, 0 at the bottom.
spec fn linked(r: Seq<FreeSlot>, i: int) -> bool {
    r[i].next.value() == if i == 0 { 0 } else { r[i - 1].va() }
}

/// A slot that is owned is not among the first `n` slots of a list.
proof fn lemma_tok_fresh(tracked tok: &mut GhostPointsTo<usize, SlotInfo>, tracked r: &Seq<FreeSlot>, n: int)
    requires
        0 <= n <= r.len(),
        old(tok).id() == page_id(page_of(old(tok).key() as int)),
        forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).tok.id() == page_id(page_of(r[i].va() as int)),
    ensures
        *final(tok) == *old(tok),
        forall|i: int| 0 <= i < n ==> (#[trigger] r[i]).va() != old(tok).key(),
    decreases n,
{
    if n > 0 {
        lemma_tok_fresh(tok, r, n - 1);
        if r[n - 1].va() == tok.key() {
            tok.disjoint(&r.tracked_borrow(n - 1).tok);
        }
    }
}

pub struct SlabSlotList<const SLOT_SIZE: usize> {
    head: Option<NonNull<u8>>,
    // CHANGED: ghost field. Bottom of the list first, head last.
    res: Tracked<Seq<FreeSlot>>,
}

impl<const SLOT_SIZE: usize> SlabSlotList<SLOT_SIZE> {
    /// Addresses in the list, head last.
    pub closed spec fn view(self) -> Seq<usize> { self.res@.map_values(|f: FreeSlot| f.va()) }

    pub closed spec fn wf(self) -> bool {
        let r = self.res@;
        &&& forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).wf(SLOT_SIZE)
        &&& forall|i: int| 0 <= i < r.len() ==> #[trigger] linked(r, i)
        &&& match self.head {
            None => r.len() == 0,
            Some(h) => r.len() > 0 && h.as_ptr()@.addr == r.last().va() && h.as_ptr()@.provenance == linear_prov(),
        }
        &&& self@.no_duplicates()
    }

    pub const fn new() -> (r: Self)
        ensures r.wf(), r@ == Seq::<usize>::empty(),
    {
        let r = Self { head: None, res: Tracked(Seq::tracked_empty()) };
        assert(r@ =~= Seq::<usize>::empty());
        r
    }

    /// The preconditions on `info` are the two documented panics.
    pub fn push(&mut self, slot: HeapSlot)
        requires
            old(self).wf(),
            slot.wf(),
            slot.spec_info() == SlotInfo::SlabSlot(SLOT_SIZE),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.push(slot.va()),
            !old(self)@.contains(slot.va()),
    {
        let slot_ptr = slot.as_ptr().with_addr(slot.as_ptr().addr().wrapping_sub(8));
        let SlotInfo::SlabSlot(slot_size) = slot.info() else {
            assert(false);  // CHANGED: panic!, proved unreachable
            return;
        };
        assert(slot_size == SLOT_SIZE);  // CHANGED: assert_eq!, static
        assert(SLOT_SIZE >= 8);  // CHANGED: const assert

        let original_head = self.head;

        // SAFETY: A pointer to a slot must not be NULL;
        self.head = Some(unsafe { NonNull::new_unchecked(slot_ptr) });

        let ghost a = slot_ptr@.addr;
        let tracked SlotRes { mem, exposed, mut tok, large } = slot.res.get();
        let tracked (word, rest) = mem.split(Set::range(a as int, a + 8));
        proof { lemma_aligned8(a as int, SLOT_SIZE as int); }
        let tracked mut next = word.into_typed::<usize>(a);
        // CHANGED: `.cast::<usize>().write(..)` is ptr_mut_write; map_or(closure) is a match.
        ptr_mut_write(
            slot_ptr as *mut usize,
            Tracked(&mut next),
            match original_head { None => 0, Some(h) => h.as_ptr() as usize },
        );

        proof {
            let r0 = self.res@;
            lemma_tok_fresh(&mut tok, self.res.borrow(), r0.len() as int);
            let tracked f = FreeSlot { next, rest, exposed, tok };
            assert(f.wf(SLOT_SIZE));
            self.res.borrow_mut().tracked_push(f);
            assert(self@ =~= old(self)@.push(a));
            assert(self.res@.last() == f);
            assert forall|i: int| 0 <= i < self.res@.len() implies #[trigger] linked(self.res@, i) by {
                if i < r0.len() { assert(linked(r0, i)); }
            }
            assert forall|i: int| 0 <= i < old(self)@.len() implies old(self)@[i] != a by {
                assert(old(self)@[i] == r0[i].va());
            }
        }
    }

    pub fn pop(&mut self) -> (r: Option<HeapSlot>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            old(self)@.len() == 0 ==> r is None && *final(self) == *old(self),
            old(self)@.len() > 0 ==> {
                &&& r matches Some(slot) && slot.wf() && slot.va() == old(self)@.last()
                        && slot.spec_info() == SlotInfo::SlabSlot(SLOT_SIZE)
                &&& final(self)@ == old(self)@.drop_last()
            },
    {
        let original_head = self.head?;

        let ghost r0 = self.res@;
        let ghost n = r0.len();
        let tracked FreeSlot { next: mut word, rest, exposed, tok } = self.res.borrow_mut().tracked_pop();
        let ghost a = tok.key();
        // The provenance of the next pointer: that of the slot below, if there is one.
        let tracked next_exposed = if n > 1 { self.res.borrow().tracked_borrow(n - 2).exposed } else { IsExposed::null() };

        // CHANGED: `.cast::<usize>().read()` is ptr_mut_read (the word becomes uninitialized,
        // which is weaker than what the original leaves); usize -> pointer is an exposed cast.
        let next = with_exposed_provenance::<u8>(
            ptr_mut_read(original_head.as_ptr() as *mut usize as *const usize, Tracked(&mut word)),
            Tracked(next_exposed),
        );

        // CHANGED: `is_null()` has no specification in vstd; compare the address.
        self.head = if next.addr() == 0 {
            None
        } else {
            Some(unsafe { NonNull::new_unchecked(next) })
        };

        let tracked mem = word.into_raw().join(rest);
        let tracked res = SlotRes { mem, exposed, tok, large: None };
        proof {
            assert(self.res@ =~= r0.drop_last());
            assert(self@ =~= old(self)@.drop_last());
            assert(old(self)@.last() == r0.last().va());
            assert(mem.dom() =~= Set::range(a as int, a + SLOT_SIZE));
            assert(linked(r0, n - 1));
            if n > 1 { assert(r0[n - 2].wf(SLOT_SIZE)); }
            assert forall|i: int| 0 <= i < n - 1 implies #[trigger] linked(self.res@, i) by { assert(linked(r0, i)); }
            assert forall|i: int, j: int| 0 <= i < n - 1 && 0 <= j < n - 1 && i != j
                implies self@[i] != self@[j] by {
                assert(old(self)@[i] == self@[i] && old(self)@[j] == self@[j]);
            }
        }
        Some(unsafe { HeapSlot::new(original_head, SlotInfo::SlabSlot(SLOT_SIZE), Tracked(res)) })
    }
}

// ===========================================================================
// 5. slab.rs
// ===========================================================================

pub type Slab<const SLOT_SIZE: usize> = UniqueFrame<Link<SlabMeta<SLOT_SIZE>>>;

pub struct SlabMeta<const SLOT_SIZE: usize> {
    free_list: SlabSlotList<SLOT_SIZE>,
    nr_allocated: u16,
    // CHANGED: ghost fields. The page this metadata was created for and its ghost slot map.
    // The real SlabMeta does not know its page: nothing ties the two together.
    base: Ghost<int>,
    auth: Tracked<Option<PageAuth>>,
}

impl<const SLOT_SIZE: usize> SlabMeta<SLOT_SIZE> {
    /// Physical address of the page whose slots this metadata manages.
    pub closed spec fn page(self) -> int { self.base@ }
    pub closed spec fn free(self) -> Seq<usize> { self.free_list@ }
    pub closed spec fn nr(self) -> int { self.nr_allocated as int }
    pub closed spec fn all_slots(self) -> Set<usize> { self.auth@->0@.dom() }
    /// Slots handed out and not yet returned.
    pub open spec fn allocated(self) -> Set<usize> { self.all_slots().difference(self.free().to_set()) }
    pub open spec fn cap() -> int { 4096int / (SLOT_SIZE as int) }

    pub open spec fn is_slot(self, a: usize) -> bool {
        let b = LINEAR_MAPPING_BASE_VADDR + self.page();
        b <= a < b + 4096 && aligned(a as int, SLOT_SIZE as int)
    }

    /// H5 is the last clause.
    pub closed spec fn wf(self) -> bool {
        &&& valid_slot_size(SLOT_SIZE as int)
        &&& good_range(self.base@, 4096)
        &&& self.free_list.wf()
        &&& self.auth@ is Some
        &&& self.auth@->0.id() == page_id(self.base@)
        &&& forall|a: usize| #[trigger] self.auth@->0@.contains_key(a) <==> self.is_slot(a)
        &&& forall|a: usize| #[trigger] self.auth@->0@.contains_key(a) ==> self.auth@->0@[a] == SlotInfo::SlabSlot(SLOT_SIZE)
        &&& self.all_slots().len() == Self::cap()
        &&& forall|i: int| 0 <= i < self.free().len() ==> self.is_slot(#[trigger] self.free()[i])
        &&& self.free().len() + self.nr_allocated == Self::cap()
    }

    /// The public reading of `wf`.
    pub proof fn lemma_wf(self)
        requires self.wf(),
        ensures
            valid_slot_size(SLOT_SIZE as int),
            good_range(self.page(), 4096),
            self.free().len() + self.nr() == Self::cap(),
            self.nr() >= 0,
            Self::cap() >= 1,
            self.free().no_duplicates(),
            self.all_slots().len() == Self::cap(),
            forall|a: usize| #[trigger] self.all_slots().contains(a) <==> self.is_slot(a),
            forall|i: int| 0 <= i < self.free().len() ==> self.all_slots().contains(#[trigger] self.free()[i]),
    {
        assert(4096int / (SLOT_SIZE as int) >= 1) by (nonlinear_arith) requires 8 <= SLOT_SIZE <= 4096;
        assert forall|i: int| 0 <= i < self.free().len() implies self.all_slots().contains(#[trigger] self.free()[i]) by {
            assert(self.is_slot(self.free()[i]));
            assert(self.auth@->0@.contains_key(self.free()[i]));
        }
    }

    pub const fn capacity(&self) -> (r: u16)
        requires valid_slot_size(SLOT_SIZE as int),
        ensures r == Self::cap(),
    {
        proof {
            let s = SLOT_SIZE as int;
            assert(0 <= 4096int / s <= 512) by (nonlinear_arith) requires 8 <= s;
        }
        (PAGE_SIZE / SLOT_SIZE) as u16
    }

    pub fn nr_allocated(&self) -> (r: u16) ensures r == self.nr() { self.nr_allocated }

    pub fn alloc(&mut self) -> (r: Result<HeapSlot, AllocError>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).page() == old(self).page(),
            final(self).all_slots() == old(self).all_slots(),
            old(self).free().len() == 0 ==> r is Err && *final(self) == *old(self),
            old(self).free().len() > 0 ==> {
                &&& r matches Ok(slot) && {
                    &&& slot.wf()
                    &&& slot.spec_info() == SlotInfo::SlabSlot(SLOT_SIZE)
                    &&& old(self).is_slot(slot.va())
                    &&& slot.va() == old(self).free().last()
                    &&& !old(self).allocated().contains(slot.va())
                    &&& final(self).allocated() == old(self).allocated().insert(slot.va())
                }
                &&& final(self).free() == old(self).free().drop_last()
                &&& final(self).nr() == old(self).nr() + 1
            },
    {
        proof { self.lemma_wf(); }
        // CHANGED: no logging.
        let Some(allocated) = self.free_list.pop() else {
            return Err(AllocError);
        };
        proof {
            let s = SLOT_SIZE as int;
            assert(4096int / s <= 512) by (nonlinear_arith) requires 8 <= s;
            let (f0, all) = (old(self).free(), old(self).all_slots());
            lemma_pop_set(f0);
            assert(all.contains(f0[f0.len() - 1]));
            assert(all.difference(f0.to_set()).insert(f0.last()) =~= all.difference(f0.to_set().remove(f0.last())));
            assert forall|i: int| 0 <= i < self.free().len() implies old(self).is_slot(#[trigger] self.free()[i]) by {
                assert(self.free()[i] == f0[i]);
            }
        }
        self.nr_allocated += 1;
        Ok(allocated)
    }
}

/// A slab is well-formed if its metadata is, and belongs to its own page.
pub open spec fn slab_wf<const S: usize>(s: Slab<S>) -> bool {
    s.m.meta.wf() && s.m.meta.page() == s.pa
}

impl<const SLOT_SIZE: usize> UniqueFrame<Link<SlabMeta<SLOT_SIZE>>> {
    /// CHANGED: the four `const { assert!(..) }` (compile-time errors) are the precondition;
    /// `PAGE_SIZE / SLOT_SIZE <= u16::MAX` follows.
    pub fn new() -> (r: Result<Self, Error>)
        requires valid_slot_size(SLOT_SIZE as int),
        ensures r matches Ok(s) ==> {
            &&& slab_wf(s)
            &&& s.m.meta.nr() == 0
            &&& s.m.meta.free().len() == 4096int / (SLOT_SIZE as int)
            &&& forall|i: int| 0 <= i < s.m.meta.free().len() ==>
                    #[trigger] s.m.meta.free()[i] == LINEAR_MAPPING_BASE_VADDR + s.pa + i * SLOT_SIZE
            &&& s.m.meta.allocated() =~= Set::empty()
        },
    {
        // CHANGED: `?` and `.unwrap()` as matches; the second Err arm is proved dead.
        let mut options = FrameAllocOptions::new();
        let (frame, Tracked(pages)) = match options.zeroed(false).alloc_frame_with(Link::new(SlabMeta::<SLOT_SIZE> {
                free_list: SlabSlotList::new(),
                nr_allocated: 0,
                base: Ghost(0),
                auth: Tracked(None),
            })) {
            Ok(f) => f,
            Err(e) => return Err(e),
        };
        let mut slab: Slab<SLOT_SIZE> = match frame.try_into() {
            Ok(u) => u,
            Err(_) => { assert(false); return Err(Error) },
        };

        let head_paddr = slab.paddr();
        let head_vaddr = paddr_to_vaddr(head_paddr);

        let ghost s = SLOT_SIZE as int;
        let ghost cap = 4096int / s;
        let ghost mut k: int = 0;
        let tracked PageRes { mut mem, exposed, mut auths } = pages;
        proof {
            assert(is_page_of(head_paddr as int, head_paddr as int, 4096));
            assert(auths.contains_key(head_paddr as int));
        }
        let tracked mut auth = auths.tracked_remove(head_paddr as int);
        proof {
            assert(slot_at(head_vaddr as int, 0, s) == head_vaddr) by { reveal(slot_at); }
            assert(cap >= 0) by (nonlinear_arith) requires cap == 4096int / s, s > 0;
        }

        // CHANGED: `for .. in (0..=PAGE_SIZE - SLOT_SIZE).step_by(SLOT_SIZE)` as a while loop
        // (no iterator specification for StepBy<RangeInclusive>).
        let mut slot_offset: usize = 0;
        while slot_offset <= PAGE_SIZE - SLOT_SIZE
            invariant
                s == SLOT_SIZE, valid_slot_size(s), cap == 4096int / s,
                0 <= k <= cap, slot_at(head_vaddr as int, k, s) == head_vaddr + slot_offset, slot_offset <= 4096,
                good_range(head_paddr as int, 4096),
                head_vaddr == LINEAR_MAPPING_BASE_VADDR + head_paddr,
                slab.pa == head_paddr,
                slab.m.meta.free_list.wf(),
                slab.m.meta.nr_allocated == 0,
                slab.m.meta.free_list@.len() == k,
                forall|i: int| 0 <= i < k ==> #[trigger] slab.m.meta.free_list@[i] == slot_at(head_vaddr as int, i, s),
                mem.is_range(head_vaddr + slot_offset, 4096 - slot_offset),
                mem.provenance() == linear_prov(),
                exposed@ == linear_prov(),
                auth.id() == page_id(head_paddr as int),
                auth@.dom().len() == k,
                forall|a: usize| #[trigger] auth@.contains_key(a) <==> head_vaddr <= a < head_vaddr + slot_offset && aligned(a as int, s),
                forall|a: usize| #[trigger] auth@.contains_key(a) ==> auth@[a] == SlotInfo::SlabSlot(SLOT_SIZE),
            decreases 4096 - slot_offset,
        {
            let ghost va = (head_vaddr + slot_offset) as usize;
            let tracked res;
            proof {
                lemma_step(head_vaddr as int, k, s, slot_offset as int);
                res = carve_slot(&mut mem, exposed, &mut auth, head_vaddr as int, va, SLOT_SIZE);
                assert(page_of(va as int) == head_paddr);
            }
            // CHANGED: exposed-provenance cast.
            let slot_ptr = unsafe {
                NonNull::new_unchecked(with_exposed_provenance::<u8>(head_vaddr + slot_offset, Tracked(exposed)))
            };
            slab.meta_mut().meta
                .free_list
                .push(unsafe { HeapSlot::new(slot_ptr, SlotInfo::SlabSlot(SLOT_SIZE), Tracked(res)) });
            slot_offset += SLOT_SIZE;
            proof { k = k + 1; }
        }

        proof {
            lemma_last(head_vaddr as int, k, s, slot_offset as int);
        }
        // Ghost bookkeeping only: record the page and its slot map.
        let m = slab.meta_mut();
        m.meta.base = Ghost(head_paddr as int);
        m.meta.auth = Tracked(Some(auth));
        proof {
            let meta = slab.m.meta;
            assert forall|i: int| 0 <= i < meta.free().len() implies meta.is_slot(#[trigger] meta.free()[i]) by {
                lemma_slot_at(head_vaddr as int, i, s);
            }
            assert forall|i: int| 0 <= i < meta.free().len() implies
                #[trigger] meta.free()[i] == LINEAR_MAPPING_BASE_VADDR + slab.pa + i * SLOT_SIZE by { reveal(slot_at); }
            lemma_none_allocated(meta);
        }
        Ok(slab)
    }

    pub fn dealloc(&mut self, slot: HeapSlot) -> (r: Result<(), AllocError>)
        requires slab_wf(*old(self)), slot.wf(),
        ensures
            slab_wf(*final(self)),
            final(self).pa == old(self).pa,
            final(self).m.meta.all_slots() == old(self).m.meta.all_slots(),
            ({
                let b = LINEAR_MAPPING_BASE_VADDR + old(self).pa;
                let (m0, m1) = (old(self).m.meta, final(self).m.meta);
                if b <= slot.va() < b + 4096 {
                    &&& r is Ok
                    &&& slot.spec_info() == SlotInfo::SlabSlot(SLOT_SIZE)
                    &&& m0.allocated().contains(slot.va())
                    &&& m1.allocated() == m0.allocated().remove(slot.va())
                    &&& m1.free() == m0.free().push(slot.va())
                    &&& m1.nr() == m0.nr() - 1
                } else {
                    r is Err && *final(self) == *old(self)
                }
            }),
    {
        // CHANGED: Range::contains as two comparisons; no logging.
        let slot_paddr = slot.paddr();
        if !(self.paddr() <= slot_paddr && slot_paddr < self.paddr() + self.size()) {
            return Err(AllocError);
        }
        let ghost a = slot.va();
        proof {
            // The slot's token and this page's map have the same id, so the slot is ours.
            slot.res.borrow().tok.agree(self.m.meta.auth.borrow().tracked_borrow());
            assert(self.m.meta.auth@->0@.contains_key(a));
        }
        assert(slot.spec_info().spec_size() == SLOT_SIZE);  // CHANGED: debug_assert_eq!, static
        self.meta_mut().meta.free_list.push(slot);
        proof {
            let m0 = old(self).m.meta;
            m0.lemma_wf();
            let (f0, all) = (m0.free(), m0.all_slots());
            lemma_push_set(f0, a, all);
            assert(all.difference(f0.to_set()).remove(a) =~= all.difference(f0.to_set().insert(a)));
            assert forall|i: int| 0 <= i < self.m.meta.free().len() implies m0.is_slot(#[trigger] self.m.meta.free()[i]) by {
                if i < f0.len() { assert(self.m.meta.free()[i] == f0[i]); }
            }
        }
        self.meta_mut().meta.nr_allocated -= 1;
        Ok(())
    }

    /// `Drop` for a slab: `on_drop` (slab.rs:47-53), then frame/unique.rs:161-168.
    /// Not asked for by H1..H6; it shows that freeing the page is safe when `slab_wf` holds.
    pub fn drop_slab(self)
        requires
            slab_wf(self),
            self.m.meta.nr() == 0,  // on_drop panics otherwise
    {
        assert(self.m.meta.nr_allocated == 0);
        let ghost meta = self.m.meta;
        let UniqueFrame { pa, m: Link { meta: SlabMeta { free_list, nr_allocated, base, auth } } } = self;
        let tracked res = reclaim(meta, free_list.res.get(), auth.get().tracked_unwrap());
        free_unique_frame(UniqueFrame { pa, m: () }, Tracked(res));
    }
}

/// With nothing allocated, the slab's resources add up to the unused page it was made from.
proof fn reclaim<const S: usize>(meta: SlabMeta<S>, tracked list: Seq<FreeSlot>, tracked auth: PageAuth)
    -> (tracked res: PageRes)
    requires meta.wf(), meta.nr() == 0, list == meta.free_list.res@, meta.auth@ == Some(auth),
    ensures res.wf(meta.page(), 4096),
{
    let pa = meta.page();
    let free = meta.free();
    lemma_reclaim_facts(meta);
    reclaim_page(list, auth, free, S, pa)
}

proof fn lemma_reclaim_facts<const S: usize>(meta: SlabMeta<S>)
    requires meta.wf(), meta.nr() == 0,
    ensures ({
        let (free, r, auth, pa) = (meta.free(), meta.free_list.res@, meta.auth@->0, meta.page());
        &&& r.len() > 0 && free.len() == r.len()
        &&& forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).va() == free[i] && r[i].wf(S)
                && page_of(r[i].va() as int) == pa
        &&& auth@.dom() == free.to_set()
        &&& forall|a: usize| #[trigger] auth@.contains_key(a) <==>
            LINEAR_MAPPING_BASE_VADDR + pa <= a < LINEAR_MAPPING_BASE_VADDR + pa + 4096 && aligned(a as int, S as int)
    }),
{
    let (free, r) = (meta.free(), meta.free_list.res@);
    lemma_none_allocated(meta);
    assert(free.len() == r.len());
    meta.lemma_wf();
    assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i]).va() == free[i] && r[i].wf(S)
        && page_of(r[i].va() as int) == meta.page() by {
        assert(meta.is_slot(free[i]));
    }
}

proof fn reclaim_page(tracked list: Seq<FreeSlot>, tracked auth: PageAuth, free: Seq<usize>, s: usize, pa: int)
    -> (tracked res: PageRes)
    requires
        valid_slot_size(s as int), good_range(pa, 4096),
        list.len() > 0, free.len() == list.len(),
        forall|i: int| 0 <= i < list.len() ==> (#[trigger] list[i]).va() == free[i] && list[i].wf(s)
            && page_of(list[i].va() as int) == pa,
        auth.id() == page_id(pa),
        auth@.dom() == free.to_set(),
        forall|a: usize| #[trigger] auth@.contains_key(a) <==>
            LINEAR_MAPPING_BASE_VADDR + pa <= a < LINEAR_MAPPING_BASE_VADDR + pa + 4096 && aligned(a as int, s as int),
    ensures res.wf(pa, 4096),
{
    let (l0, all) = (list, auth@.dom());
    let tracked mut auth = auth;
    let tracked (mem, exposed) = join_slots(list, &mut auth, s, pa);
    assert forall|x: usize| !auth@.contains_key(x) by {
        if all.contains(x) {
            free.to_set_ensures();
            assert(free.contains(x));
            let i = choose|i: int| 0 <= i < free.len() && free[i] == x;
            assert(l0[i].va() == x);
        }
    }
    assert(auth@ =~= Map::<usize, SlotInfo>::empty());
    assert forall|x: int| #[trigger] mem.dom().contains(x) <==>
        exists|i: int| 0 <= i < free.len() && #[trigger] free[i] <= x < free[i] + s by {
        if mem.dom().contains(x) {
            let i = choose|i: int| 0 <= i < l0.len() && (#[trigger] l0[i]).va() <= x < l0[i].va() + s;
            assert(free[i] <= x < free[i] + s);
        }
        if exists|i: int| 0 <= i < free.len() && #[trigger] free[i] <= x < free[i] + s {
            let i = choose|i: int| 0 <= i < free.len() && #[trigger] free[i] <= x < free[i] + s;
            assert(l0[i].va() <= x < l0[i].va() + s);
        }
    }
    assert forall|a: usize| #[trigger] all.contains(a) <==> free.contains(a) by { free.to_set_ensures(); }
    lemma_cover(mem.dom(), free, all, LINEAR_MAPPING_BASE_VADDR + pa, s as int);
    let tracked mut auths = Map::<int, PageAuth>::tracked_empty();
    auths.tracked_insert(pa, auth);
    PageRes { mem, exposed, auths }
}

proof fn lemma_none_allocated<const S: usize>(m: SlabMeta<S>)
    requires m.wf(), m.nr() == 0,
    ensures m.free().to_set() == m.all_slots(), m.allocated() =~= Set::<usize>::empty(),
{
    m.lemma_wf();
    let f = m.free();
    f.to_set_ensures();
    f.unique_seq_to_set();
    assert(f.to_set().subset_of(m.all_slots()));
    assert forall|x: usize| #[trigger] m.all_slots().contains(x) implies f.to_set().contains(x) by {
        if !f.to_set().contains(x) {
            assert(f.to_set().insert(x).subset_of(m.all_slots()));
            vstd::set_lib::lemma_len_subset(f.to_set().insert(x), m.all_slots());
        }
    }
    assert(f.to_set() =~= m.all_slots());
}

/// One step of `Slab::new`: cuts the slot at `va` off the front of the rest of the page and
/// records it in the page's map.
proof fn carve_slot(tracked mem: &mut PointsToRaw, tracked exposed: IsExposed, tracked auth: &mut PageAuth,
    b: int, va: usize, s: usize) -> (tracked res: SlotRes)
    requires
        valid_slot_size(s as int),
        b % 4096 == 0, LINEAR_MAPPING_BASE_VADDR <= b, b + 4096 <= VMALLOC_BASE_VADDR,
        b <= va, va + s <= b + 4096, aligned(va as int, s as int),
        old(mem).is_range(va as int, b + 4096 - va),
        old(mem).provenance() == linear_prov(),
        exposed@ == linear_prov(),
        old(auth).id() == page_id(page_of(va as int)),
        forall|a: usize| #[trigger] old(auth)@.contains_key(a) <==> b <= a < va && aligned(a as int, s as int),
        forall|a: usize| #[trigger] old(auth)@.contains_key(a) ==> old(auth)@[a] == SlotInfo::SlabSlot(s),
    ensures
        forall|p: *mut u8| p@.addr == va && p@.provenance == linear_prov() ==> #[trigger] res.wf(p, SlotInfo::SlabSlot(s)),
        final(mem).is_range(va + s, b + 4096 - va - s),
        final(mem).provenance() == linear_prov(),
        final(auth).id() == old(auth).id(),
        final(auth)@.dom().len() == old(auth)@.dom().len() + 1,
        forall|a: usize| #[trigger] final(auth)@.contains_key(a) <==> b <= a < va + s && aligned(a as int, s as int),
        forall|a: usize| #[trigger] final(auth)@.contains_key(a) ==> final(auth)@[a] == SlotInfo::SlabSlot(s),
{
    let tracked mut taken = PointsToRaw::empty(linear_prov());
    vstd::modes::tracked_swap(&mut taken, mem);
    let tracked (slot_mem, rest) = taken.split(Set::range(va as int, va + s));
    *mem = rest;
    assert(mem.dom() =~= Set::range(va + s, b + 4096));
    let ghost auth0 = auth@;
    assert(!auth0.contains_key(va));
    let tracked tok = auth.insert(va, SlotInfo::SlabSlot(s));
    assert(auth@.dom() =~= auth0.dom().insert(va));
    assert forall|a: usize| #[trigger] auth@.contains_key(a) <==> b <= a < va + s && aligned(a as int, s as int) by {
        if b <= a < va + s && aligned(a as int, s as int) && a != va {
            if a > va { lemma_slots_disjoint(va as int, a as int, s as int); }
            assert(auth0.contains_key(a));
        }
    }
    SlotRes { mem: slot_mem, exposed, tok, large: None }
}

/// The slots of a page, each `s` bytes, cover exactly the page.
proof fn lemma_cover(d: Set<int>, free: Seq<usize>, all: Set<usize>, b: int, s: int)
    requires
        valid_slot_size(s), b % 4096 == 0, 0 <= b, b + 4096 <= VMALLOC_BASE_VADDR,
        forall|a: usize| #[trigger] all.contains(a) <==> b <= a < b + 4096 && aligned(a as int, s),
        forall|a: usize| #[trigger] all.contains(a) <==> free.contains(a),
        forall|x: int| #[trigger] d.contains(x) <==>
            exists|i: int| 0 <= i < free.len() && #[trigger] free[i] <= x < free[i] + s,
    ensures d =~= Set::range(b, b + 4096),
{
    assert forall|x: int| b <= x < b + 4096 implies d.contains(x) by {
        let a = x - x % s;
        lemma_slot_addr(b, 0, s);
        lemma_round_down(b, x, s);
        assert(all.contains(a as usize));
        let i = choose|i: int| 0 <= i < free.len() && free[i] == a as usize;
        assert(free[i] <= x < free[i] + s);
    }
    assert forall|x: int| d.contains(x) implies b <= x < b + 4096 by {
        let i = choose|i: int| 0 <= i < free.len() && #[trigger] free[i] <= x < free[i] + s;
        assert(all.contains(free[i]));
        lemma_slot_in_page(b, free[i] as int, s);
    }
}

/// Joins the memory of all free slots and removes their tokens from the page's map.
proof fn join_slots(tracked list: Seq<FreeSlot>, tracked auth: &mut PageAuth, s: usize, pa: int)
    -> (tracked r: (PointsToRaw, IsExposed))
    requires
        list.len() > 0,
        old(auth).id() == page_id(pa),
        forall|i: int| 0 <= i < list.len() ==> (#[trigger] list[i]).wf(s) && page_of(list[i].va() as int) == pa,
    ensures
        r.0.provenance() == linear_prov(),
        r.1@ == linear_prov(),
        forall|x: int| #[trigger] r.0.dom().contains(x) <==>
            exists|i: int| 0 <= i < list.len() && (#[trigger] list[i]).va() <= x < list[i].va() + s,
        final(auth).id() == old(auth).id(),
        forall|a: usize| #[trigger] final(auth)@.contains_key(a) <==>
            old(auth)@.contains_key(a) && !(exists|i: int| 0 <= i < list.len() && (#[trigger] list[i]).va() == a),
    decreases list.len(),
{
    let ghost l0 = list;
    let n = list.len() as int;
    assert(l0[n - 1].wf(s));
    let tracked mut list = list;
    let tracked FreeSlot { mut next, rest, exposed, tok } = list.tracked_pop();
    let ghost a = tok.key();
    next.leak_contents();
    let tracked mem = next.into_raw().join(rest);
    assert(mem.dom() =~= Set::range(a as int, a + s));
    auth.delete_points_to(tok);
    let ghost auth1 = auth@;
    if n == 1 {
        assert forall|x: int| #[trigger] mem.dom().contains(x) <==>
            exists|i: int| 0 <= i < l0.len() && (#[trigger] l0[i]).va() <= x < l0[i].va() + s by {
            if mem.dom().contains(x) { assert(l0[0].va() <= x < l0[0].va() + s); }
        }
        assert(l0[0].va() == a);
        (mem, exposed)
    } else {
        assert forall|i: int| 0 <= i < list.len() implies (#[trigger] list[i]).wf(s) && page_of(list[i].va() as int) == pa by {
            assert(list[i] == l0[i]);
        }
        let tracked (m2, e2) = join_slots(list, auth, s, pa);
        let tracked m = m2.join(mem);
        assert forall|x: int| #[trigger] m.dom().contains(x) <==>
            exists|i: int| 0 <= i < l0.len() && (#[trigger] l0[i]).va() <= x < l0[i].va() + s by {
            if m2.dom().contains(x) {
                let i = choose|i: int| 0 <= i < list.len() && (#[trigger] list[i]).va() <= x < list[i].va() + s;
                assert(l0[i].va() <= x < l0[i].va() + s);
            }
            if mem.dom().contains(x) { assert(l0[n - 1].va() <= x < l0[n - 1].va() + s); }
            if exists|i: int| 0 <= i < l0.len() && (#[trigger] l0[i]).va() <= x < l0[i].va() + s {
                let i = choose|i: int| 0 <= i < l0.len() && (#[trigger] l0[i]).va() <= x < l0[i].va() + s;
                if i < n - 1 { assert(list[i].va() <= x < list[i].va() + s); }
            }
        }
        assert forall|b: usize| #[trigger] auth@.contains_key(b) <==>
            old(auth)@.contains_key(b) && !(exists|i: int| 0 <= i < l0.len() && (#[trigger] l0[i]).va() == b) by {
            if exists|i: int| 0 <= i < l0.len() && (#[trigger] l0[i]).va() == b {
                let i = choose|i: int| 0 <= i < l0.len() && (#[trigger] l0[i]).va() == b;
                if i < n - 1 { assert(list[i].va() == b); }
            }
            if exists|i: int| 0 <= i < list.len() && (#[trigger] list[i]).va() == b {
                let i = choose|i: int| 0 <= i < list.len() && (#[trigger] list[i]).va() == b;
                assert(l0[i].va() == b);
            }
            if old(auth)@.contains_key(b) && !auth1.contains_key(b) { assert(l0[n - 1].va() == b); }
        }
        (m, e2)
    }
}

// ===========================================================================
// 6. Clients and defect witnesses
// ===========================================================================

/// The user of a slot may write to it: here its first word.
pub fn write_word(slot: HeapSlot, v: usize) -> (r: HeapSlot)
    requires slot.wf(), slot.spec_info().spec_size() >= 8, slot.va() % 8 == 0,
    ensures r.wf(), r.ptr() == slot.ptr(), r.spec_info() == slot.spec_info(),
{
    let HeapSlot { addr, info, res: Tracked(res) } = slot;
    let ghost a = addr.as_ptr()@.addr;
    let tracked SlotRes { mem, exposed, tok, large } = res;
    let tracked (word, rest) = mem.split(Set::range(a as int, a + 8));
    let tracked mut word = word.into_typed::<usize>(a);
    ptr_mut_write(addr.as_ptr() as *mut usize, Tracked(&mut word), v);
    let got = *ptr_ref(addr.as_ptr() as *mut usize as *const usize, Tracked(&word));
    assert(got == v);
    let tracked mem2;
    proof {
        word.leak_contents();
        mem2 = word.into_raw().join(rest);
        assert(mem2.dom() =~= mem.dom());
    }
    HeapSlot { addr, info, res: Tracked(SlotRes { mem: mem2, exposed, tok, large }) }
}

/// Allocates every slot of a slab, writes to all of them, frees them, allocates again,
/// frees again and drops the slab. Shows that the invariant is satisfiable.
pub fn client_all_slots<const S: usize>()
    requires valid_slot_size(S as int),
{
    let mut slab = match Slab::<S>::new() { Ok(s) => s, Err(_) => return };
    let ghost cap = 4096int / (S as int);
    let ghost pa = slab.pa;
    let mut v: Vec<HeapSlot> = Vec::new();
    proof { slab.m.meta.lemma_wf(); }
    let n = slab.meta().meta.capacity();
    let mut i: u16 = 0;
    while i < n
        invariant
            n == cap, cap == 4096int / (S as int), i <= n, v@.len() == i,
            slab_wf(slab), slab.pa == pa,
            slab.m.meta.nr() == i,
            slab.m.meta.free().len() == cap - i,
            forall|j: int| 0 <= j < v@.len() ==> (#[trigger] v@[j]).wf() && slab.m.meta.allocated().contains(v@[j].va())
                && slab.m.meta.is_slot(v@[j].va()) && v@[j].spec_info() == SlotInfo::SlabSlot(S),
            forall|j: int, k: int| 0 <= j < k < v@.len() ==> (#[trigger] v@[j]).va() != (#[trigger] v@[k]).va(),
        decreases n - i,
    {
        match slab.meta_mut().meta.alloc() {
            Ok(slot) => {
                proof { slot.lemma_wf(); reveal(aligned); lemma_aligned8(slot.va() as int, S as int); }
                let slot = write_word(slot, 0x1234);
                v.push(slot);
            },
            Err(_) => { assert(false); },
        }
        i += 1;
    }
    // Full: the next allocation fails.
    let r = slab.meta_mut().meta.alloc();
    assert(r is Err);
    // The slots do not overlap.
    assert forall|j: int, k: int| 0 <= j < v@.len() && 0 <= k < v@.len() && j != k implies
        (#[trigger] v@[j]).va() + S <= (#[trigger] v@[k]).va() || v@[k].va() + S <= v@[j].va() by {
        let (a, b) = (v@[j].va() as int, v@[k].va() as int);
        assert(slab.m.meta.is_slot(v@[j].va()) && slab.m.meta.is_slot(v@[k].va()));
        if j < k { assert(v@[j].va() != v@[k].va()); } else { assert(v@[k].va() != v@[j].va()); }
        if a < b { lemma_slots_disjoint(a, b, S as int); } else { lemma_slots_disjoint(b, a, S as int); }
    }
    while i > 0
        invariant
            cap == 4096int / (S as int), i <= cap, v@.len() == i,
            slab_wf(slab), slab.pa == pa,
            slab.m.meta.nr() == i,
            forall|j: int| 0 <= j < v@.len() ==> (#[trigger] v@[j]).wf() && slab.m.meta.is_slot(v@[j].va()),
        decreases i,
    {
        let ghost v0 = v@;
        let slot = v.pop().unwrap();
        assert(slot == v0[i - 1]);
        let r = slab.dealloc(slot);
        assert(r is Ok);
        i -= 1;
    }
    proof { slab.m.meta.lemma_wf(); }
    assert(slab.m.meta.free().len() == cap);
    match slab.meta_mut().meta.alloc() {
        Ok(slot) => { let r = slab.dealloc(slot); assert(r is Ok); },
        Err(_) => { assert(false); },
    }
    slab.drop_slab();
}

pub fn client_sizes() {
    client_all_slots::<8>();
    client_all_slots::<64>();
    client_all_slots::<2048>();
    client_all_slots::<4096>();
}

/// A slot of another slab is rejected, whatever its size.
pub fn client_foreign<const S: usize, const T: usize>(a: &mut Slab<S>, slot: HeapSlot)
    requires
        slab_wf(*old(a)), slot.wf(), slot.spec_info() == SlotInfo::SlabSlot(T), T != S,
    ensures *final(a) == *old(a),
{
    let r = a.dealloc(slot);
    assert(r is Err);
}

pub fn client_large() {
    proof { lemma_page_pow2(); }
    if let Ok(slot) = HeapSlot::alloc_large(3 * 4096) {
        proof { slot.lemma_wf(); }
        let slot = write_word(slot, 7);
        slot.dealloc_large();
    }
    let r = HeapSlot::alloc_large(0);
    assert(r is Err);
}

/// DEFECT 1 (known upstream as asterinas#4252). `meta_mut` is safe and gives `&mut SlabMeta`, so safe
/// code can exchange the metadata of two slabs. Both metadata stay valid but neither slab is.
/// A slot allocated from `a` then lies in the page of `b`, while `b` counts no allocated slot:
/// dropping `b` does not panic and frees the page under the live slot.
pub fn defect_swap<const S: usize>(a: &mut Slab<S>, b: &mut Slab<S>) -> (r: HeapSlot)
    requires
        slab_wf(*old(a)), slab_wf(*old(b)), old(a).pa != old(b).pa,
        old(a).m.meta.nr() == 0, old(b).m.meta.nr() == 0,
    ensures
        r.wf(),
        LINEAR_MAPPING_BASE_VADDR + final(b).pa <= r.va() < LINEAR_MAPPING_BASE_VADDR + final(b).pa + 4096,
        final(b).m.meta.nr() == 0,
        final(a).m.meta.wf() && final(b).m.meta.wf(),
        !slab_wf(*final(a)) && !slab_wf(*final(b)),
{
    core::mem::swap(&mut a.meta_mut().meta, &mut b.meta_mut().meta);
    proof { a.m.meta.lemma_wf(); }
    match a.meta_mut().meta.alloc() {
        Ok(slot) => slot,
        Err(e) => { assert(false); loop invariant false decreases 0int { } },
    }
}

/// DEFECT 2. `alloc_large(1 << 63)`: a multiple of the page size, so the documented panic does
/// not apply, but `Layout::from_size_align(1 << 63, 4096)` is an error and is unwrapped
/// (frame/allocator.rs:90). Every multiple of the page size from 2^63 on behaves like this.
pub proof fn defect_alloc_large_panics(size: usize)
    requires size % 4096 == 0,
    ensures
        valid_layout(size, 4096) <==> size < 0x8000_0000_0000_0000,
        0x8000_0000_0000_0000usize % 4096 == 0,
        !valid_layout(0x8000_0000_0000_0000, 4096),
{
    lemma_page_pow2();
}

} // verus!
fn main() {}
