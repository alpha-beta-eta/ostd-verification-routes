// Extracted Verus model of Asterinas OSTD `ostd/src/mm/heap/` at commit
// 2912c5390 (MPL-2.0 upstream). Model written for the unsafe-verus blind trial.
//
// Scope: slot.rs, slot_list.rs, slab.rs, mod.rs (AllocDispatch).  OSTD frame
// APIs, the linear mapping and the GlobalAlloc caller are replaced by the
// trusted contracts marked `[TRUSTED-*]` below.  Every `requires` added to an
// executable function is tagged with the Safety clause / UB rule it serves.
//
// Pointer permissions: a free slab slot is represented by a vstd
// `PointsTo<usize>` for its first `size_of::<usize>()` bytes (the only bytes
// the heap code touches); a large slot by an opaque token standing for a
// forgotten `Segment<LargeAllocFrameMeta>`.
#![allow(unused_imports, dead_code, unused_variables)]
#![feature(sized_hierarchy)]

use vstd::prelude::*;
use vstd::raw_ptr::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::set_lib::*;
use vstd::seq_lib::*;

use core::ptr::NonNull;

verus! {

global layout usize is size == 8, align == 8;

pub const PAGE_SIZE: usize = 4096;

/// [TRUSTED-KSPACE] x86-64 `LINEAR_MAPPING_BASE_VADDR` (4-level paging) and an
/// upper bound on physical addresses covered by the linear mapping
/// (`paddr_to_vaddr` only `debug_assert!`s this bound).
pub const LINEAR_MAPPING_BASE_VADDR: usize = 0xffff_8000_0000_0000;
pub const MAX_PADDR: usize = 0x0000_4000_0000_0000;

pub struct AllocError;

/// [TRUSTED-PANIC] `panic!`/`abort` never returns.  Panics are not UB; vstd's
/// own `panic!` spec is `requires false` (panic-freedom), which would turn every
/// panicking branch into a precondition, so panicking branches call this.
#[verifier::external_body]
fn diverge() ensures false { panic!() }

/// [TRUSTED-STD] `<*mut T>::is_null` (core docs, Rust 1.100: "Returns `true`
/// if the pointer is null"; for unsized pointees only the data address is
/// considered).  Not specified by this vstd build.
pub assume_specification<T: core::marker::PointeeSized>[ <*mut T>::is_null ](p: *mut T) -> (r: bool)
    ensures r == (p@.addr == 0);

// ---------------------------------------------------------------------------
// slot.rs
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
pub enum SlotInfo {
    SlabSlot(usize),
    LargeSlot(usize),
}

impl SlotInfo {
    pub open spec fn spec_size(self) -> usize {
        match self {
            SlotInfo::SlabSlot(s) => s,
            SlotInfo::LargeSlot(s) => s,
        }
    }

    /// slot.rs:54
    pub fn size(&self) -> (r: usize)
        ensures r == self.spec_size(),
    {
        match self {
            Self::SlabSlot(size) => *size,
            Self::LargeSlot(size) => *size,
        }
    }
}

/// [TRUSTED-SEGMENT] Ghost stand-in for "a forgotten
/// `Segment<LargeAllocFrameMeta>` with physical range `start()..end()`"
/// (produced by `Segment::into_raw`, consumed by `Segment::from_raw`).
#[verifier::external_body]
pub tracked struct LargeSegToken {
    _p: (),
}

impl LargeSegToken {
    pub uninterp spec fn start(&self) -> usize;
    pub uninterp spec fn end(&self) -> usize;
}

/// Ghost ownership carried by a `HeapSlot`.
pub enum SlotPerm {
    Slab { pt: PointsTo<usize> },
    Large { seg: LargeSegToken },
}

pub open spec fn in_linear(addr: usize) -> bool {
    LINEAR_MAPPING_BASE_VADDR <= addr < LINEAR_MAPPING_BASE_VADDR + MAX_PADDR
}

pub open spec fn slab_pt_ok(addr: *mut u8, pt: PointsTo<usize>) -> bool {
    &&& pt.ptr()@.addr == addr@.addr
    &&& pt.ptr()@.provenance == addr@.provenance
}

/// Safety clause of `HeapSlot::new` (slot.rs:66-72), made precise:
///  S1 "the pointer must be a free slot in a Slab, or a free slot in a Segment";
///  S2 "the slot must have a size that matches the slot size of the slab or
///      segment respectively";
///  plus the documented alignment guarantees of `HeapSlot` (slot.rs:18-19).
/// The variant of `info` must agree with where the slot comes from, because
/// `dealloc_large` (slot.rs:113-127) relies on `LargeSlot` => forgotten segment.
pub open spec fn slot_ok(addr: *mut u8, info: SlotInfo, perm: SlotPerm) -> bool {
    &&& addr@.addr != 0
    &&& in_linear(addr@.addr)
    &&& match info {
        SlotInfo::SlabSlot(s) => {
            &&& perm matches SlotPerm::Slab { pt } && slab_pt_ok(addr, pt)
            &&& 8 <= s
            &&& addr@.addr % s == 0
        },
        SlotInfo::LargeSlot(s) => {
            &&& perm matches SlotPerm::Large { seg } && {
                &&& seg.start() + LINEAR_MAPPING_BASE_VADDR == addr@.addr
                &&& seg.end() == seg.start() + s
                &&& seg.start() < seg.end()
            }
            &&& addr@.addr % PAGE_SIZE == 0
        },
    }
}

pub struct HeapSlot {
    addr: NonNull<u8>,
    info: SlotInfo,
    perm: Tracked<SlotPerm>,
}

impl HeapSlot {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        slot_ok(self.addr.as_ptr(), self.info, self.perm@)
    }

    pub closed spec fn spec_ptr(&self) -> *mut u8 {
        self.addr.as_ptr()
    }

    pub closed spec fn spec_info(&self) -> SlotInfo {
        self.info
    }

    pub closed spec fn spec_perm(&self) -> SlotPerm {
        self.perm@
    }

    pub proof fn lemma_inv(tracked &self)
        ensures slot_ok(self.spec_ptr(), self.spec_info(), self.spec_perm()),
    {
        use_type_invariant(self);
    }

    /// slot.rs:73.  `perm` is a ghost-only parameter (erased).
    pub unsafe fn new(addr: NonNull<u8>, info: SlotInfo, perm: Tracked<SlotPerm>) -> (r: Self)
        requires
            slot_ok(addr.as_ptr(), info, perm@),  // S1, S2
        ensures
            r.spec_ptr() == addr.as_ptr(),
            r.spec_info() == info,
            r.spec_perm() == perm@,
    {
        Self { addr, info, perm }
    }

    /// slot.rs:79 `alloc_large`.  The frame allocation, `into_raw` and
    /// `paddr_to_vaddr` are folded into [TRUSTED-FRAME] `alloc_large_segment`.
    pub fn alloc_large(size: usize) -> (r: Result<Self, AllocError>)
        ensures r matches Ok(s) ==> s.spec_info() == SlotInfo::LargeSlot(size),
    {
        if size % PAGE_SIZE != 0 {
            /* `assert_eq!` panics; panics are modeled by `diverge`.
             * Origin Rust: assert_eq!(size % PAGE_SIZE, 0);
             */
            diverge();
        }
        let nframes = size / PAGE_SIZE;
        /* Frame allocation + `Segment::into_raw` + `paddr_to_vaddr` are OSTD
         * internals outside the target; replaced by a trusted contract.
         * Origin Rust: let segment = FrameAllocOptions::new().zeroed(false)
         *     .alloc_segment_with(nframes, |_| LargeAllocFrameMeta).map_err(..)?;
         * let paddr_range = segment.into_raw();
         * let vaddr = paddr_to_vaddr(paddr_range.start);
         */
        let (start, Tracked(seg)) = match alloc_large_segment(nframes) {
            Some(x) => x,
            None => { return Err(AllocError); },
        };
        let vaddr = start + LINEAR_MAPPING_BASE_VADDR;
        let p: *mut u8 = vaddr_to_ptr(vaddr);
        /* `NonNull::new(..).unwrap()`: `unwrap` on `None` would panic; vaddr is
         * proved non-zero so we use `new_unchecked` with its vstd precondition.
         * Origin Rust: addr: NonNull::new(vaddr as *mut u8).unwrap(),
         */
        let addr = unsafe { NonNull::new_unchecked(p) };
        proof { lemma_page_mod(start); }
        Ok(Self { addr, info: SlotInfo::LargeSlot(size), perm: Tracked(SlotPerm::Large { seg }) })
    }

    /// slot.rs:113 `dealloc_large`.
    pub fn dealloc_large(self) {
        proof { use_type_invariant(&self); }
        let size = match self.info {
            SlotInfo::LargeSlot(size) => size,
            SlotInfo::SlabSlot(_) => {
                /* Origin Rust: crate::error!(..); crate::panic::abort(); */
                diverge();
                0
            },
        };
        let start = self.paddr();
        let end = start + size;
        let tracked seg = match self.perm.get() {
            SlotPerm::Large { seg } => seg,
            SlotPerm::Slab { pt } => proof_from_false(),
        };
        // SAFETY (slot.rs:125): "The segment was once forgotten when allocated."
        segment_from_raw_and_drop(start, end, Tracked(seg));
    }

    /// slot.rs:130
    pub fn paddr(&self) -> (r: usize)
        ensures r == self.spec_ptr()@.addr - LINEAR_MAPPING_BASE_VADDR,
    {
        proof { use_type_invariant(self); }
        self.addr.as_ptr() as usize - LINEAR_MAPPING_BASE_VADDR
    }

    /// slot.rs:135
    pub fn size(&self) -> (r: usize)
        ensures r == self.spec_info().spec_size(),
    {
        match self.info {
            SlotInfo::SlabSlot(size) => size,
            SlotInfo::LargeSlot(size) => size,
        }
    }

    /// slot.rs:143
    pub fn info(&self) -> (r: SlotInfo)
        ensures r == self.spec_info(),
    {
        self.info
    }

    /// slot.rs:148
    pub fn as_ptr(&self) -> (r: *mut u8)
        ensures r == self.spec_ptr(),
    {
        self.addr.as_ptr()
    }

    /// Ghost-only accessor used by the model to move the permission out of a
    /// consumed slot (no runtime effect).
    fn into_perm(self) -> (r: Tracked<SlotPerm>)
        ensures r@ == self.spec_perm(),
    {
        self.perm
    }
}

proof fn lemma_page_mod(start: usize)
    requires start % PAGE_SIZE == 0,
    ensures (start + LINEAR_MAPPING_BASE_VADDR) % (PAGE_SIZE as int) == 0,
{
    assert(LINEAR_MAPPING_BASE_VADDR as int % 4096 == 0);
}

/// [TRUSTED-FRAME] `FrameAllocOptions::alloc_segment_with` + `into_raw`
/// (returns `Err` for `nframes == 0`, see allocator.rs:87).
#[verifier::external_body]
fn alloc_large_segment(nframes: usize) -> (r: Option<(usize, Tracked<LargeSegToken>)>)
    ensures
        r matches Some((start, seg)) ==> {
            &&& nframes > 0
            &&& start % PAGE_SIZE == 0
            &&& start + nframes * PAGE_SIZE <= MAX_PADDR
            &&& seg@.start() == start
            &&& seg@.end() == start + nframes * PAGE_SIZE
        },
{
    unimplemented!()
}

/// [TRUSTED-SEGMENT] `drop(Segment::<LargeAllocFrameMeta>::from_raw(start..end))`.
/// Safety of `Segment::from_raw` (segment.rs:134-143): the range must be a
/// forgotten `Segment` of type `M`, and non-empty.
#[verifier::external_body]
fn segment_from_raw_and_drop(start: usize, end: usize, seg: Tracked<LargeSegToken>)
    requires
        seg@.start() == start,
        seg@.end() == end,
        start < end,
{
}

/// [TRUSTED-KSPACE] `vaddr as *mut u8` for a linear-mapping address: an
/// integer-to-pointer cast whose (exposed) provenance is the one the frame
/// contracts hand out.  Only used where the model needs a pointer without a
/// permission (large slots).
#[verifier::external_body]
fn vaddr_to_ptr(vaddr: usize) -> (r: *mut u8)
    ensures r@.addr == vaddr,
{
    unimplemented!()
}

// ---------------------------------------------------------------------------
// slot_list.rs
// ---------------------------------------------------------------------------

pub struct SlabSlotList<const SLOT_SIZE: usize> {
    head: Option<NonNull<u8>>,
    /// Ghost: addresses of the slots in list order.
    addrs: Ghost<Seq<usize>>,
    /// Ghost: permission for the first word of every listed slot.
    perms: Tracked<Map<usize, PointsTo<usize>>>,
    /// Ghost: exposure tokens for listed slots whose address was stored as a
    /// `usize` (`h.as_ptr() as usize` exposes provenance).
    exposed: Tracked<Map<usize, IsExposed>>,
}

impl<const SLOT_SIZE: usize> SlabSlotList<SLOT_SIZE> {
    pub closed spec fn view(&self) -> Seq<usize> {
        self.addrs@
    }

    #[verifier::opaque]
    pub closed spec fn wf(&self) -> bool {
        let s = self.addrs@;
        &&& 8 <= SLOT_SIZE
        &&& s.no_duplicates()
        &&& forall|a: usize| #[trigger] self.perms@.contains_key(a) <==> s.contains(a)
        &&& forall|i: int| 0 <= i < s.len() ==> {
            let a = #[trigger] s[i];
            let pt = self.perms@[a];
            &&& a != 0
            &&& in_linear(a)
            &&& a % SLOT_SIZE == 0
            &&& pt.ptr()@.addr == a
            &&& pt.is_init()
            &&& pt.value() == if i + 1 < s.len() { s[i + 1] } else { 0usize }
        }
        &&& forall|i: int| 1 <= i < s.len() ==> {
            &&& self.exposed@.contains_key(#[trigger] s[i])
            &&& self.exposed@[s[i]]@ == self.perms@[s[i]].ptr()@.provenance
        }
        &&& match self.head {
            None => s.len() == 0,
            Some(h) => {
                &&& s.len() > 0
                &&& h.as_ptr()@.addr == s[0]
                &&& h.as_ptr()@.provenance == self.perms@[s[0]].ptr()@.provenance
            },
        }
    }

    /// Facts about listed slots that clients (slab.rs) need.
    pub proof fn lemma_wf_facts(&self)
        requires self.wf(),
        ensures
            self@.no_duplicates(),
            forall|i: int| 0 <= i < self@.len() ==> (#[trigger] self@[i]) % SLOT_SIZE == 0,
    {
        reveal(SlabSlotList::wf);
    }

    /// slot_list.rs:34
    pub const fn new() -> (r: Self)
        requires 8 <= SLOT_SIZE,  // const assert in `push` (slot_list.rs:53)
        ensures r.wf(), r@ == Seq::<usize>::empty(),
    {
        let r = Self {
            head: None,
            addrs: Ghost(Seq::empty()),
            perms: Tracked(Map::tracked_empty()),
            exposed: Tracked(Map::tracked_empty()),
        };
        proof { reveal(SlabSlotList::wf); }
        r
    }

    /// slot_list.rs:46
    pub fn push(&mut self, slot: HeapSlot)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            slot.spec_info() == SlotInfo::SlabSlot(SLOT_SIZE),
            final(self)@ == seq![slot.spec_ptr()@.addr].add(old(self)@),
    {
        proof { use_type_invariant(&slot); reveal(SlabSlotList::wf); }
        let slot_ptr = slot.as_ptr();
        let slot_size = match slot.info() {
            SlotInfo::SlabSlot(slot_size) => slot_size,
            SlotInfo::LargeSlot(_) => {
                /* Origin Rust: let super::SlotInfo::SlabSlot(slot_size) = slot.info() else {
                 *     panic!("The slot does not come from a slab"); };
                 */
                diverge();
                0
            },
        };
        if slot_size != SLOT_SIZE {
            /* Origin Rust: assert_eq!(slot_size, SLOT_SIZE); */
            diverge();
        }
        /* Inline `const` blocks are not supported; the assertion is the
         * `8 <= SLOT_SIZE` conjunct of `wf()`.
         * Origin Rust: const { assert!(SLOT_SIZE >= size_of::<usize>()) };
         */
        let original_head = self.head;
        let Tracked(perm) = slot.into_perm();
        let tracked mut pt = match perm {
            SlotPerm::Slab { pt } => pt,
            SlotPerm::Large { seg } => proof_from_false(),
        };
        let ghost a = slot_ptr@.addr;
        let ghost s = self.addrs@;
        let ghost old_perms = self.perms@;
        proof {
            // The new slot is not already listed: two live `PointsTo<usize>`
            // for the same address would overlap.
            if s.contains(a) {
                pt.is_disjoint(self.perms.borrow().tracked_borrow(a));
                assert(false);
            }
        }

        // SAFETY (slot_list.rs:58): "A pointer to a slot must not be NULL;"
        self.head = Some(unsafe { NonNull::new_unchecked(slot_ptr) });
        /* `Option::map_or` with a closure and `ptr as usize` exposure are
         * modeled with vstd `expose_provenance`; same value is written.
         * Origin Rust: original_head.map_or(0, |h| h.as_ptr() as usize)
         */
        let next: usize = match original_head {
            None => 0,
            Some(h) => {
                let Tracked(tok) = expose_provenance(h.as_ptr());
                proof { self.exposed.borrow_mut().tracked_insert(s[0], tok); }
                h.as_ptr() as usize
            },
        };
        // SAFETY (slot_list.rs:61-62): "A heap slot must be free so the pointer
        // to the slot can be written to. The slot size is at least the size of
        // a pointer."
        /* Raw-pointer `write` is modeled by vstd `ptr_mut_write`, which
         * requires the matching `PointsTo` permission.
         * Origin Rust: unsafe { slot_ptr.cast::<usize>().write(..) }
         */
        let wp: *mut usize = slot_ptr as *mut usize;
        ptr_mut_write(wp, Tracked(&mut pt), next);
        proof {
            self.perms.borrow_mut().tracked_insert(a, pt);
            self.addrs = Ghost(seq![a].add(s));
            let ns = self.addrs@;
            assert(ns.no_duplicates()) by {
                assert forall|i: int, j: int| 0 <= i < ns.len() && 0 <= j < ns.len() && i != j
                    implies ns[i] != ns[j] by {
                    if i > 0 && j > 0 {
                        assert(ns[i] == s[i - 1] && ns[j] == s[j - 1]);
                    } else if i == 0 {
                        assert(s.contains(ns[j]));
                    } else {
                        assert(s.contains(ns[i]));
                    }
                }
            }
            assert(self.perms@ == old_perms.insert(a, pt));
            assert forall|x: usize| #[trigger] self.perms@.contains_key(x) <==> ns.contains(x) by {
                if x == a {
                    assert(ns[0] == a);
                } else {
                    if ns.contains(x) {
                        let k = choose|k: int| 0 <= k < ns.len() && ns[k] == x;
                        assert(k != 0);
                        assert(s[k - 1] == x);
                        assert(s.contains(x));
                    }
                    if s.contains(x) {
                        let k = choose|k: int| 0 <= k < s.len() && s[k] == x;
                        assert(ns[k + 1] == x);
                    }
                    assert(old_perms.contains_key(x) <==> s.contains(x));
                }
            }
            assert forall|i: int| 0 <= i < ns.len() implies {
                let b = #[trigger] ns[i];
                let p = self.perms@[b];
                &&& b != 0
                &&& in_linear(b)
                &&& b % SLOT_SIZE == 0
                &&& p.ptr()@.addr == b
                &&& p.is_init()
                &&& p.value() == if i + 1 < ns.len() { ns[i + 1] } else { 0usize }
            } by {
                if i > 0 {
                    assert(ns[i] == s[i - 1]);
                    assert(s[i - 1] != a);
                }
            }
            assert forall|i: int| 1 <= i < ns.len() implies {
                &&& self.exposed@.contains_key(#[trigger] ns[i])
                &&& self.exposed@[ns[i]]@ == self.perms@[ns[i]].ptr()@.provenance
            } by {
                assert(ns[i] == s[i - 1]);
                assert(s[i - 1] != a);
            }
        }
    }

    /// slot_list.rs:73
    pub fn pop(&mut self) -> (r: Option<HeapSlot>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> (r matches Some(slot) && {
                &&& slot.spec_info() == SlotInfo::SlabSlot(SLOT_SIZE)
                &&& slot.spec_ptr()@.addr == old(self)@[0]
                &&& final(self)@ == old(self)@.drop_first()
            }),
    {
        proof { reveal(SlabSlotList::wf); }
        let original_head = self.head?;
        let ghost s = self.addrs@;
        let ghost a = s[0];
        let tracked pt = self.perms.borrow_mut().tracked_remove(a);

        // SAFETY (slot_list.rs:76-77): "The head is a valid pointer to a free
        // slot. The slot contains a pointer to the next slot."
        /* Raw-pointer `read` modeled by vstd `ptr_ref` (Copy value); the
         * `usize as *mut u8` cast is `with_exposed_provenance` (needs the
         * exposure token; the null case is the same value as `0 as *mut u8`).
         * Origin Rust: let next = unsafe { original_head.as_ptr().cast::<usize>().read() } as *mut u8;
         */
        let rp: *const usize = original_head.as_ptr() as *mut usize as *const usize;
        let next_addr: usize = *ptr_ref(rp, Tracked(&pt));
        let next: *mut u8 = if next_addr == 0 {
            core::ptr::null_mut()
        } else {
            let tracked tok = self.exposed.borrow_mut().tracked_remove(next_addr);
            with_exposed_provenance(next_addr, Tracked(tok))
        };

        self.head = if next.is_null() {
            None
        } else {
            // SAFETY (slot_list.rs:83): "We already verified that the next slot is not NULL."
            Some(unsafe { NonNull::new_unchecked(next) })
        };
        proof {
            let ns = s.drop_first();
            self.addrs = Ghost(ns);
            if s.len() > 1 {
                assert(next_addr == s[1]);
            }
            assert forall|x: usize| #[trigger] self.perms@.contains_key(x) <==> ns.contains(x) by {
                if ns.contains(x) {
                    let k = choose|k: int| 0 <= k < ns.len() && ns[k] == x;
                    assert(s[k + 1] == x);
                    assert(x != a);
                }
                if s.contains(x) && x != a {
                    let k = choose|k: int| 0 <= k < s.len() && s[k] == x;
                    assert(k != 0);
                    assert(ns[k - 1] == x);
                }
            }
            assert forall|i: int| 0 <= i < ns.len() implies {
                let b = #[trigger] ns[i];
                let p = self.perms@[b];
                &&& b != 0
                &&& in_linear(b)
                &&& b % SLOT_SIZE == 0
                &&& p.ptr()@.addr == b
                &&& p.is_init()
                &&& p.value() == if i + 1 < ns.len() { ns[i + 1] } else { 0usize }
            } by {
                assert(ns[i] == s[i + 1]);
                assert(s[i + 1] != a);
            }
            assert forall|i: int| 1 <= i < ns.len() implies {
                &&& self.exposed@.contains_key(#[trigger] ns[i])
                &&& self.exposed@[ns[i]]@ == self.perms@[ns[i]].ptr()@.provenance
            } by {
                assert(ns[i] == s[i + 1]);
                assert(s[i + 1] != s[1]);
            }
        }
        // (no SAFETY comment in source; slot_list.rs:87)
        Some(unsafe { HeapSlot::new(original_head, SlotInfo::SlabSlot(SLOT_SIZE), Tracked(SlotPerm::Slab { pt })) })
    }
}

// ---------------------------------------------------------------------------
// slab.rs
// ---------------------------------------------------------------------------

/// The four `const { assert!(..) }` in `Slab::new` (slab.rs:88-94).  Every
/// instantiation of `Slab::<SLOT_SIZE>::new` that compiles satisfies them.
pub open spec fn slab_size_ok(s: usize) -> bool {
    &&& s <= PAGE_SIZE
    &&& s >= 8
    &&& PAGE_SIZE / s <= u16::MAX
    &&& PAGE_SIZE % s == 0
}

pub open spec fn div8_check(lo: int, hi: int) -> bool
    decreases hi - lo,
{
    if hi - lo <= 1 {
        lo < 1 || 4096int % lo != 0 || lo % 8 == 0
    } else {
        div8_check(lo, lo + (hi - lo) / 2) && div8_check(lo + (hi - lo) / 2, hi)
    }
}

proof fn lemma_div8_check_range(lo: int, hi: int, s: int)
    requires 1 <= lo <= s < hi, div8_check(lo, hi),
    ensures 4096int % s != 0 || s % 8 == 0,
    decreases hi - lo,
{
    if hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if s < mid {
            lemma_div8_check_range(lo, mid, s);
        } else {
            lemma_div8_check_range(mid, hi, s);
        }
    }
}

/// A slot size accepted by the const asserts is a multiple of
/// `align_of::<usize>() == 8`, so every slot start is `usize`-aligned.
proof fn lemma_slot_size_div8(s: usize)
    requires slab_size_ok(s),
    ensures s % 8 == 0,
{
    assert(div8_check(8, 4097)) by (compute_only);
    lemma_div8_check_range(8, 4097, s as int);
}

proof fn lemma_page_split(sz: int)
    requires 8 <= sz <= 4096, 4096int % sz == 0,
    ensures 4096int / sz > 0, sz * (4096int / sz) == 4096,
{
    lemma_fundamental_div_mod(4096int, sz);
    let q = 4096int / sz;
    assert(q > 0) by (nonlinear_arith) requires sz * q == 4096, sz > 0;
}

proof fn lemma_aligned_by(a: int, s: int, t: int)
    requires s > 0, t > 0, a % (s * t) == 0,
    ensures a % s == 0,
{
    lemma_mod_mod(a, s, t);
}

/// Distinct `S`-aligned addresses inside `[base, base + cap*S)` number at most `cap`.
proof fn lemma_bounded_distinct(s: Seq<usize>, base: int, sz: int, cap: int)
    requires
        sz > 0,
        cap >= 0,
        base >= 0,
        base % sz == 0,
        s.no_duplicates(),
        forall|i: int| 0 <= i < s.len() ==> base <= #[trigger] s[i] < base + cap * sz && (s[i] as int) % sz == 0,
    ensures
        s.len() <= cap,
{
    let f = |a: usize| (a as int) / sz - base / sz;
    let t = s.map_values(f);
    lemma_fundamental_div_mod(base, sz);
    assert forall|i: int| 0 <= i < t.len() implies 0 <= #[trigger] t[i] < cap by {
        let a = s[i] as int;
        lemma_fundamental_div_mod(a, sz);
        let qa = a / sz;
        let qb = base / sz;
        assert(a == sz * qa);
        assert(base == sz * qb);
        assert(sz * qb <= sz * qa < sz * qb + cap * sz);
        assert(qb <= qa < qb + cap) by (nonlinear_arith)
            requires sz > 0, sz * qb <= sz * qa, sz * qa < sz * qb + cap * sz;
    }
    assert(t.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && i != j
            implies t[i] != t[j] by {
            let a = s[i] as int;
            let b = s[j] as int;
            lemma_fundamental_div_mod(a, sz);
            lemma_fundamental_div_mod(b, sz);
            assert(s[i] != s[j]);
            if t[i] == t[j] {
                assert(a / sz == b / sz);
                assert(a == sz * (a / sz));
                assert(b == sz * (b / sz));
            }
        }
    }
    t.unique_seq_to_set();
    lemma_int_range(0, cap);
    assert(t.to_set().subset_of(set_int_range(0, cap))) by {
        assert forall|x: int| t.to_set().contains(x) implies set_int_range(0, cap).contains(x) by {
            let k = choose|k: int| 0 <= k < t.len() && t[k] == x;
        }
    }
    lemma_len_subset(t.to_set(), set_int_range(0, cap));
}

pub struct SlabMeta<const SLOT_SIZE: usize> {
    pub free_list: SlabSlotList<SLOT_SIZE>,
    pub nr_allocated: u16,
    /// Ghost: physical address of the frame this metadata belongs to.
    pub frame_paddr: Ghost<usize>,
}

impl<const SLOT_SIZE: usize> SlabMeta<SLOT_SIZE> {
    pub closed spec fn base(&self) -> int {
        self.frame_paddr@ + LINEAR_MAPPING_BASE_VADDR
    }

    pub closed spec fn free(&self) -> Seq<usize> {
        self.free_list@
    }

    /// Invariant connecting the free list with the frame and `nr_allocated`
    /// (slab.rs:31-40: "Slots not inside the slab should not be in the list";
    /// a slot not in the list "is considered allocated").
    pub closed spec fn wf(&self) -> bool {
        let s = self.free_list@;
        &&& slab_size_ok(SLOT_SIZE)
        &&& self.frame_paddr@ % PAGE_SIZE == 0
        &&& self.frame_paddr@ + PAGE_SIZE <= MAX_PADDR
        &&& self.free_list.wf()
        &&& forall|i: int| 0 <= i < s.len() ==> self.base() <= #[trigger] s[i] < self.base() + PAGE_SIZE
        &&& self.nr_allocated + s.len() == PAGE_SIZE / SLOT_SIZE
    }

    /// slab.rs:62
    pub const fn capacity(&self) -> (r: u16)
        requires slab_size_ok(SLOT_SIZE),
        ensures r == PAGE_SIZE / SLOT_SIZE,
    {
        (PAGE_SIZE / SLOT_SIZE) as u16
    }

    /// slab.rs:67
    pub fn nr_allocated(&self) -> (r: u16)
        ensures r == self.nr_allocated,
    {
        self.nr_allocated
    }

    /// slab.rs:72
    pub fn alloc(&mut self) -> (r: Result<HeapSlot, AllocError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).frame_paddr == old(self).frame_paddr,
            r matches Ok(slot) ==> slot.spec_info() == SlotInfo::SlabSlot(SLOT_SIZE),
    {
        let allocated = match self.free_list.pop() {
            Some(allocated) => allocated,
            None => {
                /* Origin Rust: crate::error!("Allocating a slot from a full slab"); */
                return Err(AllocError);
            },
        };
        self.nr_allocated += 1;
        proof {
            let s = old(self).free_list@;
            assert forall|i: int| 0 <= i < self.free_list@.len() implies
                self.base() <= #[trigger] self.free_list@[i] < self.base() + PAGE_SIZE by {
                assert(self.free_list@[i] == s[i + 1]);
            }
        }
        Ok(allocated)
    }
}

/// Model of `Slab<SLOT_SIZE> = UniqueFrame<Link<SlabMeta<SLOT_SIZE>>>`: the
/// frame's physical address and its (exclusively owned) metadata.
pub struct Slab<const SLOT_SIZE: usize> {
    pub paddr: usize,
    pub meta: SlabMeta<SLOT_SIZE>,
}

/// [TRUSTED-FRAME] `FrameAllocOptions::new().zeroed(false).alloc_frame_with(..)
/// .try_into().unwrap()` for a fresh `UniqueFrame`: returns its paddr,
/// exclusive permissions for every `usize`-aligned word of the frame as seen
/// through the linear mapping, and the exposure token of the linear-mapping
/// provenance (so that `vaddr as *mut u8` yields pointers usable with them).
#[verifier::external_body]
fn alloc_slab_frame() -> (r: Option<(usize, Tracked<Map<usize, PointsTo<usize>>>, Tracked<IsExposed>)>)
    ensures
        r matches Some((pa, perms, tok)) ==> {
            &&& pa % PAGE_SIZE == 0
            &&& pa + PAGE_SIZE <= MAX_PADDR
            &&& forall|a: usize| #[trigger] perms@.contains_key(a) <==>
                (LINEAR_MAPPING_BASE_VADDR + pa <= a < LINEAR_MAPPING_BASE_VADDR + pa + PAGE_SIZE && a % 8 == 0)
            &&& forall|a: usize| #[trigger] perms@.contains_key(a) ==>
                perms@[a].ptr()@.addr == a && perms@[a].ptr()@.provenance == tok@@
        },
{
    unimplemented!()
}

/// [TRUSTED-KSPACE] `paddr_to_vaddr` (kspace/mod.rs:141-144).
fn paddr_to_vaddr(pa: usize) -> (r: usize)
    requires pa < MAX_PADDR,
    ensures r == pa + LINEAR_MAPPING_BASE_VADDR,
{
    pa + LINEAR_MAPPING_BASE_VADDR
}

impl<const SLOT_SIZE: usize> Slab<SLOT_SIZE> {
    pub closed spec fn wf(&self) -> bool {
        &&& self.meta.wf()
        &&& self.meta.frame_paddr@ == self.paddr
    }

    pub closed spec fn spec_meta(&self) -> SlabMeta<SLOT_SIZE> {
        self.meta
    }

    /// `HasPaddr::paddr`
    pub fn paddr(&self) -> (r: usize)
        ensures r == self.paddr,
    {
        self.paddr
    }

    /// `HasSize::size` of a single frame.
    pub fn size(&self) -> (r: usize)
        ensures r == PAGE_SIZE,
    {
        PAGE_SIZE
    }

    /// slab.rs:87
    pub fn new() -> (r: Result<Self, AllocError>)
        requires
            slab_size_ok(SLOT_SIZE),  // const asserts, slab.rs:88-94
        ensures
            r matches Ok(slab) ==> slab.wf() && slab.spec_meta().nr_allocated == 0,
    {
        /* Inline `const` blocks are not supported; their content is the
         * `slab_size_ok(SLOT_SIZE)` precondition.
         * Origin Rust: const { assert!(SLOT_SIZE <= PAGE_SIZE) }; ... (4 asserts)
         */
        /* Frame allocation is replaced by the trusted contract `alloc_slab_frame`.
         * Origin Rust: let mut slab: Slab<SLOT_SIZE> = FrameAllocOptions::new()
         *     .zeroed(false).alloc_frame_with(Link::new(SlabMeta::<SLOT_SIZE> {
         *         free_list: SlabSlotList::new(), nr_allocated: 0 }))?
         *     .try_into().unwrap();
         */
        let (pa, Tracked(perms), Tracked(tok)) = match alloc_slab_frame() {
            Some(x) => x,
            None => { return Err(AllocError); },
        };
        let mut slab = Slab {
            paddr: pa,
            meta: SlabMeta { free_list: SlabSlotList::new(), nr_allocated: 0, frame_paddr: Ghost(pa) },
        };
        let tracked mut perms = perms;

        let head_paddr = slab.paddr();
        let head_vaddr = paddr_to_vaddr(head_paddr);
        let ghost base = head_vaddr as int;
        proof {
            lemma_slot_size_div8(SLOT_SIZE);
            // base % SLOT_SIZE == 0
            assert(LINEAR_MAPPING_BASE_VADDR as int % 4096 == 0);
            assert(base % 4096 == 0);
            lemma_fundamental_div_mod(4096int, SLOT_SIZE as int);
            lemma_page_split(SLOT_SIZE as int);
            lemma_aligned_by(base, SLOT_SIZE as int, 4096int / (SLOT_SIZE as int));
        }

        // Push each slot to the free list.
        /* `step_by` over a `RangeInclusive` is not supported by Verus; the
         * same sequence of offsets 0, S, 2S, .., PAGE_SIZE - S is produced.
         * Origin Rust: for slot_offset in (0..=PAGE_SIZE - SLOT_SIZE).step_by(SLOT_SIZE) {
         */
        let mut slot_offset: usize = 0;
        let ghost mut k: int = 0;
        while slot_offset <= PAGE_SIZE - SLOT_SIZE
            invariant
                slab_size_ok(SLOT_SIZE),
                SLOT_SIZE % 8 == 0,
                base == head_vaddr,
                base == pa + LINEAR_MAPPING_BASE_VADDR,
                base % (SLOT_SIZE as int) == 0,
                pa % PAGE_SIZE == 0,
                pa + PAGE_SIZE <= MAX_PADDR,
                slab.paddr == pa,
                slab.meta.frame_paddr@ == pa,
                slab.meta.nr_allocated == 0,
                slab.meta.free_list.wf(),
                0 <= k,
                slot_offset == k * SLOT_SIZE,
                slot_offset <= PAGE_SIZE,
                slab.meta.free_list@.len() == k,
                forall|i: int| 0 <= i < slab.meta.free_list@.len() ==>
                    base <= #[trigger] slab.meta.free_list@[i] < base + slot_offset,
                forall|a: usize| (base + slot_offset <= a < base + PAGE_SIZE && a % 8 == 0)
                    ==> #[trigger] perms.contains_key(a),
                forall|a: usize| #[trigger] perms.contains_key(a) ==>
                    perms[a].ptr()@.addr == a && perms[a].ptr()@.provenance == tok@,
            decreases PAGE_SIZE - slot_offset,
        {
            let a: usize = head_vaddr + slot_offset;
            proof {
                lemma_mod_multiples_vanish(k, base, SLOT_SIZE as int);
                assert((SLOT_SIZE * k + base) % (SLOT_SIZE as int) == base % (SLOT_SIZE as int));
                assert(a as int == SLOT_SIZE * k + base) by (nonlinear_arith)
                    requires a as int == base + slot_offset, slot_offset == k * SLOT_SIZE;
                assert(a % SLOT_SIZE == 0);
                lemma_fundamental_div_mod(SLOT_SIZE as int, 8);
                lemma_aligned_by(a as int, 8, SLOT_SIZE as int / 8);
            }
            /* `usize as *mut u8` is an integer-to-pointer cast with exposed
             * provenance; vstd models it as `with_exposed_provenance`.
             * Origin Rust: (head_vaddr + slot_offset) as *mut u8
             */
            let p: *mut u8 = with_exposed_provenance(a, Tracked(tok));
            // SAFETY (slab.rs:110): "The slot is within the slab so it can't be NULL."
            let slot_ptr = unsafe { NonNull::new_unchecked(p) };
            let tracked pt = perms.tracked_remove(a);
            // SAFETY (slab.rs:112): "The slot is newly allocated in the slab."
            /* `meta_mut()` of `UniqueFrame` is direct field access in the model.
             * Origin Rust: slab.meta_mut().free_list.push(unsafe { HeapSlot::new(slot_ptr, super::SlotInfo::SlabSlot(SLOT_SIZE)) });
             */
            let ghost old_list = slab.meta.free_list@;
            slab.meta.free_list.push(unsafe {
                HeapSlot::new(slot_ptr, SlotInfo::SlabSlot(SLOT_SIZE), Tracked(SlotPerm::Slab { pt }))
            });
            proof {
                let ns = slab.meta.free_list@;
                assert forall|i: int| 0 <= i < ns.len() implies
                    base <= #[trigger] ns[i] < base + slot_offset + SLOT_SIZE by {
                    if i > 0 { assert(ns[i] == old_list[i - 1]); }
                }
                k = k + 1;
            }
            slot_offset += SLOT_SIZE;
            proof {
                assert(slot_offset == k * SLOT_SIZE) by (nonlinear_arith)
                    requires slot_offset == (k - 1) * SLOT_SIZE + SLOT_SIZE;
            }
        }
        proof {
            let s = SLOT_SIZE as int;
            lemma_fundamental_div_mod(4096int, s);
            let q = 4096int / s;
            assert(4096 == s * q);
            assert(k == q) by (nonlinear_arith)
                requires s > 0, k * s > 4096 - s, k * s <= 4096, 4096 == s * q;
            assert(slab.meta.nr_allocated + slab.meta.free_list@.len() == PAGE_SIZE / SLOT_SIZE);
            assert(false);
        }
        Ok(slab)
    }

    /// slab.rs:124
    pub fn dealloc(&mut self, slot: HeapSlot) -> (r: Result<(), AllocError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).paddr == old(self).paddr,
    {
        /* `Range::contains` is not specified by vstd; same comparison.
         * Origin Rust: if !(self.paddr()..self.paddr() + self.size()).contains(&slot.paddr()) {
         */
        let sp = slot.paddr();
        if !(self.paddr() <= sp && sp < self.paddr() + self.size()) {
            /* Origin Rust: crate::error!(..); */
            return Err(AllocError);
        }
        /* `debug_assert_eq!` is compiled out in the release configuration checked here.
         * Origin Rust: debug_assert_eq!(slot.size(), SLOT_SIZE);
         */
        let ghost a = slot.spec_ptr()@.addr;
        let ghost old_list = self.meta.free_list@;
        self.meta.free_list.push(slot);
        proof {
            let ns = self.meta.free_list@;
            let base = self.meta.base();
            assert forall|i: int| 0 <= i < ns.len() implies
                base <= #[trigger] ns[i] < base + PAGE_SIZE by {
                if i > 0 { assert(ns[i] == old_list[i - 1]); }
            }
            // `nr_allocated -= 1` cannot underflow: the free list holds
            // distinct SLOT_SIZE-aligned addresses inside the frame.
            let sz = SLOT_SIZE as int;
            lemma_fundamental_div_mod(4096int, sz);
            assert(LINEAR_MAPPING_BASE_VADDR as int % 4096 == 0);
            lemma_page_split(sz);
            lemma_aligned_by(base, sz, 4096int / sz);
            self.meta.free_list.lemma_wf_facts();
            assert forall|i: int| 0 <= i < ns.len() implies
                base <= #[trigger] ns[i] < base + (4096int / sz) * sz && (ns[i] as int) % sz == 0 by {
                assert(ns.contains(ns[i]));
            }
            lemma_bounded_distinct(ns, base, sz, 4096int / sz);
        }
        /* `meta_mut()` is direct field access in the model.
         * Origin Rust: self.meta_mut().free_list.push(slot); self.meta_mut().nr_allocated -= 1;
         */
        self.meta.nr_allocated -= 1;
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// mod.rs
// ---------------------------------------------------------------------------

/// Model of `core::alloc::Layout` (invariants: align is a non-zero power of two).
#[derive(Clone, Copy)]
pub struct Layout {
    pub size: usize,
    pub align: usize,
}

pub open spec fn layout_wf(l: Layout) -> bool {
    l.align > 0
}

/// `GlobalHeapAllocator` is a *safe* trait: OSTD may not rely on any property
/// of the returned slot beyond what the `HeapSlot` type itself guarantees.
pub trait GlobalHeapAllocator {
    fn alloc(&self, layout: Layout) -> Result<HeapSlot, AllocError>;
    fn dealloc(&self, slot: HeapSlot) -> Result<(), AllocError>;
}

/// The user-provided slot map (`#[global_heap_allocator_slot_map]`).
pub uninterp spec fn slot_map(l: Layout) -> Option<SlotInfo>;

/// [TRUSTED-EXTERN] `__global_heap_slot_info_from_layout`: the up-call resolves
/// to the `const fn` generated by the OSTD macro (signature and ABI match),
/// and a `const fn` returns the same result for the same `Layout` (mod.rs:70-73,
/// ostd-macros lib.rs:233-235).
#[verifier::external_body]
fn slot_size_from_layout(layout: Layout) -> (r: Option<SlotInfo>)
    ensures r == slot_map(layout),
{
    unimplemented!()
}

/// Ghost ownership of a block handed out by `GlobalAlloc::alloc`, returned by
/// the caller of `GlobalAlloc::dealloc`.
pub struct AllocBlock {
    pub info: Ghost<SlotInfo>,
    pub perm: SlotPerm,
}

/// What `AllocDispatch::alloc` (original code) establishes about a returned
/// non-null block, and hence what `dealloc` may assume for `(ptr, layout)`
/// ("ptr is currently allocated via this allocator and layout is the same").
pub open spec fn block_ok_original(ptr: *mut u8, layout: Layout, b: AllocBlock) -> bool {
    &&& slot_ok(ptr, b.info@, b.perm)
    &&& slot_map(layout) is Some
    &&& slot_map(layout)->0.spec_size() == b.info@.spec_size()
    &&& b.info@.spec_size() >= layout.size
    &&& ptr@.addr % layout.align == 0
}

/// Same, with the full `SlotInfo` compared (proposed fix).
pub open spec fn block_ok_fixed(ptr: *mut u8, layout: Layout, b: AllocBlock) -> bool {
    &&& block_ok_original(ptr, layout, b)
    &&& slot_map(layout) == Some(b.info@)
}

pub open spec fn info_eq(a: SlotInfo, b: SlotInfo) -> bool { a == b }

pub fn slot_info_eq(a: SlotInfo, b: SlotInfo) -> (r: bool)
    ensures r == info_eq(a, b),
{
    match (a, b) {
        (SlotInfo::SlabSlot(x), SlotInfo::SlabSlot(y)) => x == y,
        (SlotInfo::LargeSlot(x), SlotInfo::LargeSlot(y)) => x == y,
        _ => false,
    }
}

/// mod.rs:101 `<AllocDispatch as GlobalAlloc>::alloc`, original checks.
/// `get_global_heap_allocator()` is modeled by the generic `alloc_impl`.
pub fn dispatch_alloc<A: GlobalHeapAllocator>(alloc_impl: &A, layout: Layout)
    -> (r: (*mut u8, Tracked<Option<AllocBlock>>))
    requires
        layout_wf(layout),
    ensures
        r.0@.addr != 0 ==> (r.1@ matches Some(b) && block_ok_original(r.0, layout, b)),
{
    let required_slot = match slot_size_from_layout(layout) {
        Some(s) => s,
        None => {
            /* Origin Rust: abort_with_message!("Heap allocation size not found ..") */
            diverge();
            return (core::ptr::null_mut(), Tracked(None));
        },
    };
    let res = alloc_impl.alloc(layout);
    let slot = match res {
        Ok(slot) => slot,
        Err(_) => { return (core::ptr::null_mut(), Tracked(None)); },
    };
    proof { use_type_invariant(&slot); }
    /* `usize::is_multiple_of` is not specified by vstd; `align > 0` so it is `%`.
     * Origin Rust: || !(slot.as_ptr() as Vaddr).is_multiple_of(layout.align())
     */
    if required_slot.size() != slot.size()
        || slot.size() < layout.size
        || !((slot.as_ptr() as usize) % layout.align == 0)
    {
        /* Origin Rust: abort_with_message!("Heap allocation mismatch: ..") */
        diverge();
    }
    let p = slot.as_ptr();
    let ghost info = slot.spec_info();
    let Tracked(perm) = slot.into_perm();
    (p, Tracked(Some(AllocBlock { info: Ghost(info), perm })))
}

/// mod.rs:127 `<AllocDispatch as GlobalAlloc>::dealloc`, original code,
/// under the caller contract matching the original `alloc`.
/// EXPECTED TO FAIL at the `HeapSlot::new` precondition (mod.rs:139).
pub fn dispatch_dealloc<A: GlobalHeapAllocator>(alloc_impl: &A, ptr: *mut u8, layout: Layout, blk: Tracked<AllocBlock>)
    requires
        block_ok_original(ptr, layout, blk@),  // GlobalAlloc::dealloc caller contract
{
    let required_slot = match slot_size_from_layout(layout) {
        Some(s) => s,
        None => {
            /* Origin Rust: abort_with_message!("Heap deallocation size not found ..") */
            diverge();
            return;
        },
    };
    let Tracked(b) = blk;
    let tracked perm = b.perm;
    // SAFETY (mod.rs:136-138): "The validity of the pointer is guaranteed by the
    // caller. The size must match the size of the slot when it was allocated,
    // since we require `slot_size_from_layout` to be idempotent."
    let slot = unsafe { HeapSlot::new(NonNull::new_unchecked(ptr), required_slot, Tracked(perm)) };
    let res = alloc_impl.dealloc(slot);
    if res.is_err() {
        diverge();
    }
}

/// Proposed fix: compare the whole `SlotInfo` in `alloc`.
pub fn dispatch_alloc_fixed<A: GlobalHeapAllocator>(alloc_impl: &A, layout: Layout)
    -> (r: (*mut u8, Tracked<Option<AllocBlock>>))
    requires
        layout_wf(layout),
    ensures
        r.0@.addr != 0 ==> (r.1@ matches Some(b) && block_ok_fixed(r.0, layout, b)),
{
    let required_slot = match slot_size_from_layout(layout) {
        Some(s) => s,
        None => { diverge(); return (core::ptr::null_mut(), Tracked(None)); },
    };
    let res = alloc_impl.alloc(layout);
    let slot = match res {
        Ok(slot) => slot,
        Err(_) => { return (core::ptr::null_mut(), Tracked(None)); },
    };
    proof { use_type_invariant(&slot); }
    /* Fix: `required_slot != slot.info()` instead of comparing sizes only.
     * Origin Rust: if required_slot.size() != slot.size()
     */
    if !slot_info_eq(required_slot, slot.info())
        || slot.size() < layout.size
        || !((slot.as_ptr() as usize) % layout.align == 0)
    {
        diverge();
    }
    let p = slot.as_ptr();
    let ghost info = slot.spec_info();
    let Tracked(perm) = slot.into_perm();
    (p, Tracked(Some(AllocBlock { info: Ghost(info), perm })))
}

/// Original `dealloc` body, under the caller contract produced by the fixed `alloc`.
pub fn dispatch_dealloc_fixed<A: GlobalHeapAllocator>(alloc_impl: &A, ptr: *mut u8, layout: Layout, blk: Tracked<AllocBlock>)
    requires
        block_ok_fixed(ptr, layout, blk@),
{
    let required_slot = match slot_size_from_layout(layout) {
        Some(s) => s,
        None => { diverge(); return; },
    };
    let Tracked(b) = blk;
    let tracked perm = b.perm;
    let slot = unsafe { HeapSlot::new(NonNull::new_unchecked(ptr), required_slot, Tracked(perm)) };
    let res = alloc_impl.dealloc(slot);
    if res.is_err() {
        diverge();
    }
}

/// Witness: a slab slot of a `Slab<4096>` returned for a layout the slot map
/// sends to `LargeSlot(4096)` passes every check of the original `alloc`, but
/// the `HeapSlot::new` precondition at mod.rs:139 is false for it.
proof fn witness_kind_mismatch(tracked pt: PointsTo<usize>, ptr: *mut u8, layout: Layout)
    requires
        slab_pt_ok(ptr, pt),
        ptr@.addr != 0,
        in_linear(ptr@.addr),
        ptr@.addr % 4096 == 0,
        layout.align == 8,
        1 <= layout.size <= 4096,
        slot_map(layout) == Some(SlotInfo::LargeSlot(4096)),
    ensures
        slab_size_ok(4096),
        block_ok_original(ptr, layout, AllocBlock { info: Ghost(SlotInfo::SlabSlot(4096)), perm: SlotPerm::Slab { pt } }),
        !slot_ok(ptr, slot_map(layout)->0, SlotPerm::Slab { pt }),
{
    assert(ptr@.addr % 8 == 0);
}

} // verus!
