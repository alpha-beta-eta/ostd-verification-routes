// SPDX-License-Identifier: MPL-2.0
//! Theorem A: no user program can corrupt or read the kernel.
//!
//! Scope: x86-64, one CPU, no PCID. `theorem_a` is the statement. It is about
//! the system described by `next`, whose steps are of two kinds:
//!  - hardware steps (`Fill`, `Evict`, `Access`, `Trap`), which model the CPU
//!    running *arbitrary* user code; user registers are not tracked because
//!    nothing is assumed about them;
//!  - kernel steps, one for each effect OSTD can have on the machine, in any
//!    order. A safe kernel is any sequence of them.
//! That the real OSTD code only takes these kernel steps is not proved here.
//! The README lists it, and the simplifications, as assumptions.

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Hardware
// ---------------------------------------------------------------------------

/// Physical memory as 64-bit words. Word `w` lies in page `w / 512`.
pub type Mem = spec_fn(int) -> u64;

/// The entry without its accessed and dirty bits, which the CPU sets by itself.
pub open spec fn norm(e: u64) -> u64 { e & !0x60u64 }

pub open spec fn pte(mem: Mem, table: int, i: int) -> u64 { norm(mem(table * 512 + i)) }

pub open spec fn present(e: u64) -> bool { e & 1 != 0 }
pub open spec fn writable(e: u64) -> bool { e & 2 != 0 }
pub open spec fn user(e: u64) -> bool { e & 4 != 0 }
pub open spec fn huge(e: u64) -> bool { e & 0x80 != 0 }
pub open spec fn no_exec(e: u64) -> bool { e & 0x8000_0000_0000_0000 != 0 }
pub open spec fn target(e: u64) -> int { ((e & 0x000f_ffff_ffff_f000) / 4096) as int }

pub open spec fn span(level: nat) -> int decreases level {
    if level <= 1 { 1 } else { 512 * span((level - 1) as nat) }
}

pub open spec fn index(vpn: int, level: nat) -> int { (vpn / span(level)) % 512 }

pub open spec fn is_leaf(e: u64, level: nat) -> bool { level <= 1 || (level <= 3 && huge(e)) }

/// What one virtual page translates to.
pub ghost struct Trans { pub page: int, pub w: bool, pub u: bool, pub x: bool }

/// The hardware page walk of virtual page `vpn` from `table` at `level`.
pub open spec fn walk_from(mem: Mem, level: nat, table: int, vpn: int) -> Option<Trans>
    decreases level
{
    let e = pte(mem, table, index(vpn, level));
    if !present(e) {
        None
    } else if is_leaf(e, level) {
        let base = target(e) - target(e) % span(level);
        Some(Trans { page: base + vpn % span(level), w: writable(e), u: user(e), x: !no_exec(e) })
    } else {
        match walk_from(mem, (level - 1) as nat, target(e), vpn) {
            None => None,
            Some(t) => Some(Trans {
                page: t.page, w: t.w && writable(e), u: t.u && user(e), x: t.x && !no_exec(e),
            }),
        }
    }
}

/// Whether that walk reads the page-table page `q`.
pub open spec fn visits(mem: Mem, level: nat, table: int, vpn: int, q: int) -> bool
    decreases level
{
    let e = pte(mem, table, index(vpn, level));
    ||| q == table
    ||| present(e) && !is_leaf(e, level) && visits(mem, (level - 1) as nat, target(e), vpn, q)
}

/// The walk of a 48-bit virtual address.
pub open spec fn walk(mem: Mem, root: int, vpn: int) -> Option<Trans> {
    if 0 <= vpn < span(5) { walk_from(mem, 4, root, vpn) } else { None }
}

pub ghost struct TlbEntry { pub vpn: int, pub t: Trans }

pub ghost enum Mode { User, Kernel }

pub ghost enum Access { Read, Write, Exec }

pub open spec fn permits(t: Trans, a: Access) -> bool {
    t.u && (a is Write ==> t.w) && (a is Exec ==> t.x)
}

// ---------------------------------------------------------------------------
// System state: the machine plus OSTD's bookkeeping
// ---------------------------------------------------------------------------

/// Corresponds to vostd's `PageUsage`, with `Meta`, `Kernel` and `Reserved`
/// merged into `Kernel`, and MMIO that OSTD lets users map as `IoMem`.
pub ghost enum Usage { Free, UserFrame, IoMem, PageTable, Kernel }

pub ghost struct State {
    // Machine.
    pub mem: Mem,
    pub cr3: int,
    pub tlb: spec_fn(TlbEntry) -> bool,
    pub mode: Mode,
    pub rip: int,
    /// The handlers in the IDT and LSTAR.
    pub gates: spec_fn(int) -> bool,
    /// The words the CPU may write when it enters the kernel (below `TSS.sp0`).
    pub trap_frame: spec_fn(int) -> bool,
    // Bookkeeping.
    pub usage: spec_fn(int) -> Usage,
    /// The roots of live page tables, including the kernel's own.
    pub roots: spec_fn(int) -> bool,
    /// `(vpn, page)`: unmapped, but kept alive until the TLB is flushed
    /// (`OpsStack::frame_keeper`).
    pub pinned: spec_fn(int, int) -> bool,
}

pub open spec fn user_page(u: Usage) -> bool { u is UserFrame || u is IoMem }

/// Virtual page `vpn` of the active page table is a user mapping of `page`.
pub open spec fn mapped(s: State, vpn: int, page: int) -> bool {
    walk(s.mem, s.cr3, vpn) matches Some(t) && t.u && t.page == page
}

// ---------------------------------------------------------------------------
// Steps
// ---------------------------------------------------------------------------

pub ghost enum Step {
    // Hardware.
    /// A page walk, possibly speculative, caches a translation.
    Fill { e: TlbEntry },
    Evict,
    /// User code accesses word `off` of virtual page `e.vpn`.
    Access { e: TlbEntry, off: int, a: Access },
    /// A system call, exception or interrupt in user mode.
    Trap,
    // OSTD.
    /// Any kernel code that changes no page table: safe Rust, `VmWriter`, etc.
    Private,
    Alloc { page: int, to: Usage },
    Release { page: int },
    NewSpace { root: int },
    DropSpace { root: int },
    Map { root: int, vpn: int, t: Trans },
    Unmap { root: int, vpn: int },
    Protect { root: int, vpn: int, t: Trans },
    Flush { vpns: spec_fn(int) -> bool },
    Activate { root: int },
    EnterUser,
}

pub open spec fn same_book(s: State, s2: State) -> bool {
    s2.usage == s.usage && s2.roots == s.roots && s2.pinned == s.pinned
}

pub open spec fn same_cpu(s: State, s2: State) -> bool {
    s2.cr3 == s.cr3 && s2.mode == s.mode && s2.rip == s.rip && s2.gates == s.gates
        && s2.trap_frame == s.trap_frame
}

/// Only the accessed and dirty bits of page-table pages may differ.
pub open spec fn only_accessed_dirty(s: State, s2: State) -> bool {
    forall|w: int| #![trigger (s2.mem)(w)]
        norm((s2.mem)(w)) == norm((s.mem)(w))
        && (!((s.usage)(w / 512) is PageTable) ==> (s2.mem)(w) == (s.mem)(w))
}

pub open spec fn hw_next(s: State, st: Step, s2: State) -> bool {
    &&& same_book(s, s2)
    &&& match st {
        Step::Fill { e } => {
            &&& same_cpu(s, s2)
            &&& walk(s.mem, s.cr3, e.vpn) == Some(e.t)
            &&& forall|f: TlbEntry| #[trigger] (s2.tlb)(f) ==> (s.tlb)(f) || f == e
            &&& only_accessed_dirty(s, s2)
        },
        Step::Evict => {
            &&& same_cpu(s, s2)
            &&& s2.mem == s.mem
            &&& forall|f: TlbEntry| #[trigger] (s2.tlb)(f) ==> (s.tlb)(f)
        },
        Step::Access { e, off, a } => {
            &&& s.mode is User
            &&& same_cpu(s, s2)
            &&& s2.tlb == s.tlb
            &&& (s.tlb)(e) && permits(e.t, a)
            &&& 0 <= off < 512
            &&& forall|w: int| #![trigger (s2.mem)(w)]
                    (s2.mem)(w) == (s.mem)(w) || (a is Write && w == e.t.page * 512 + off)
        },
        Step::Trap => {
            &&& s.mode is User && s2.mode is Kernel
            &&& (s.gates)(s2.rip)
            &&& s2.cr3 == s.cr3 && s2.tlb == s.tlb && s2.gates == s.gates
            &&& s2.trap_frame == s.trap_frame
            &&& forall|w: int| #![trigger (s2.mem)(w)]
                    (s2.mem)(w) == (s.mem)(w) || (s.trap_frame)(w)
        },
        _ => false,
    }
}

/// Page-table pages may be allocated and freed, and nothing else is retyped.
pub open spec fn retypes_tables_only(s: State, s2: State) -> bool {
    forall|p: int| #![trigger (s2.usage)(p)]
        (s2.usage)(p) == (s.usage)(p)
        || (((s.usage)(p) is Free || (s.usage)(p) is PageTable)
            && ((s2.usage)(p) is Free || (s2.usage)(p) is PageTable))
}

/// Live page tables are built only from page-table pages.
pub open spec fn tables_ok(s: State) -> bool {
    forall|r: int, v: int, q: int|
        (s.roots)(r) && #[trigger] visits(s.mem, 4, r, v, q) ==> (s.usage)(q) is PageTable
}

/// The effect of changing page table `root` so that `vpn` translates to `now`.
pub open spec fn edits_table(s: State, s2: State, root: int, vpn: int, now: Option<Trans>) -> bool {
    &&& (s.roots)(root) && s2.roots == s.roots
    &&& same_cpu(s, s2) && s2.tlb == s.tlb
    &&& retypes_tables_only(s, s2)
    &&& tables_ok(s2)
    &&& forall|r: int, v: int| (s.roots)(r) ==> #[trigger] walk(s2.mem, r, v)
            == if r == root && v == vpn { now } else { walk(s.mem, r, v) }
}

/// Frees a page that no page table maps.
pub open spec fn releases_unmapped(s: State, page: int, s2: State) -> bool {
    &&& same_cpu(s, s2) && s2.mem == s.mem && s2.tlb == s.tlb
    &&& s2.roots == s.roots && s2.pinned == s.pinned
    &&& (s.usage)(page) is UserFrame || (s.usage)(page) is Kernel
    &&& forall|r: int, v: int| (s.roots)(r) ==>
            !(#[trigger] walk(s.mem, r, v) matches Some(t) && t.u && t.page == page)
    &&& forall|p: int| #[trigger] (s2.usage)(p)
            == if p == page { Usage::Free } else { (s.usage)(p) }
}

pub open spec fn os_next(s: State, st: Step, s2: State) -> bool {
    &&& s.mode is Kernel
    &&& match st {
        Step::Private => {
            &&& same_book(s, s2)
            &&& s2.cr3 == s.cr3 && s2.tlb == s.tlb && s2.mode == s.mode && s2.gates == s.gates
            &&& forall|w: int| #![trigger (s2.mem)(w)]
                    (s.usage)(w / 512) is PageTable ==> (s2.mem)(w) == (s.mem)(w)
        },
        Step::Alloc { page, to } => {
            &&& same_cpu(s, s2) && s2.mem == s.mem && s2.tlb == s.tlb
            &&& s2.roots == s.roots && s2.pinned == s.pinned
            &&& (s.usage)(page) is Free
            &&& forall|p: int| #[trigger] (s2.usage)(p) == if p == page { to } else { (s.usage)(p) }
        },
        // The reference count is zero: no page table and no pending flush
        // refers to the page.
        Step::Release { page } => {
            &&& releases_unmapped(s, page, s2)
            &&& forall|v: int| !#[trigger] (s.pinned)(v, page)
        },
        Step::NewSpace { root } => {
            &&& same_cpu(s, s2) && s2.tlb == s.tlb && s2.pinned == s.pinned
            &&& !(s.roots)(root)
            &&& forall|r: int| #[trigger] (s2.roots)(r) == ((s.roots)(r) || r == root)
            &&& retypes_tables_only(s, s2)
            &&& tables_ok(s2)
            &&& forall|r: int, v: int| (s.roots)(r) ==>
                    #[trigger] walk(s2.mem, r, v) == walk(s.mem, r, v)
            &&& forall|v: int| !(#[trigger] walk(s2.mem, root, v) matches Some(t) && t.u)
        },
        Step::DropSpace { root } => {
            &&& same_cpu(s, s2) && s2.mem == s.mem && s2.tlb == s.tlb
            &&& s2.usage == s.usage && s2.pinned == s.pinned
            &&& root != s.cr3
            &&& forall|r: int| #[trigger] (s2.roots)(r) == ((s.roots)(r) && r != root)
        },
        Step::Map { root, vpn, t } => {
            &&& edits_table(s, s2, root, vpn, Some(t))
            &&& s2.pinned == s.pinned
            &&& walk(s.mem, root, vpn) is None
            &&& t.u && user_page((s.usage)(t.page))
        },
        // The removed page stays pinned if the TLB may still hold it.
        Step::Unmap { root, vpn } => {
            &&& edits_table(s, s2, root, vpn, None)
            &&& forall|v: int, p: int| #[trigger] (s.pinned)(v, p) ==> (s2.pinned)(v, p)
            &&& root == s.cr3 ==> forall|p: int| mapped(s, vpn, p) ==> #[trigger] (s2.pinned)(vpn, p)
        },
        // The TLB may keep the old permissions until the caller flushes it.
        Step::Protect { root, vpn, t } => {
            &&& edits_table(s, s2, root, vpn, Some(t))
            &&& s2.pinned == s.pinned
            &&& walk(s.mem, root, vpn) matches Some(old) && old.page == t.page && old.u == t.u
        },
        Step::Flush { vpns } => {
            &&& same_cpu(s, s2) && s2.mem == s.mem
            &&& s2.usage == s.usage && s2.roots == s.roots
            &&& forall|f: TlbEntry| #[trigger] (s2.tlb)(f) ==> (s.tlb)(f) && !vpns(f.vpn)
            &&& forall|v: int, p: int| #[trigger] (s2.pinned)(v, p) == ((s.pinned)(v, p) && !vpns(v))
        },
        // Loading CR3 drops every non-global entry, and user mappings are
        // never global.
        Step::Activate { root } => {
            &&& same_book(s, s2)
            &&& s2.mem == s.mem && s2.mode == s.mode && s2.gates == s.gates
            &&& (s.roots)(root) && s2.cr3 == root
            &&& forall|f: TlbEntry| #[trigger] (s2.tlb)(f) ==> (s.tlb)(f) && !f.t.u
        },
        Step::EnterUser => {
            &&& same_book(s, s2)
            &&& s2.mem == s.mem && s2.cr3 == s.cr3 && s2.tlb == s.tlb && s2.gates == s.gates
            &&& s2.mode is User
            &&& forall|w: int| #[trigger] (s2.trap_frame)(w) ==> (s.usage)(w / 512) is Kernel
        },
        _ => false,
    }
}

pub open spec fn next(s: State, st: Step, s2: State) -> bool { hw_next(s, st, s2) || os_next(s, st, s2) }

/// The state OSTD's boot code hands to the kernel.
pub open spec fn init(s: State) -> bool {
    &&& s.mode is Kernel
    &&& tables_ok(s)
    &&& forall|r: int| #[trigger] (s.roots)(r) <==> r == s.cr3
    &&& forall|v: int| !(#[trigger] walk(s.mem, s.cr3, v) matches Some(t) && t.u)
    &&& forall|f: TlbEntry| #[trigger] (s.tlb)(f) ==> !f.t.u
}

pub ghost struct Execution { pub states: spec_fn(nat) -> State, pub steps: spec_fn(nat) -> Step }

pub open spec fn valid(x: Execution) -> bool {
    &&& init((x.states)(0))
    &&& forall|i: nat| next(#[trigger] (x.states)(i), (x.steps)(i), (x.states)(i + 1))
}

// ---------------------------------------------------------------------------
// Theorem A
// ---------------------------------------------------------------------------

/// What a step taken in user mode may do.
pub open spec fn confined(s: State, st: Step, s2: State) -> bool {
    // 1. Every access hits a page the kernel gave to users, at an address the
    //    kernel mapped there, or unmapped without having flushed the TLB yet.
    &&& st matches Step::Access { e, .. } ==> {
        &&& user_page((s.usage)(e.t.page))
        &&& mapped(s, e.vpn, e.t.page) || (s.pinned)(e.vpn, e.t.page)
    }
    // 2. All other memory keeps its contents, except what the CPU itself
    //    writes: accessed and dirty bits, and the trap frame.
    &&& forall|w: int| #![trigger (s2.mem)(w)] !user_page((s.usage)(w / 512)) ==> {
        ||| (s2.mem)(w) == (s.mem)(w)
        ||| (s.usage)(w / 512) is PageTable && norm((s2.mem)(w)) == norm((s.mem)(w))
        ||| st is Trap && (s.trap_frame)(w) && (s.usage)(w / 512) is Kernel
    }
    // 3. The kernel is entered only through its gates.
    &&& s2.mode is Kernel ==> st is Trap && (s.gates)(s2.rip)
    // 4. User code cannot change the address space, the gates or OSTD's state.
    &&& s2.cr3 == s.cr3 && s2.gates == s.gates && same_book(s, s2)
}

/// Whatever the user program and the safe kernel do, user mode is confined.
pub open spec fn theorem_a() -> bool {
    forall|x: Execution, i: nat| #![trigger (x.states)(i)]
        valid(x) && (x.states)(i).mode is User
            ==> confined((x.states)(i), (x.steps)(i), (x.states)(i + 1))
}

// ---------------------------------------------------------------------------
// Proof for the model
// ---------------------------------------------------------------------------

pub open spec fn inv(s: State) -> bool {
    &&& tables_ok(s)
    &&& (s.roots)(s.cr3)
    &&& forall|r: int, v: int| (s.roots)(r) ==>
            (#[trigger] walk(s.mem, r, v) matches Some(t) ==> (t.u ==> user_page((s.usage)(t.page))))
    &&& forall|f: TlbEntry| #[trigger] (s.tlb)(f) && f.t.u ==>
            user_page((s.usage)(f.t.page))
            && (mapped(s, f.vpn, f.t.page) || (s.pinned)(f.vpn, f.t.page))
    &&& s.mode is User ==> forall|w: int| #[trigger] (s.trap_frame)(w) ==> (s.usage)(w / 512) is Kernel
}

/// A walk depends only on the page-table pages it reads.
proof fn walk_agree(m: Mem, m2: Mem, level: nat, table: int, vpn: int)
    requires
        1 <= level <= 4,
        forall|q: int, i: int| visits(m, level, table, vpn, q) && 0 <= i < 512
            ==> #[trigger] pte(m2, q, i) == pte(m, q, i),
    ensures
        walk_from(m2, level, table, vpn) == walk_from(m, level, table, vpn),
        forall|q: int| visits(m2, level, table, vpn, q) == visits(m, level, table, vpn, q),
    decreases level,
{
    let i = index(vpn, level);
    let e = pte(m, table, i);
    assert(visits(m, level, table, vpn, table));
    assert(0 <= i < 512);
    assert(pte(m2, table, i) == e);
    if present(e) && !is_leaf(e, level) {
        assert forall|q: int, j: int|
            visits(m, (level - 1) as nat, target(e), vpn, q) && 0 <= j < 512
            implies #[trigger] pte(m2, q, j) == pte(m, q, j) by {
            assert(visits(m, level, table, vpn, q));
        }
        walk_agree(m, m2, (level - 1) as nat, target(e), vpn);
        assert forall|q: int| visits(m2, level, table, vpn, q) == visits(m, level, table, vpn, q) by {
            assert(visits(m2, (level - 1) as nat, target(e), vpn, q)
                == visits(m, (level - 1) as nat, target(e), vpn, q));
        }
    }
}

/// Writes that spare page tables, up to accessed and dirty bits, change no walk.
proof fn tables_untouched(s: State, m2: Mem)
    requires
        tables_ok(s),
        forall|w: int| #![trigger m2(w)]
            (s.usage)(w / 512) is PageTable ==> norm(m2(w)) == norm((s.mem)(w)),
    ensures
        forall|r: int, v: int| (s.roots)(r) ==> #[trigger] walk(m2, r, v) == walk(s.mem, r, v),
        forall|r: int, v: int, q: int| (s.roots)(r) ==>
            #[trigger] visits(m2, 4, r, v, q) == visits(s.mem, 4, r, v, q),
{
    assert forall|r: int, v: int| (s.roots)(r) implies
        #[trigger] walk(m2, r, v) == walk(s.mem, r, v)
        && (forall|q: int| #[trigger] visits(m2, 4, r, v, q) == visits(s.mem, 4, r, v, q)) by {
        assert forall|q: int, i: int| visits(s.mem, 4, r, v, q) && 0 <= i < 512
            implies #[trigger] pte(m2, q, i) == pte(s.mem, q, i) by {
            assert((q * 512 + i) / 512 == q);
            let w = q * 512 + i;
            assert(norm(m2(w)) == norm((s.mem)(w)));
        }
        walk_agree(s.mem, m2, 4, r, v);
    }
    assert forall|r: int, v: int, q: int| (s.roots)(r) implies
        #[trigger] visits(m2, 4, r, v, q) == visits(s.mem, 4, r, v, q) by {
        assert(walk(m2, r, v) == walk(s.mem, r, v));
    }
}

proof fn hw_keeps_inv(s: State, st: Step, s2: State)
    requires inv(s), hw_next(s, st, s2),
    ensures inv(s2),
{
    assert forall|w: int| #![trigger (s2.mem)(w)] (s.usage)(w / 512) is PageTable
        implies norm((s2.mem)(w)) == norm((s.mem)(w)) by {
        if let Step::Access { e, off, a } = st {
            assert((e.t.page * 512 + off) / 512 == e.t.page);
        }
    }
    tables_untouched(s, s2.mem);
}

proof fn os_keeps_inv(s: State, st: Step, s2: State)
    requires inv(s), os_next(s, st, s2),
    ensures inv(s2),
{
    match st {
        Step::Private => { tables_untouched(s, s2.mem); },
        Step::Map { root, vpn, t } => {
            assert forall|f: TlbEntry| #[trigger] (s2.tlb)(f) && f.t.u implies
                user_page((s2.usage)(f.t.page))
                && (mapped(s2, f.vpn, f.t.page) || (s2.pinned)(f.vpn, f.t.page)) by {
                assert(walk(s2.mem, s.cr3, f.vpn) == walk(s2.mem, s.cr3, f.vpn));
            }
        },
        _ => {},
    }
}

proof fn next_keeps_inv(s: State, st: Step, s2: State)
    requires inv(s), next(s, st, s2),
    ensures inv(s2),
{
    hide(inv);
    hide(hw_next);
    hide(os_next);
    if hw_next(s, st, s2) { hw_keeps_inv(s, st, s2); } else { os_keeps_inv(s, st, s2); }
}

proof fn init_inv(s: State)
    requires init(s),
    ensures inv(s),
{
}

proof fn inv_always(x: Execution, i: nat)
    requires valid(x),
    ensures inv((x.states)(i)),
    decreases i,
{
    hide(inv);
    hide(next);
    hide(init);
    if i == 0 {
        init_inv((x.states)(0));
    } else {
        let j = (i - 1) as nat;
        inv_always(x, j);
        assert(next((x.states)(j), (x.steps)(j), (x.states)(j + 1)));
        next_keeps_inv((x.states)(j), (x.steps)(j), (x.states)(j + 1));
    }
}

proof fn user_step_confined(s: State, st: Step, s2: State)
    requires inv(s), s.mode is User, next(s, st, s2),
    ensures confined(s, st, s2),
{
    if let Step::Access { e, off, a } = st {
        assert((e.t.page * 512 + off) / 512 == e.t.page);
    }
}

pub proof fn theorem_a_holds()
    ensures theorem_a(),
{
    assert forall|x: Execution, i: nat| #![trigger (x.states)(i)]
        valid(x) && (x.states)(i).mode is User
        implies confined((x.states)(i), (x.steps)(i), (x.states)(i + 1)) by {
        inv_always(x, i);
        user_step_confined((x.states)(i), (x.steps)(i), (x.states)(i + 1));
    }
}

// ---------------------------------------------------------------------------
// The statement is not empty
// ---------------------------------------------------------------------------

/// Tables 1 -> 2 -> 3 -> 4 map virtual page 0 to page 5 once `on` is set.
spec fn demo_mem(on: bool) -> Mem {
    |w: int|
        if !on { 0u64 }
        else if w == 512 { 0x2007u64 }
        else if w == 1024 { 0x3007u64 }
        else if w == 1536 { 0x4007u64 }
        else if w == 2048 { 0x5007u64 }
        else { 0u64 }
}

spec fn demo_trans() -> Trans { Trans { page: 5, w: true, u: true, x: true } }

spec fn demo_entry() -> TlbEntry { TlbEntry { vpn: 0, t: demo_trans() } }

spec fn demo_state(on: bool, mode: Mode, cached: bool) -> State {
    State {
        mem: demo_mem(on),
        cr3: 1,
        tlb: |f: TlbEntry| cached && f == demo_entry(),
        mode,
        rip: 0,
        gates: |a: int| a == 0,
        trap_frame: |w: int| false,
        usage: |p: int| if 1 <= p <= 4 { Usage::PageTable } else if p == 5 { Usage::UserFrame }
            else { Usage::Kernel },
        roots: |r: int| r == 1,
        pinned: |v: int, p: int| false,
    }
}

proof fn demo_bits()
    ensures
        norm(0) == 0, !present(0),
        forall|k: u64| #![trigger norm(k)] k == 0x2007 || k == 0x3007 || k == 0x4007 || k == 0x5007
            ==> norm(k) == k && present(k) && writable(k) && user(k) && !huge(k) && !no_exec(k),
        target(0x2007) == 2, target(0x3007) == 3, target(0x4007) == 4, target(0x5007) == 5,
{
    assert(0u64 & !0x60u64 == 0 && 0u64 & 1 == 0) by (bit_vector);
    assert forall|k: u64| #![trigger norm(k)] k == 0x2007 || k == 0x3007 || k == 0x4007 || k == 0x5007
        implies norm(k) == k && present(k) && writable(k) && user(k) && !huge(k) && !no_exec(k) by {
        assert(k == 0x2007 || k == 0x3007 || k == 0x4007 || k == 0x5007 ==>
            k & !0x60u64 == k && k & 1 != 0 && k & 2 != 0 && k & 4 != 0 && k & 0x80 == 0
            && k & 0x8000_0000_0000_0000 == 0) by (bit_vector);
    }
    assert((0x2007u64 & 0x000f_ffff_ffff_f000) / 4096 == 2) by (bit_vector);
    assert((0x3007u64 & 0x000f_ffff_ffff_f000) / 4096 == 3) by (bit_vector);
    assert((0x4007u64 & 0x000f_ffff_ffff_f000) / 4096 == 4) by (bit_vector);
    assert((0x5007u64 & 0x000f_ffff_ffff_f000) / 4096 == 5) by (bit_vector);
}

proof fn spans()
    ensures span(1) == 1, span(2) == 512, span(3) == 262144, span(4) == 134217728,
        span(5) == 68719476736,
{
    reveal_with_fuel(span, 6);
}

proof fn demo_walks(on: bool)
    ensures
        forall|v: int| #[trigger] walk(demo_mem(on), 1, v)
            == if on && v == 0 { Some(demo_trans()) } else { None },
        forall|v: int, q: int| #[trigger] visits(demo_mem(on), 4, 1, v, q) ==> 1 <= q <= 4,
{
    demo_bits();
    spans();
    let m = demo_mem(on);
    assert forall|v: int| #[trigger] walk(m, 1, v)
        == if on && v == 0 { Some(demo_trans()) } else { None } by {
        reveal_with_fuel(walk_from, 5);
        let (a, b, c, d) = (index(v, 4), index(v, 3), index(v, 2), index(v, 1));
        assert(0 <= v < span(5) && a == 0 && b == 0 && c == 0 && d == 0 ==> v == 0);
    }
    assert forall|v: int, q: int| #[trigger] visits(m, 4, 1, v, q) implies 1 <= q <= 4 by {
        reveal_with_fuel(visits, 5);
        assert(0 <= index(v, 4) < 512 && 0 <= index(v, 3) < 512);
        assert(0 <= index(v, 2) < 512 && 0 <= index(v, 1) < 512);
    }
}

spec fn demo_states(i: nat) -> State {
    if i == 0 { demo_state(false, Mode::Kernel, false) }
    else if i == 1 { demo_state(true, Mode::Kernel, false) }
    else if i == 2 { demo_state(true, Mode::User, false) }
    else { demo_state(true, Mode::User, true) }
}

spec fn demo_steps(i: nat) -> Step {
    if i == 0 { Step::Map { root: 1, vpn: 0, t: demo_trans() } }
    else if i == 1 { Step::EnterUser }
    else if i == 2 { Step::Fill { e: demo_entry() } }
    else if i == 3 { Step::Access { e: demo_entry(), off: 0, a: Access::Write } }
    else { Step::Evict }
}

proof fn demo_map()
    ensures init(demo_states(0)), next(demo_states(0), demo_steps(0), demo_states(1)),
{
    demo_walks(false);
    demo_walks(true);
    let (s, s2) = (demo_states(0), demo_states(1));
    assert(s2.tlb =~= s.tlb && s2.gates =~= s.gates && s2.trap_frame =~= s.trap_frame);
    assert(tables_ok(s2));
    assert(edits_table(s, s2, 1, 0, Some(demo_trans())));
}

proof fn demo_next(i: nat)
    ensures next(demo_states(i), demo_steps(i), demo_states(i + 1)),
{
    let (s, s2) = (demo_states(i), demo_states(i + 1));
    if i == 0 {
        demo_map();
    } else if i == 1 {
        assert(os_next(s, demo_steps(i), s2));
    } else {
        demo_walks(true);
        assert(hw_next(s, demo_steps(i), s2));
    }
}

/// Some execution boots, maps a page, enters user mode, and writes to it.
pub proof fn user_write_happens()
    ensures exists|x: Execution, i: nat| valid(x) && (#[trigger] (x.states)(i)).mode is User
        && (x.steps)(i) matches Step::Access { a: Access::Write, .. },
{
    hide(next);
    hide(init);
    let x = Execution { states: |i: nat| demo_states(i), steps: |i: nat| demo_steps(i) };
    demo_map();
    assert forall|i: nat| next(#[trigger] (x.states)(i), (x.steps)(i), (x.states)(i + 1)) by {
        demo_next(i);
    }
    assert(valid(x));
    assert((x.states)(3).mode is User);
}

/// If a page could be freed before the TLB flush, user code could write to a
/// page that the kernel has taken back, and `confined` would reject it.
pub proof fn early_release_violates_confinement()
    ensures exists|s0: State, s1: State, s2: State, st: Step, s3: State|
        #[trigger] releases_unmapped(s0, 5, s1) && #[trigger] os_next(s1, Step::EnterUser, s2)
        && #[trigger] hw_next(s2, st, s3) && !confined(s2, st, s3) && inv(s0),
{
    demo_walks(false);
    // Virtual page 0 is unmapped, but its entry is still cached.
    let s0 = State {
        pinned: |v: int, p: int| v == 0 && p == 5, ..demo_state(false, Mode::Kernel, true)
    };
    let s1 = State { usage: |p: int| if p == 5 { Usage::Free } else { (s0.usage)(p) }, ..s0 };
    let s2 = State { mode: Mode::User, ..s1 };
    let st = Step::Access { e: demo_entry(), off: 0, a: Access::Write };
    let s3 = State { mem: |w: int| if w == 2560 { 7u64 } else { (s2.mem)(w) }, ..s2 };
    assert(inv(s0));
    assert(releases_unmapped(s0, 5, s1));
    assert(os_next(s1, Step::EnterUser, s2));
    assert(hw_next(s2, st, s3));
    assert(!user_page((s2.usage)(5)));
    assert(!confined(s2, st, s3));
}

} // verus!

fn main() {}
