// SPDX-License-Identifier: MPL-2.0
//! One Arm CPU changing one page table entry and flushing it, with the hardware
//! acting on its own in between: a store buffer, a table walker that refills the
//! TLB at any time, TLB invalidations that complete later, and translations made
//! early for instructions already fetched. One virtual page, one CPU.
use vstd::prelude::*;

use crate::arm::*;
use crate::arm_state::*;

verus! {

/// The program's instructions. An entry is the output page, or None if invalid.
pub ghost enum Op {
    Store(Option<int>),
    DsbSt,  // waits for earlier stores
    Tlbi,
    Dsb,  // waits for earlier stores and invalidations
    Isb,  // drops translations made early
    Access,
}

pub ghost struct St {
    pub pc: nat,
    pub sb: Option<Option<int>>,  // the store the walker cannot see yet
    pub pte: Option<int>,  // the entry as the walker reads it
    pub walks: ISet<int>,  // read by a walk, not in the TLB yet
    pub tlb: ISet<int>,
    pub early: ISet<int>,  // held by instructions fetched ahead
    pub tlbi: bool,  // issued, not complete
    pub used: ISet<int>,  // pages the program's accesses went to
}

/// One step. `Exec` runs the next instruction; `Use(p)` runs an `Access` that goes
/// to page p. The others are the hardware's, possible at any time.
pub ghost enum Step {
    Exec,
    Use(int),
    Fault,
    Drain,
    Walk,
    Fill(int),
    Evict(int),
    Early(int),
    TlbiDone,
}

pub open spec fn apply(prog: Seq<Op>, s: St, l: Step) -> Option<St> {
    let n = St { pc: s.pc + 1, ..s };
    let at = s.pc < prog.len();
    match l {
        Step::Exec => if !at { None } else {
            match prog[s.pc as int] {
                Op::Store(v) => if s.sb is None { Some(St { sb: Some(v), ..n }) } else { None },
                Op::DsbSt => if s.sb is None { Some(n) } else { None },
                Op::Tlbi => if !s.tlbi { Some(St { tlbi: true, ..n }) } else { None },
                Op::Dsb => if s.sb is None && !s.tlbi { Some(n) } else { None },
                Op::Isb => Some(St { early: ISet::empty(), ..n }),
                Op::Access => None,
            }
        },
        Step::Use(p) => if at && prog[s.pc as int] is Access && (s.early.contains(p)
            || s.tlb.contains(p) || s.pte == Some(p)) {
            Some(St { used: s.used.insert(p), ..n })
        } else { None },
        Step::Fault => if at && prog[s.pc as int] is Access && s.pte is None { Some(n) } else { None },
        Step::Drain => match s.sb { Some(v) => Some(St { sb: None, pte: v, ..s }), None => None },
        Step::Walk => match s.pte { Some(p) => Some(St { walks: s.walks.insert(p), ..s }), None => None },
        Step::Fill(p) => if s.walks.contains(p) {
            Some(St { walks: s.walks.remove(p), tlb: s.tlb.insert(p), ..s })
        } else { None },
        Step::Evict(p) => Some(St { tlb: s.tlb.remove(p), ..s }),
        Step::Early(p) => if s.tlb.contains(p) || s.pte == Some(p) {
            Some(St { early: s.early.insert(p), ..s })
        } else { None },
        // Completion also ends the walks that read the entry before it.
        Step::TlbiDone => if s.tlbi {
            Some(St { tlbi: false, tlb: ISet::empty(), walks: ISet::empty(), ..s })
        } else { None },
    }
}

pub open spec fn run(prog: Seq<Op>, s: St, ls: Seq<Step>) -> Option<St>
    decreases ls.len(),
{
    if ls.len() == 0 { Some(s) } else {
        match run(prog, s, ls.drop_last()) {
            Some(m) => apply(prog, m, ls.last()),
            None => None,
        }
    }
}

/// `old` is mapped and may be cached anywhere.
pub open spec fn init(old: int) -> St {
    St {
        pc: 0, sb: None, pte: Some(old), walks: iset![old], tlb: iset![old], early: iset![old],
        tlbi: false, used: ISet::empty(),
    }
}

/// `tlb_flush_addr` after the store of the new entry, then an access.
pub open spec fn flush(v: Option<int>) -> Seq<Op> {
    seq![Op::Store(v), Op::DsbSt, Op::Tlbi, Op::Dsb, Op::Isb, Op::Access]
}

pub open spec fn only(s: ISet<int>, v: Option<int>) -> bool {
    forall|p: int| #[trigger] s.contains(p) ==> v == Some(p)
}

pub open spec fn inv(s: St, v: Option<int>) -> bool {
    &&& s.pc == 0 ==> s.sb is None
    &&& s.pc == 1 ==> s.sb == Some(v) || (s.sb is None && s.pte == v)
    &&& s.pc >= 2 ==> s.sb is None && s.pte == v
    &&& s.pc <= 2 ==> !s.tlbi
    &&& s.pc >= 4 ==> !s.tlbi
    &&& s.pc >= 3 && !s.tlbi ==> only(s.tlb, v) && only(s.walks, v)
    &&& s.pc >= 5 ==> only(s.early, v)
    &&& only(s.used, v)
}

/// After the flush no access reaches a page other than the new one, whatever the
/// hardware did and however often it refilled the TLB. With `v` None: none at all.
pub proof fn flush_ok(old: int, v: Option<int>, ls: Seq<Step>)
    requires
        run(flush(v), init(old), ls) is Some,
    ensures
        inv(run(flush(v), init(old), ls)->0, v),
        only((run(flush(v), init(old), ls)->0).used, v),
    decreases ls.len(),
{
    if ls.len() > 0 {
        flush_ok(old, v, ls.drop_last());
    }
}

/// The model does run to the end: the theorem is not about nothing.
pub proof fn flush_runs(old: int, new: int) -> (ls: Seq<Step>)
    ensures
        run(flush(Some(new)), init(old), ls) is Some,
        (run(flush(Some(new)), init(old), ls)->0).used.contains(new),
{
    let ls = seq![Step::Exec, Step::Drain, Step::Exec, Step::Exec, Step::TlbiDone, Step::Walk,
        Step::Fill(new), Step::Exec, Step::Exec, Step::Use(new)];
    unroll(flush(Some(new)), init(old), ls);
    reveal_with_fuel(runf, 13);
    ls
}

// ---- the four instructions are needed, and their order ----

pub open spec fn stale(prog: Seq<Op>, ls: Seq<Step>) -> bool {
    run(prog, init(1), ls) is Some && (run(prog, init(1), ls)->0).used.contains(1)
}

/// Front-to-back execution, which the solver unfolds easily.
pub open spec fn runf(prog: Seq<Op>, s: St, ls: Seq<Step>, i: nat) -> Option<St>
    decreases i,
{
    if i == 0 { Some(s) } else {
        match runf(prog, s, ls, (i - 1) as nat) {
            Some(m) => apply(prog, m, ls[i - 1]),
            None => None,
        }
    }
}

pub proof fn runf_ok(prog: Seq<Op>, s: St, ls: Seq<Step>, i: nat)
    requires
        i <= ls.len(),
    ensures
        run(prog, s, ls.take(i as int)) == runf(prog, s, ls, i),
    decreases i,
{
    if i > 0 {
        runf_ok(prog, s, ls, (i - 1) as nat);
        assert(ls.take(i as int).drop_last() =~= ls.take(i - 1));
    }
}

pub proof fn unroll(prog: Seq<Op>, s: St, ls: Seq<Step>)
    requires
        ls.len() <= 12,
    ensures
        run(prog, s, ls) == runf(prog, s, ls, ls.len()),
        ls.len() > 0 ==> runf(prog, s, ls, ls.len()) == (match runf(prog, s, ls, (ls.len() - 1) as nat) {
            Some(m) => apply(prog, m, ls[ls.len() - 1]),
            None => None,
        }),
{
    runf_ok(prog, s, ls, ls.len());
    assert(ls.take(ls.len() as int) =~= ls);
}

/// No `dsb nshst`: the invalidation completes while the store is still buffered,
/// and the walker reloads the old entry.
pub proof fn no_dsbst() -> (ls: Seq<Step>)
    ensures
        stale(seq![Op::Store(None), Op::Tlbi, Op::Dsb, Op::Isb, Op::Access], ls),
{
    let prog = seq![Op::Store(None), Op::Tlbi, Op::Dsb, Op::Isb, Op::Access];
    let ls = seq![Step::Exec, Step::Exec, Step::TlbiDone, Step::Walk, Step::Fill(1), Step::Drain,
        Step::Exec, Step::Exec, Step::Use(1)];
    unroll(prog, init(1), ls);
    reveal_with_fuel(runf, 13);
    ls
}

/// No `tlbi`.
pub proof fn no_tlbi() -> (ls: Seq<Step>)
    ensures
        stale(seq![Op::Store(None), Op::DsbSt, Op::Dsb, Op::Isb, Op::Access], ls),
{
    let prog = seq![Op::Store(None), Op::DsbSt, Op::Dsb, Op::Isb, Op::Access];
    let ls = seq![Step::Exec, Step::Drain, Step::Exec, Step::Exec, Step::Exec, Step::Use(1)];
    unroll(prog, init(1), ls);
    reveal_with_fuel(runf, 13);
    ls
}

/// No `dsb nsh`: the access runs before the invalidation completes.
pub proof fn no_dsb() -> (ls: Seq<Step>)
    ensures
        stale(seq![Op::Store(None), Op::DsbSt, Op::Tlbi, Op::Isb, Op::Access], ls),
{
    let prog = seq![Op::Store(None), Op::DsbSt, Op::Tlbi, Op::Isb, Op::Access];
    let ls = seq![Step::Exec, Step::Drain, Step::Exec, Step::Exec, Step::Exec, Step::Use(1)];
    unroll(prog, init(1), ls);
    reveal_with_fuel(runf, 13);
    ls
}

/// No `isb`: the access was translated before the flush.
pub proof fn no_isb() -> (ls: Seq<Step>)
    ensures
        stale(seq![Op::Store(None), Op::DsbSt, Op::Tlbi, Op::Dsb, Op::Access], ls),
{
    let prog = seq![Op::Store(None), Op::DsbSt, Op::Tlbi, Op::Dsb, Op::Access];
    let ls = seq![Step::Exec, Step::Drain, Step::Exec, Step::Exec, Step::TlbiDone, Step::Exec,
        Step::Use(1)];
    unroll(prog, init(1), ls);
    reveal_with_fuel(runf, 13);
    ls
}

/// Flush first, change the entry afterwards: the walker refills in between.
pub proof fn flush_first() -> (ls: Seq<Step>)
    ensures
        stale(seq![Op::DsbSt, Op::Tlbi, Op::Dsb, Op::Isb, Op::Store(None), Op::Access], ls),
{
    let prog = seq![Op::DsbSt, Op::Tlbi, Op::Dsb, Op::Isb, Op::Store(None), Op::Access];
    let ls = seq![Step::Exec, Step::Exec, Step::TlbiDone, Step::Walk, Step::Fill(1), Step::Exec,
        Step::Exec, Step::Exec, Step::Drain, Step::Use(1)];
    unroll(prog, init(1), ls);
    reveal_with_fuel(runf, 13);
    ls
}

// ---- tie to the per-site spec ----

/// What an event of `Pe::ev` is for the page `vpn` here.
pub open spec fn op_of(e: Ev, vpn: u64) -> Option<Op> {
    if e == Ev::Dsb("nshst"@) { Some(Op::DsbSt) }
    else if full_dsb(e) { Some(Op::Dsb) }
    else if e == Ev::Isb { Some(Op::Isb) }
    else if e == Ev::TlbiVa(vpn) { Some(Op::Tlbi) }
    else { None }
}

/// The barriers that `tlb_flush_addr` guarantees in asm-verus are the middle of
/// `flush`, so `flush_ok` speaks about that contract.
pub proof fn tied(s: Pe, vpn: u64, s2: Pe, v: Option<int>)
    requires
        tlb_flush_addr_ens(s, vpn, s2),
    ensures
        s2.ev.len() == s.ev.len() + 4,
        forall|i: int| 0 <= i < 4 ==> op_of(#[trigger] s2.ev[s.ev.len() + i], vpn) == Some(flush(v)[i + 1]),
{
    dsb_kinds();
    let n = s.ev.len() as int;
    assert(s2.ev[n] == Ev::Dsb("nshst"@));
    assert(s2.ev[n + 1] == Ev::TlbiVa(vpn));
    assert(s2.ev[n + 2] == Ev::Dsb("nsh"@));
    assert(s2.ev[n + 3] == Ev::Isb);
}

} // verus!
