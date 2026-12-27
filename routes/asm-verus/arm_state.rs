// SPDX-License-Identifier: MPL-2.0
//! AArch64 (EL1) abstract state and instruction helpers.
use vstd::prelude::*;

use crate::common::*;

verus! {

/// Barriers and TLB maintenance, in program order. What they order is given
/// by the architecture's memory model, which is not modelled here.
pub ghost enum Ev {
    /// Full name, e.g. "nshst", "nsh", "ish", "sy".
    Dsb(Seq<char>),
    Isb,
    TlbiVa(u64),
    TlbiAsid(u64),
    TlbiAll,
    /// Data cache maintenance by address, complete only after a later `dsb`.
    DcIvac(u64),
    DcCvac(u64),
    /// Device register access through memory.
    Load { addr: int, size: nat, val: nat },
    Store { addr: int, size: nat, val: nat },
}

/// What software has arranged on this CPU. No instruction reads it, but the
/// contracts need it. It changes only through `set_vbar` and the `axiom_*`
/// steps at the end of this file; each such step is a claim about the code
/// around it that a reviewer has to check.
pub ghost struct Sw {
    /// The running code stays on this CPU although IRQs may be on: it holds a
    /// `DisabledPreemptGuard`, or there are no tasks yet, or it calls nothing
    /// that may switch tasks. The last is enough because no interrupt switches
    /// tasks in kernel mode; `CpuSync::get` relies on it. See `pinned`.
    pub no_preempt: bool,
    /// How many pieces of code rely on IRQs being masked right now, such as
    /// live `DisabledLocalIrqGuard`s that still have to end first. Each holds
    /// an `IrqOffUser`.
    pub irq_off: nat,
    /// VBAR_EL1 has been set on this CPU.
    pub vec: bool,
    /// `inject_user_page_fault_handler` has run. `handle_user_page_fault`
    /// panics before that; afterwards it retries or uses the exception table.
    pub faults: bool,
    /// The timer's interrupt line is mapped and has its callback.
    pub timer_irq: bool,
    /// No other CPU runs kernel code.
    pub alone: bool,
    /// Bytes a device may be writing now. `axiom_lend` also takes them out of
    /// `mem`, so no contract says what they hold until `axiom_take_back`.
    pub lent: ISet<int>,
    /// Pages holding the kernel code, data and stacks in use, as VA[55:12].
    pub live: ISet<int>,
    /// Root page tables whose entries are complete and visible to this CPU's
    /// table walker, each with the output page number it gives a page.
    pub pt: IMap<u64, IMap<int, int>>,
}

pub ghost struct Pe {
    /// Which CPU this is.
    pub cpu: int,
    pub sw: Sw,
    /// x0..x30; 31 is sp.
    pub x: IMap<int, u64>,
    pub nzcv: u64,
    /// System registers by the constants below; the domain is what may be
    /// accessed here without an exception.
    pub sys: IMap<int, u64>,
    pub mem: Mem,
    /// Virtual page numbers, VA[55:12], whose translation this PE may have cached.
    pub tlb: ISet<int>,
    pub ev: Seq<Ev>,
    /// q0..q31.
    pub v: IMap<int, nat>,
    /// Bytes held in the data cache, which of them are dirty, and memory as a
    /// non-coherent device sees it (same reading as `riscv::Hart`).
    pub cache: IMap<int, u8>,
    pub dirty: ISet<int>,
    pub dram: Mem,
}

pub type PeTok = Token<Pe>;

pub spec const SP: int = 31;
pub spec const LR: int = 30;

pub spec const DAIF: int = 100;
pub spec const ESR_EL1: int = 101;
pub spec const FAR_EL1: int = 102;
pub spec const VBAR_EL1: int = 103;
pub spec const TPIDR_EL1: int = 104;
pub spec const TTBR0_EL1: int = 105;
pub spec const TTBR1_EL1: int = 106;
pub spec const TCR_EL1: int = 107;
pub spec const MAIR_EL1: int = 108;
pub spec const SCTLR_EL1: int = 109;
pub spec const CPACR_EL1: int = 110;
pub spec const CNTFRQ_EL0: int = 111;
pub spec const CNTVCT_EL0: int = 112;
pub spec const CTR_EL0: int = 113;
pub spec const ELR_EL1: int = 114;
pub spec const SPSR_EL1: int = 115;
pub spec const SP_EL0: int = 116;
pub spec const TPIDR_EL0: int = 117;
pub spec const FPCR: int = 118;
pub spec const FPSR: int = 119;
// add others in your own module, from 200 up

/// PSTATE.I in the layout of the DAIF register.
pub spec const DAIF_I: u64 = 0x80;

/// The CPU-local base of a CPU: `__cpu_local_start` for CPU 0.
pub uninterp spec fn cpu_base(cpu: int) -> u64;

/// The address of `__vectors` in trap.S.
pub uninterp spec fn vectors_addr() -> u64;

/// The frequency at which the system counter really counts.
pub uninterp spec fn counter_hz() -> u64;

pub open spec fn irq_masked(s: Pe) -> bool {
    s.sys[DAIF] & DAIF_I != 0
}

/// The running code cannot be moved to another CPU, nor another task run here,
/// unless it switches tasks by itself.
pub open spec fn pinned(s: Pe) -> bool {
    irq_masked(s) || s.sw.no_preempt
}

pub open spec fn setx(s: Pe, r: int, v: u64) -> Pe {
    Pe { x: s.x.insert(r, v), ..s }
}

pub open spec fn setsys(s: Pe, c: int, v: u64) -> Pe {
    Pe { sys: s.sys.insert(c, v), ..s }
}

pub open spec fn legal(s: Pe, c: int) -> bool {
    s.sys.dom().contains(c)
}

pub open spec fn emit(s: Pe, e: Ev) -> Pe {
    Pe { ev: s.ev.push(e), ..s }
}

/// Everything but the general registers is unchanged.
pub open spec fn same_but_x(s: Pe, s2: Pe) -> bool {
    s2 == (Pe { x: s2.x, ..s })
}

pub open spec fn is_reg(r: int) -> bool {
    0 <= r <= 30
}

pub open spec fn pe0() -> Pe {
    Pe {
        cpu: 0,
        sw: Sw {
            no_preempt: true,
            irq_off: 0,
            vec: false,
            faults: true,
            timer_irq: true,
            alone: true,
            lent: ISet::empty(),
            live: iset![1int],
            pt: IMap::total(|r: u64| IMap::total(|p: int| p)),
        },
        x: IMap::total(|r: int| 0u64),
        nzcv: 0,
        sys: IMap::total(|c: int| 0u64),
        mem: IMap::total(|a: int| 0u8),
        tlb: ISet::empty(),
        ev: Seq::empty(),
        v: IMap::total(|r: int| 0nat),
        cache: IMap::empty(),
        dirty: ISet::empty(),
        dram: IMap::total(|a: int| 0u8),
    }
}

/// trap.S puts `.balign 2048` before `__vectors`.
#[verifier::external_body]
pub proof fn axiom_vectors_addr()
    ensures
        vectors_addr() % 2048 == 0,
{
}

// ---- steps of the ghost state ----
// They describe no instruction and change nothing the hardware can see, except
// that taking a buffer back reveals what the device wrote.

/// Held by code that relies on IRQs being masked on CPU `cpu()`. It is linear,
/// so `enable_local` cannot be called before its holder gives it up.
#[verifier::external_body]
pub tracked struct IrqOffUser {
    _p: (),
}

impl IrqOffUser {
    pub uninterp spec fn cpu(&self) -> int;
}

/// A `DisabledLocalIrqGuard` starts to live.
#[verifier::external_body]
pub proof fn axiom_irq_off_begin(tracked h: &mut PeTok) -> (tracked u: IrqOffUser)
    requires
        irq_masked(old(h)@),
    ensures
        u.cpu() == old(h)@.cpu,
        final(h)@ == (Pe {
            sw: Sw { irq_off: old(h)@.sw.irq_off + 1, ..old(h)@.sw },
            ..old(h)@
        }),
{
    unimplemented!()
}

/// It ends, just before the `enable_local` in its `drop`, if there is one.
#[verifier::external_body]
pub proof fn axiom_irq_off_end(tracked h: &mut PeTok, tracked u: IrqOffUser)
    requires
        u.cpu() == old(h)@.cpu,
        old(h)@.sw.irq_off > 0,
    ensures
        final(h)@ == (Pe {
            sw: Sw { irq_off: (old(h)@.sw.irq_off - 1) as nat, ..old(h)@.sw },
            ..old(h)@
        }),
{
    unimplemented!()
}

/// The right to take back the bytes `bytes()`; `dirty()` were dirty when lent.
#[verifier::external_body]
pub tracked struct Lent {
    _p: (),
}

impl Lent {
    pub uninterp spec fn bytes(&self) -> ISet<int>;

    pub uninterp spec fn dirty(&self) -> ISet<int>;
}

/// `s` without the bytes `b`, which now belong to a device.
pub open spec fn lent_out(s: Pe, b: ISet<int>) -> Pe {
    Pe {
        sw: Sw { lent: s.sw.lent.union(b), ..s.sw },
        mem: s.mem.remove_keys(b),
        cache: s.cache.remove_keys(b),
        dirty: s.dirty.difference(b),
        dram: s.dram.remove_keys(b),
        ..s
    }
}

/// `s2` is `s` with `b` owned again. What the bytes hold is not known, and the
/// cache may hold an old copy, dirty only if it was so when lent.
pub open spec fn taken_back(s: Pe, b: ISet<int>, dirty: ISet<int>, s2: Pe) -> bool {
    &&& lent_out(s2, b) == (Pe { sw: Sw { lent: s.sw.lent.union(b), ..s.sw }, ..s })
    &&& s2.sw.lent == s.sw.lent.difference(b)
    &&& s2.mem.dom() == s.mem.dom().union(b)
    &&& s2.dram.dom() == s.dram.dom().union(b)
    &&& s2.cache.dom().subset_of(s.cache.dom().union(b))
    &&& s2.dirty.subset_of(s.dirty.union(dirty))
    &&& s2.dirty.subset_of(s2.cache.dom())
    &&& forall|i: int| #[trigger]
        b.contains(i) ==> s2.mem[i] == (if s2.cache.dom().contains(i) {
            s2.cache[i]
        } else {
            s2.dram[i]
        })
}

/// Nothing of `b` is left in the state. `cache_wf` and `lent_out` give this.
pub open spec fn can_take_back(s: Pe, b: ISet<int>) -> bool {
    &&& s.mem.dom().disjoint(b) && s.dram.dom().disjoint(b) && s.cache.dom().disjoint(b)
    &&& s.dirty.subset_of(s.cache.dom())
}

/// `axiom_take_back` promises nothing impossible: some state fits.
pub proof fn taken_back_sat(s: Pe, b: ISet<int>, dirty: ISet<int>) -> (s2: Pe)
    requires
        b.subset_of(s.sw.lent),
        can_take_back(s, b),
    ensures
        taken_back(s, b, dirty, s2),
{
    let ram = |m: Mem| IMap::new(
        |i: int| m.dom().contains(i) || b.contains(i),
        |i: int| if b.contains(i) { 0u8 } else { m[i] },
    );
    let s2 = Pe {
        sw: Sw { lent: s.sw.lent.difference(b), ..s.sw },
        mem: ram(s.mem),
        dram: ram(s.dram),
        ..s
    };
    let r = lent_out(s2, b);
    assert(r.mem =~= s.mem);
    assert(r.dram =~= s.dram);
    assert(r.cache =~= s.cache);
    assert(r.dirty =~= s.dirty);
    assert(r.sw.lent =~= s.sw.lent.union(b));
    assert(s2.mem.dom() =~= s.mem.dom().union(b));
    assert(s2.dram.dom() =~= s.dram.dom().union(b));
    s2
}

/// The driver hands `b` to a device that may write it.
#[verifier::external_body]
pub proof fn axiom_lend(tracked h: &mut PeTok, b: ISet<int>) -> (tracked l: Lent)
    requires
        b.subset_of(old(h)@.mem.dom()),
    ensures
        l.bytes() == b,
        l.dirty() == old(h)@.dirty.intersect(b),
        final(h)@ == lent_out(old(h)@, b),
{
    unimplemented!()
}

/// The device is done with the bytes.
#[verifier::external_body]
pub proof fn axiom_take_back(tracked h: &mut PeTok, tracked l: Lent)
    requires
        l.bytes().subset_of(old(h)@.sw.lent),
        can_take_back(old(h)@, l.bytes()),
    ensures
        taken_back(old(h)@, l.bytes(), l.dirty(), final(h)@),
{
    unimplemented!()
}

/// The caller states the other fields anew, for example after it has written a
/// page table, registered a handler or taken a `DisabledPreemptGuard`.
#[verifier::external_body]
pub proof fn axiom_set_sw(tracked h: &mut PeTok, sw: Sw)
    requires
        sw.irq_off == old(h)@.sw.irq_off,
        sw.lent == old(h)@.sw.lent,
        sw.vec == old(h)@.sw.vec,
    ensures
        final(h)@ == (Pe { sw, ..old(h)@ }),
{
    unimplemented!()
}

} // verus!
