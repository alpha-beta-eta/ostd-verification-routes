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

pub ghost struct Pe {
    /// x0..x30; 31 is sp.
    pub x: IMap<int, u64>,
    pub nzcv: u64,
    /// System registers by the constants below; the domain is what may be
    /// accessed here without an exception.
    pub sys: IMap<int, u64>,
    pub mem: Mem,
    /// Virtual page numbers whose translation this PE may have cached.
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

} // verus!
