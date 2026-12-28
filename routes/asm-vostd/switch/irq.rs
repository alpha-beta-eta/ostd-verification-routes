// SPDX-License-Identifier: MPL-2.0
//! Contracts for `sti`, `cli` and reading RFLAGS.
use vstd::prelude::*;

use super::{state::*, token::*};
use crate::cpu::CpuId;

verus! {

/// Maskable interrupts are enabled.
pub open spec fn irq_on(s: KCpu) -> bool {
    s.irq_on
}

pub open spec fn cli_asm(s: Cpu) -> Cpu {
    Cpu { rflags: s.rflags & !IF, ..s }  // cli
}

/// If interrupts were on, the task may have moved just before the instruction,
/// so only `moved` is left of what the caller knew.
pub open spec fn cli_ens(s: KCpu, s2: KCpu) -> bool {
    &&& !irq_on(s2)
    &&& moved(s, s2)
    &&& !irq_on(s) ==> s2 == s
}

/// `s` is what the caller knew, `m` the machine when the instruction executes.
pub proof fn cli_ok(s: KCpu, m: Cpu, cpu: CpuId)
    requires
        moved(s, view_of(m, cpu)),
        !irq_on(s) ==> view_of(m, cpu) == s,
    ensures
        cli_ens(s, view_of(cli_asm(m), cpu)),
        view_of(cli_asm(m), cpu) == (KCpu { irq_on: false, ..view_of(m, cpu) }),
{
    let f = m.rflags;
    assert((f & !IF) & IF == 0) by (bit_vector);
}

/// `sti; nop`. A handler may run at once and switch tasks.
pub open spec fn sti_ens(s: KCpu, s2: KCpu) -> bool {
    irq_on(s2) && moved(s, s2)
}

/// `pushfq; pop r`. IF is the same on every CPU this task runs on.
pub open spec fn read_rflags_ens(s: KCpu, on: bool, s2: KCpu) -> bool {
    &&& on == irq_on(s)
    &&& irq_on(s2) == irq_on(s)
    &&& moved(s, s2)
    &&& !irq_on(s) ==> s2 == s
}

/// Lends out an optional token.
pub proof fn reborrow<'a, 'b>(tracked o: &'a mut Option<&'b mut CpuTok>) -> (tracked r: Option<&'a mut CpuTok>)
    ensures
        *old(o) matches Some(c0) ==> {
            &&& r matches Some(c) && c@ == c0@
            &&& *final(o) matches Some(c1) && c1@ == final(r->Some_0)@ && final(c1)@ == final(c0)@
        },
        *old(o) is None ==> r is None && *final(o) is None,
{
    match o {
        Some(c) => Some(&mut **c),
        None => None,
    }
}

} // verus!
