// SPDX-License-Identifier: MPL-2.0
//! What a token may say about a CPU while Rust code runs on it.
//!
//! The view has no general registers, arithmetic flags or memory: the compiler
//! changes them without any call that could take the token.
use vstd::prelude::*;

use super::{common::*, state::*};
use crate::cpu::CpuId;

verus! {

pub ghost struct KCpu {
    pub cpu: CpuId,
    /// RFLAGS.IF.
    pub irq_on: bool,
    /// Control registers and MSRs.
    pub sys: IMap<int, u64>,
}

pub type CpuTok = Token<KCpu>;

pub open spec fn view_of(c: Cpu, cpu: CpuId) -> KCpu {
    KCpu { cpu, irq_on: c.rflags & IF != 0, sys: c.sys }
}

/// `gs:[off]` is this CPU's own cell. Holds whenever Rust code runs.
pub open spec fn kernel_ok(s: KCpu) -> bool {
    s.sys[GS_BASE] == s.sys[CPU_LOCAL_BASE]
}

/// What survives a moment with interrupts on. Not even `cpu` does: that a task keeps its
/// CPU then is not promised here. OSTD at 2912c5390 does not switch tasks in interrupt
/// handlers, so this is weaker than what holds there.
pub open spec fn moved(s: KCpu, s2: KCpu) -> bool {
    kernel_ok(s) ==> kernel_ok(s2)
}

/// What survives foreign code that runs with interrupts off, such as a schedule
/// handler that loads another page table.
pub open spec fn stayed(s: KCpu, s2: KCpu) -> bool {
    &&& s2.cpu == s.cpu
    &&& !s2.irq_on
    &&& kernel_ok(s) ==> kernel_ok(s2)
}

} // verus!
