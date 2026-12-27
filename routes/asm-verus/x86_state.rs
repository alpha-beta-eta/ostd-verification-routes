// SPDX-License-Identifier: MPL-2.0
//! x86-64 (ring 0) abstract state and instruction helpers.
use vstd::prelude::*;

use crate::common::*;

verus! {

/// One device-visible access, in program order.
pub ghost enum Io {
    Load { addr: int, size: nat, val: nat },
    Store { addr: int, size: nat, val: nat },
}

pub ghost struct Cpu {
    /// General registers, indexed by the constants below.
    pub r: IMap<int, u64>,
    pub rflags: u64,
    /// Control registers and MSRs; the domain is what may be accessed here
    /// without #GP/#UD.
    pub sys: IMap<int, u64>,
    pub mem: Mem,
    /// MMIO accesses made so far.
    pub io: Seq<Io>,
    /// VMCS fields of the current VMCS; meaningful only if `vmcs_ptr` is Some.
    pub vmcs: IMap<int, u64>,
    pub vmcs_ptr: Option<u64>,
    pub vmx_on: bool,
    /// x87/SSE/AVX state, as an opaque value.
    pub fpu: int,
}

pub type CpuTok = Token<Cpu>;

pub spec const RAX: int = 0;
pub spec const RCX: int = 1;
pub spec const RDX: int = 2;
pub spec const RBX: int = 3;
pub spec const RSP: int = 4;
pub spec const RBP: int = 5;
pub spec const RSI: int = 6;
pub spec const RDI: int = 7;
// r8..r15 are 8..15

pub spec const CR0: int = 0x1_0000;
pub spec const CR2: int = 0x1_0002;
pub spec const CR3: int = 0x1_0003;
pub spec const CR4: int = 0x1_0004;
// MSRs use their own numbers
pub spec const EFER: int = 0xC000_0080;
pub spec const FS_BASE: int = 0xC000_0100;
pub spec const GS_BASE: int = 0xC000_0101;
pub spec const KERNEL_GS_BASE: int = 0xC000_0102;

// Ghost entries of `sys`: per-CPU facts that no register holds. They live in
// `sys` because they change with it when a task moves to another CPU. No
// instruction writes them; register numbers are never negative.
/// Address of this CPU's `.cpu_local` region, as chosen by the boot code.
pub spec const CPU_LOCAL_BASE: int = -1;
/// How many live guards or callers on this CPU rely on interrupts being off.
pub spec const IRQ_OFF_USERS: int = -2;

pub spec const CF: u64 = 0x1;
pub spec const ZF: u64 = 0x40;
pub spec const IF: u64 = 0x200;
pub spec const DF: u64 = 0x400;
/// CF, PF, AF, ZF, SF, OF: what arithmetic may change. An `asm!` without
/// `preserves_flags` may change these and DF must be clear at its end.
pub spec const ARITH_FLAGS: u64 = 0x8D5;

pub open spec fn setr(s: Cpu, i: int, v: u64) -> Cpu {
    Cpu { r: s.r.insert(i, v), ..s }
}

pub open spec fn setsys(s: Cpu, c: int, v: u64) -> Cpu {
    Cpu { sys: s.sys.insert(c, v), ..s }
}

pub open spec fn legal(s: Cpu, c: int) -> bool {
    s.sys.dom().contains(c)
}

/// Only arithmetic flags may differ.
pub open spec fn flags_ok(a: u64, b: u64) -> bool {
    a & !ARITH_FLAGS == b & !ARITH_FLAGS
}

/// Everything but the general registers is unchanged.
pub open spec fn same_but_r(s: Cpu, s2: Cpu) -> bool {
    s2 == (Cpu { r: s2.r, ..s })
}

/// `gs:[off]` is the CPU-local cell at offset `off` of this CPU. The boot and
/// trap entry code keep this true in the kernel; between a `swapgs` to the user
/// base and the one back it is false.
pub open spec fn gs_is_cpu_local_base(s: Cpu) -> bool {
    s.sys[GS_BASE] == s.sys[CPU_LOCAL_BASE]
}

/// What a kernel path that may sleep and move to another CPU still keeps.
pub open spec fn cpu_kept(s: Cpu, t: Cpu) -> bool {
    &&& gs_is_cpu_local_base(s) ==> gs_is_cpu_local_base(t)
    &&& t.sys[IRQ_OFF_USERS] == s.sys[IRQ_OFF_USERS]
}

pub open spec fn is_reg(i: int) -> bool {
    0 <= i < 16 && i != RSP
}

pub open spec fn cpu0() -> Cpu {
    Cpu {
        r: IMap::total(|i: int| 0u64),
        rflags: 2,
        sys: IMap::total(|c: int| 0u64),
        mem: IMap::total(|a: int| 0u8),
        io: Seq::empty(),
        vmcs: IMap::total(|f: int| 0u64),
        vmcs_ptr: None,
        vmx_on: false,
        fpu: 0,
    }
}

} // verus!
