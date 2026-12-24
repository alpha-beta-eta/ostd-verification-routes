// SPDX-License-Identifier: MPL-2.0
// Probe derived from Asterinas OSTD 12374d133; see probes/cases.json.
#![no_std]
#[repr(C)] pub struct CalleeRegs { rsp: u64, rbx: u64, rbp: u64, r12: u64, r13: u64, r14: u64, r15: u64 }
#[repr(C)] pub struct TaskContext { regs: CalleeRegs, rip: usize }
unsafe extern "C" { pub unsafe fn context_switch(nxt: *const TaskContext, cur: *mut TaskContext); }
pub unsafe fn do_switch(nxt: *const TaskContext, cur: *mut TaskContext) { unsafe { context_switch(nxt, cur) } }
pub fn set_ip(c: &mut TaskContext, ip: usize) { c.rip = ip; }
pub unsafe fn write_cr3(v: u64) { unsafe { core::arch::asm!("mov cr3, {}", in(reg) v, options(nostack, preserves_flags)) } }
