// SPDX-License-Identifier: MPL-2.0
#![no_std]
/// Read the u64 at address `va`, as OSTD does after `paddr_to_vaddr`.
pub unsafe fn peek(va: usize) -> u64 { unsafe { *(va as *const u64) } }
