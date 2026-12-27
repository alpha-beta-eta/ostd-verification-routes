// SPDX-License-Identifier: MPL-2.0
//! Specs for every `asm!`/`global_asm!` in OSTD (asterinas 2912c5390).
//! The format is described in README.md; `check.py` enforces it.
#![allow(unused, non_snake_case)]
pub mod common;
pub mod riscv;
pub mod x86_state;
pub mod x86;
pub mod x86_sys;
pub mod arm_state;
pub mod arm;
pub mod arm_sys;
pub mod loongarch;
pub mod usage;
pub mod ext_x86;
pub mod ext_riscv;
pub mod ext_loongarch;
