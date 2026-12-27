#!/usr/bin/env python3
"""Check that the source lines the model transcribes are where and what it says they are."""
import json
import re
import subprocess
import sys
from pathlib import Path

from model import VERSIONS

ast, crates = Path(sys.argv[1]), Path(sys.argv[2])
tdx = crates / f"tdx-guest-{VERSIONS['tdx-guest']}"
ANCHORS = [  # (root, file, line, text on that line)
    (ast, "ostd/src/arch/x86/irq/ops.rs", 10, "x86_64::instructions::interrupts::enable();"),
    (ast, "ostd/src/arch/x86/irq/ops.rs", 14, "x86_64::instructions::nop();"),
    (ast, "ostd/src/arch/x86/irq/ops.rs", 36, 'core::arch::asm!("sti", "hlt", options(nomem, nostack, preserves_flags),)'),
    (ast, "ostd/src/arch/x86/trap/mod.rs", 166, 'let ve_info = tdcall::get_veinfo().expect("#VE handler: fail to get VE info\\n");'),
    (ast, "ostd/src/arch/x86/trap/mod.rs", 169, "enable_local_if(was_irq_enabled);"),
    (ast, "ostd/src/arch/x86/trap/mod.rs", 171, "handle_virtual_exception(&mut trapframe_wrapper, &ve_info);"),
    (ast, "ostd/src/arch/x86/trap/mod.rs", 173, "disable_local_if(was_irq_enabled);"),
    (ast, "ostd/src/arch/x86/trap/trap.S", 133, "iretq"),
    (ast, "ostd/src/task/preempt/mod.rs", 29, "let irq_guard = crate::irq::disable_local();"),
    (ast, "ostd/src/task/preempt/mod.rs", 31, "if cpu_local::need_preempt() {"),
    (ast, "ostd/src/task/preempt/mod.rs", 36, "crate::arch::irq::enable_local_and_halt();"),
    (ast, "ostd/src/task/preempt/mod.rs", 39, "super::scheduler::might_preempt();"),
    (ast, "ostd/src/task/scheduler/mod.rs", 516, "cpu_local::set_need_preempt();"),
    (ast, "ostd/src/irq/bottom_half.rs", 60, "crate::arch::irq::enable_local();"),
    (ast, "ostd/src/timer/mod.rs", 25, "pub const TIMER_FREQ: u64 = 1000;"),
    (tdx, "src/lib.rs", 149, "hlt();"),
    (tdx, "src/tdvmcall.rs", 81, "let interrupt_blocked = !rflags::read().contains(RFlags::INTERRUPT_FLAG);"),
    (tdx, "src/tdvmcall.rs", 84, "r12: interrupt_blocked as u64,"),
    (tdx, "src/tdvmcall.rs", 87, "let _ = td_vmcall(&mut args);"),
    (crates / "x86_64-0.15.5", "src/structures/idt.rs", 939, "bits: 0b1110_0000_0000, // Default to a 64-bit Interrupt Gate"),
]

bad = []
head = subprocess.run(["git", "-C", ast, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
if head != VERSIONS["asterinas"]:
    bad.append({"head": head})
lock = (ast / "Cargo.lock").read_text()
for name, version in (("tdx-guest", VERSIONS["tdx-guest"]), ("x86_64", "0.15.5")):
    if f'name = "{name}"\nversion = "{version}"\n' not in lock:
        bad.append({"lock": name})
for root, file, line, text in ANCHORS:
    got = (root / file).read_text().splitlines()[line - 1].strip()
    if got != text:
        bad.append({"file": file, "line": line, "got": got, "want": text})
# The interrupt path from kernel mode must not reschedule: nothing in ostd/src/irq or trap/ calls it.
for d in ("ostd/src/irq", "ostd/src/arch/x86/trap"):
    for f in (ast / d).rglob("*.rs"):
        if re.search(r"\b(might_preempt|reschedule)\b", f.read_text()):
            bad.append({"reschedules": str(f)})
print(json.dumps({"anchors": len(ANCHORS), "bad": bad}))
sys.exit(bool(bad))
