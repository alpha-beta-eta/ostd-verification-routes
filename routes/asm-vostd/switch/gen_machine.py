#!/usr/bin/env python3
"""Writes the vostd copies of the x86 model from routes/asm-verus.
usage: gen_machine.py <vostd>/ostd/specs/arch/x86/asm"""
import pathlib, re, sys
src = pathlib.Path(__file__).resolve().parents[2] / "asm-verus"
out = pathlib.Path(sys.argv[1])
HEAD = "// Copied from anneal-ostd-eval routes/asm-verus (Verus specs of OSTD assembly).\n"

def once(s, a, b):
    assert s.count(a) == 1, (s.count(a), a)
    return s.replace(a, b)

(out / "common.rs").write_text(HEAD + (src / "common.rs").read_text(encoding="utf8"), encoding="utf8", newline="\n")
st = (src / "x86_state.rs").read_text(encoding="utf8")
st = once(st, "use crate::common::*;", "use super::common::*;")
st = once(st, "pub type CpuTok = Token<Cpu>;\n\n", "")  # see token.rs
(out / "state.rs").write_text(HEAD + st, encoding="utf8", newline="\n")

t = (src / "x86_sys.rs").read_text(encoding="utf8")
def item(name):
    """An item from its doc comment to the closing brace in column 0."""
    m = re.search(r"(?m)^(?:///.*\n)*pub (?:open spec|proof) fn " + name + r"\([\s\S]*?\n\}\n", t)
    assert m, name
    return m.group(0)
a = t.index("/// `TaskContext`: rsp, rbx, rbp")
b = t.index("/// Task A calls context_switch (`a` to `a2`)")
body = "".join(l for l in t[a:b].splitlines(True) if not re.match(r"// (@site|作用|前提|保证|注意)", l))
(out / "machine.rs").write_text(HEAD + """// SPDX-License-Identifier: MPL-2.0
//! `switch.S`: `context_switch`, `first_context_switch`, `kernel_task_entry_wrapper`.
use vstd::prelude::*;

use super::common::*;
use super::state::*;

verus! {

/// A CPU and its instruction pointer.
pub ghost struct Mach {
    pub c: Cpu,
    pub rip: u64,
}

""" + "\n".join(item(n) for n in ["store", "push", "mem_frame2"]) + "\n" + body
  + "\n".join(item(n) for n in ["task_entry_wrapper_asm", "task_entry_ok"]) + "\n} // verus!\n", encoding="utf8", newline="\n")
