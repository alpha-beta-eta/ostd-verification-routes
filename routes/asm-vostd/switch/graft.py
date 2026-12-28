#!/usr/bin/env python3
"""Applies the experiment to a vostd checkout at d31b644c7 with irq.patch applied.
usage: graft.py <vostd>"""
import pathlib, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent
v = pathlib.Path(sys.argv[1])
subprocess.run(["git", "merge-base", "--is-ancestor", "d31b644c7", "HEAD"], cwd=v, check=True)

def edit(path, *pairs):
    p = v / path
    s = p.read_text()
    for a, b in pairs:
        assert s.count(a) == 1, (path, s.count(a), a)
        s = s.replace(a, b)
    p.write_text(s)

asm = v / "ostd/specs/arch/x86/asm"
subprocess.run([sys.executable, here / "gen_machine.py", asm], check=True)
for f in ("token.rs", "irq.rs", "switch.rs"):
    shutil.copyfile(here / f, asm / f)
shutil.copyfile(here / "task_switch.rs", v / "ostd/specs/task/switch.rs")
for f in ("switch_trusted.rs", "processor.rs"):
    shutil.copyfile(here / f, v / "ostd/src/task" / f)

edit("ostd/specs/arch/x86/asm/mod.rs", ("pub mod irq;", "pub mod irq;\npub mod machine;\npub mod switch;\npub mod token;"))
edit("ostd/specs/task/mod.rs", ("pub mod cpu_local;", "pub mod cpu_local;\npub mod switch;"))
for f in ("ostd/src/arch/x86/irq/ops.rs", "ostd/src/irq/guard.rs"):
    edit(f, ("asm::{irq::*, state::*}", "asm::{irq::*, token::*}"))

# The CPU-local cells, without the allocator-backed storage.
(v / "ostd/src/cpu/local/cell_only.rs").write_text("""// SPDX-License-Identifier: MPL-2.0
//! The part of `mod.rs` that `cpu_local_cell!` needs.
mod cell;
pub(crate) mod single_instr;

pub use cell::CpuLocalCell;
pub(crate) use cell::CpuLocalPtr;

// These symbols are provided by the linker script.
unsafe extern "C" {
    fn __cpu_local_start();
    fn __cpu_local_end();
}

mod is_used {
    pub(super) fn debug_set_true() {}
}
""")
edit("Cargo.toml", ("# num-traits = ", "num-traits = "))
edit("ostd/Cargo.toml", ("# num-traits.workspace", "num-traits.workspace"))
# Only this entry: letting cargo resolve again also upgrades unrelated crates.
lock = (v / "Cargo.lock").read_text().split("\n[[package]]\n")
new = """name = "num-traits"
version = "0.2.19"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "071dfc062690e90b734c0b2273ce72ad0ffa95f0c74596bc250dcfd960262841"
dependencies = [
 "autocfg",
]
"""
name = lambda e: e.split('"')[1]
i = next(i for i, e in enumerate(lock) if i > 0 and name(e) > "num-traits")
lock.insert(i, new)
j = next(j for j, e in enumerate(lock) if j > 0 and name(e) == "ostd")
deps = lock[j].index("dependencies = [\n") + len("dependencies = [\n")
end = lock[j].index("]", deps)
names = sorted(lock[j][deps:end].splitlines(True) + [' "num-traits",\n'])
lock[j] = lock[j][:deps] + "".join(names) + lock[j][end:]
(v / "Cargo.lock").write_text("\n[[package]]\n".join(lock))
edit("ostd/src/cpu/mod.rs", ("// pub mod local;", '#[path = "local/cell_only.rs"]\npub mod local;'))
edit("ostd/src/arch/x86/cpu/mod.rs", ("/*pub mod local;*/", "pub mod local;"))

edit("ostd/src/irq/guard.rs",
  ("""    pub(crate) unsafe fn assume_disabled() -> Self {
        debug_assert!""", """    #[verus_verify(external_body)]
    #[verus_spec(ret =>
        with Tracked(cpu): Tracked<&CpuTok>,
        requires !irq_on(cpu@),
        ensures ret.was_enabled_spec(),
    )]
    pub(crate) unsafe fn assume_disabled() -> Self {
        debug_assert!"""),
  ("""} // verus!
impl DisabledLocalIrqGuard {
    /// Creates a guard""", """} // verus!
#[verus_verify]
impl DisabledLocalIrqGuard {
    /// `drop(self)` with a ghost argument.
    #[verus_spec(
        with Tracked(cpu): Tracked<&mut CpuTok>,
        ensures
            self.was_enabled_spec() ==> sti_ens(old(cpu)@, final(cpu)@),
            !self.was_enabled_spec() ==> final(cpu)@ == old(cpu)@,
    )]
    pub(crate) fn release(self) {
        #[verus_spec(with Tracked(Some(cpu)))]
        self.restore();
        core::mem::forget(self);
    }

    /// Creates a guard"""))

edit("ostd/src/task/mod.rs",
  ("/*mod processor;*/", "mod processor;"),
  ("pub mod scheduler;\n", "pub mod scheduler;\nmod switch_trusted;\n"),
  ("""/*use crate::{
    arch::task::TaskContext,
    irq::{DisabledLocalIrqGuard, InterruptLevel},
    prelude::*,
};
""", """use alloc::sync::Arc;
use core::cell::SyncUnsafeCell;

use spin::Once;
use vstd::{atomic_ghost::*, resource::Loc};

use crate::{
    arch::task::TaskContext,
    irq::DisabledLocalIrqGuard,
    specs::task::switch::*,
};
"""),
  ("""    POST_SCHEDULE_HANDLER.call_once(|| handler);
}

*/
""", """    POST_SCHEDULE_HANDLER.call_once(|| handler);
}
"""),
  ("""#[verus_verify]
#[derive(Debug)]
pub struct Task {
    /*
    #[expect""", """/* Unverified: `func`, `data`, `local_data`, `kstack`, `started`, `schedule_info`. */
struct_with_invariants! {
pub struct Task {
    ctx: SyncUnsafeCell<TaskContext>,
    /// If we have switched this task to a CPU.
    ///
    /// This is to enforce not context switching to an already running task.
    /// See [`processor::switch_to_task`] for more details.
    ///
    /// While it is false, it holds the task's context and stack.
    switched_to_cpu: AtomicBool<_, Option<Suspended>, _>,
}

#[verifier::type_invariant]
pub closed spec fn wf(self) -> bool {
    invariant on switched_to_cpu with (ctx) is (v: bool, g: Option<Suspended>) {
        match g {
            None => v,
            Some(s) => !v && s.ctx.id() == cell_id(&ctx) && s.wf(),
        }
    }
}
}

impl core::fmt::Debug for Task {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Task").finish_non_exhaustive()
    }
}

verus! {

impl Task {
    /// Identity of the task: that of its context.
    pub closed spec fn id(&self) -> Loc {
        cell_id(&self.ctx)
    }

    pub(super) fn ctx(&self) -> (r: &SyncUnsafeCell<TaskContext>)
        ensures
            cell_id(r) == self.id(),
    {
        &self.ctx
    }
}

/// The part of `TaskOptions::build` that makes the context. `end` is
/// `kstack.end_vaddr()`.
fn build_ctx(end: usize, Tracked(stack): Tracked<FreeStack>) -> (r: (Task, Tracked<Permit>))
    requires
        stack.end() == end && end % 16 == 0 && end >= 16,
    ensures
        r.1@.id() == r.0.id(),
{
    let mut ctx = TaskContext::new();
    ctx.set_instruction_pointer(switch_trusted::entry_ptr());
    ctx.set_stack_pointer(end - 16);
    let ghost v = ctx;
    let (ctx, Tracked(perm), permit) = switch_trusted::new_ctx_cell(ctx);
    let tracked frames = fresh_frames(stack, v);
    let tracked susp = Suspended { ctx: perm, frames, dead: None };
    (Task { switched_to_cpu: AtomicBool::new(Ghost(ctx), false, Tracked(Some(susp))), ctx }, permit)
}

} // verus!

/*
struct UnverifiedTaskFields {
    #[expect"""),
  ("    schedule_info: TaskScheduleInfo,\n    */\n}\n", "    schedule_info: TaskScheduleInfo,\n}\n*/\n"))
# `Task {}` was a placeholder for the commented line above it.
edit("ostd/src/sync/wait.rs", ("task: Arc::new(Task {  }),", "task: crate::task::current_cloned(),"))
edit("ostd/src/task/mod.rs", ("mod switch_trusted;\n", "mod switch_trusted;\npub(crate) use switch_trusted::current_cloned;\n"))
# Clients outside the module need these; the bodies already prove them.
edit("ostd/specs/task/cpu_core.rs",
  ("            res.0@ == self@,\n", "            res.0@ == self@,\n            res.0.current_task() == self.current_task(),\n"),
  ("            res@ == self@,\n            res.wf(),\n            res.locals() == locals,", "            res@ == self@,\n            res.current_task() == self.current_task(),\n            res.wf(),\n            res.locals() == locals,"))
edit("ostd/src/arch/x86/task/mod.rs", ("""        self.regs.rsp as usize
    }
}
""", """        self.regs.rsp as usize
    }

    /// `new()` is all zeros.
    pub(crate) proof fn lemma_new()
        ensures
            Self::new().stack_pointer_spec() == 0,
            Self::new().rip_spec() == 0,
            Self::new().saved_registers_spec() == [0u64, 0, 0, 0, 0, 0],
    {
    }
}
"""))

# ---- the scheduler ----
S = "ostd/src/task/scheduler/mod.rs"
for f in ("local_rq.rs", "fifo_rq.rs"):
    shutil.copyfile(here / f, v / "ostd/src/task/scheduler" / f)
t = (v / S).read_text()
i = t.index("/// Preempts the current task.\n")
(v / S).write_text(t[:i] + (here / "sched_fns.rs").read_text())
edit(S,
  ("pub mod info;\n", "mod fifo_rq;\npub mod info;\nmod local_rq;\n"),
  ("use spin::Once;\n", "use spin::Once;\nuse vstd::{prelude::*, resource::Loc};\n"),
  ("use super::Task;\n", "use self::local_rq::*;\nuse super::{Task, processor};\n"),
  ("use crate::{cpu::CpuId, prelude::*};", "use crate::{cpu::CpuId, prelude::*, specs::task::switch::*};"),
  ("/// A per-CPU, local runqueue.\n", "verus! {\n\n/// A per-CPU, local runqueue.\n"),
  ("""    /// Gets the current runnable task.
    fn current(&self) -> Option<&Arc<T>>;
""", """    /// What the implementation maintains.
    spec fn inv(&self) -> bool;

    /// The current runnable task.
    spec fn cur(&self) -> Option<Arc<T>>;

    /// There is a task to pick.
    spec fn can_pick(&self) -> bool;

    /// The tasks other than the current one that this runqueue has: those that were
    /// given to `enqueue`, and former current tasks that were not dequeued.
    spec fn queued(&self, t: Arc<T>) -> bool;

    /// Gets the current runnable task.
    fn current(&self) -> (r: Option<&Arc<T>>)
        requires
            self.inv(),
        ensures
            r is Some == self.cur() is Some,
            r matches Some(t) ==> *t == self.cur()->0,
    ;
"""),
  ("    fn update_current(&mut self, flags: UpdateFlags) -> bool;\n", """    fn update_current(&mut self, flags: UpdateFlags) -> (r: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).cur() == old(self).cur(),
            r ==> final(self).can_pick(),
            forall|t: Arc<T>| #[trigger] final(self).queued(t) ==> old(self).queued(t),
    ;
"""),
  ("""    fn pick_next(&mut self) -> &Arc<T> {
        self.try""", """    fn pick_next(&mut self) -> (r: &Arc<T>)
        requires
            old(self).inv(),
            old(self).can_pick(),
        ensures
            final(self).inv(),
            final(self).cur() == Some(*r),
            old(self).cur() matches Some(c) ==> !same_arc(c, *r),
            old(self).queued(*r),
            forall|t: Arc<T>| #[trigger] final(self).queued(t) ==> old(self).queued(t) || Some(t) == old(self).cur(),
    {
        self.try"""),
  ("    fn try_pick_next(&mut self) -> Option<&Arc<T>>;\n", """    ///
    /// The new "current" task is never the "old" one: `yield_now` would switch to the
    /// running task and spin forever.
    fn try_pick_next(&mut self) -> (r: Option<&Arc<T>>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).can_pick() ==> r is Some,
            r matches Some(t) ==> final(self).cur() == Some(*t),
            r matches Some(t) ==> (old(self).cur() matches Some(c) ==> !same_arc(c, *t)),
            r is None ==> final(self).cur() == old(self).cur(),
            r matches Some(t) ==> old(self).queued(*t),
            forall|t: Arc<T>| #[trigger] final(self).queued(t) ==> old(self).queued(t) || Some(t) == old(self).cur(),
    ;
"""),
  ("    fn dequeue_current(&mut self) -> Option<Arc<T>>;\n}\n", """    fn dequeue_current(&mut self) -> (r: Option<Arc<T>>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            r == old(self).cur(),
            final(self).cur() is None,
            old(self).can_pick() ==> final(self).can_pick(),
            forall|t: Arc<T>| #[trigger] final(self).queued(t) ==> old(self).queued(t),
    ;
}
"""),
  ("    /// Task exiting.\n    Exit,\n}\n", "    /// Task exiting.\n    Exit,\n}\n\n} // verus!\n"),
)
edit("ostd/src/task/preempt/mod.rs", ("// pub(super) mod cpu_local;", "pub(super) mod cpu_local;"))
