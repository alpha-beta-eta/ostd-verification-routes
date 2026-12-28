// SPDX-License-Identifier: MPL-2.0
//! Who owns what across a task switch.
//!
//! - A CPU owns its hardware state and its CPU-local cells: they are the locals of
//!   its [`CpuCoreOwner`]. The running task has them on loan ([`ThisCpu`]) and,
//!   when it is switched back in, gets those of the CPU it wakes up on.
//! - A task owns its `TaskContext`: in [`Running`] while it runs, in [`Suspended`],
//!   parked in `Task::switched_to_cpu`, while it waits.
//!
//! Everything trusted is marked `external_body` or `axiom` here and in
//! `crate::task::switch_trusted`.
use alloc::sync::Arc;
use core::cell::SyncUnsafeCell;

use vstd::{prelude::*, resource::Loc};

use crate::{
    arch::task::TaskContext,
    cpu::CpuId,
    specs::{
        arch::asm::{irq::irq_on, token::*},
        task::{
            cpu_core::{CpuCoreLocalState, CpuCoreOwner, CpuCoreOwnerHandle},
            cpu_local::CpuLocalPointsTo,
        },
    },
    task::Task,
};

verus! {

// ---- the memory of a `SyncUnsafeCell` ----

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ExSyncUnsafeCell<T: ?Sized>(SyncUnsafeCell<T>);

/// Identity of a cell. It is not the address: moving the cell keeps it.
pub uninterp spec fn cell_id<T: ?Sized>(c: &SyncUnsafeCell<T>) -> Loc;

/// `p` is the address of the cell `id`. Only meaningful until the cell moves; a
/// `Task` does not move once it is in an `Arc`.
pub uninterp spec fn aims<T: ?Sized>(p: *mut T, id: Loc) -> bool;

/// The right to read and write the cell `id()`, which contains `value()`.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub tracked struct CellPerm<T> {
    _p: core::marker::PhantomData<T>,
}

impl<T> CellPerm<T> {
    pub uninterp spec fn id(self) -> Loc;

    pub uninterp spec fn value(self) -> T;
}

pub assume_specification<T: ?Sized>[ SyncUnsafeCell::<T>::get ](c: &SyncUnsafeCell<T>) -> (p: *mut T)
    ensures
        aims(p, cell_id(c)),
;

// ---- tasks ----

/// The right to run the task `id()`. It is made with the task, and there is only
/// one. The scheduler holds it while the task waits, whoever runs the task holds
/// it meanwhile, and a task that exits leaves it in its [`Suspended`] for good.
#[verifier::external_body]
pub tracked struct Permit {
    _p: (),
}

impl Permit {
    pub uninterp spec fn id(self) -> Loc;

    /// Two permits are for different tasks.
    pub axiom fn differ(tracked &mut self, tracked other: &Permit)
        ensures
            *final(self) == *old(self),
            old(self).id() != other.id(),
    ;
}

pub open spec fn permit_id(p: Option<Permit>) -> Option<Loc> {
    match p {
        None => None,
        Some(p) => Some(p.id()),
    }
}

/// The stack of a suspended task, fit to continue from `regs()`, unless the task
/// has exited. Trusted.
#[verifier::external_body]
pub tracked struct Frames {
    _p: (),
}

impl Frames {
    pub(crate) uninterp spec fn regs(self) -> TaskContext;
}

pub(crate) tracked struct Suspended {
    pub tracked ctx: CellPerm<TaskContext>,
    pub tracked frames: Frames,
    /// The task's own permit, if it has exited.
    pub tracked dead: Option<Permit>,
}

impl Suspended {
    /// The context still holds what the stack needs.
    pub(crate) open spec fn wf(self) -> bool {
        &&& self.ctx.value() == self.frames.regs()
        &&& self.dead matches Some(d) ==> d.id() == self.ctx.id()
    }
}

/// The stack we run on belongs to `task()`.
#[verifier::external_body]
pub tracked struct Here {
    _p: (),
}

impl Here {
    pub uninterp spec fn task(self) -> Loc;
}

pub(crate) tracked struct Running {
    pub tracked ctx: CellPerm<TaskContext>,
    pub tracked here: Here,
}

impl Running {
    pub(crate) open spec fn is(self, t: Loc) -> bool {
        self.ctx.id() == t && self.here.task() == t
    }
}

/// The reference count held by a pointer from `Arc::into_raw`.
#[verifier::external_body]
pub tracked struct RawArc {
    _p: (),
}

impl RawArc {
    pub uninterp spec fn ptr(self) -> *const Task;

    pub uninterp spec fn task(self) -> Arc<Task>;
}

// ---- CPUs ----

/// Identities of the cells `CURRENT_TASK_PTR` and `PREVIOUS_TASK_PTR`.
pub uninterp spec fn current_cell() -> Loc;

pub uninterp spec fn previous_cell() -> Loc;

/// Identity of the hardware state of a CPU. There is one per CPU.
pub uninterp spec fn hart_loc(cpu: CpuId) -> Loc;

pub tracked struct SwitchLocals {
    pub tracked hart: CpuTok,
    pub tracked current: CpuLocalPointsTo<*const Task>,
    pub tracked previous: CpuLocalPointsTo<*const Task>,
}

impl CpuCoreLocalState for SwitchLocals {
    open spec fn belongs_to_cpu(self, cpu: CpuId) -> bool {
        &&& self.hart@.cpu == cpu
        &&& self.current.cpu() == cpu && self.current.id() == current_cell()
        &&& self.previous.cpu() == cpu && self.previous.id() == previous_cell()
    }

    open spec fn local_key(self) -> Seq<Loc> {
        seq![hart_loc(self.hart@.cpu), self.current.id(), self.previous.id()]
    }
}

/// The cell contains null, or a pointer that owns a reference to a task.
pub open spec fn holds(v: *const Task, r: Option<RawArc>) -> bool {
    match r {
        None => v@.addr == 0,
        Some(a) => v == a.ptr() && v@.addr != 0,
    }
}

pub open spec fn id_of(r: Option<RawArc>) -> Option<Loc> {
    match r {
        None => None,
        Some(a) => Some(a.task().id()),
    }
}

/// The CPU we run on.
pub tracked struct ThisCpu {
    pub tracked core: CpuCoreOwner<SwitchLocals>,
    pub tracked current: Option<RawArc>,
    pub tracked previous: Option<RawArc>,
}

impl ThisCpu {
    pub open spec fn hart(self) -> KCpu {
        self.core.locals().hart@
    }

    pub open spec fn wf(self) -> bool {
        &&& self.core.wf()
        &&& kernel_ok(self.hart())
        &&& holds(self.core.locals().current.value(), self.current)
        &&& holds(self.core.locals().previous.value(), self.previous)
        &&& self.core.current_task() == id_of(self.current)
    }

    /// The ordinary state of a CPU that runs `t`, or boots if None.
    pub open spec fn runs(self, t: Option<Loc>) -> bool {
        self.wf() && id_of(self.current) == t && self.previous is None
    }

    /// Between `context_switch` and `after_switching_to`.
    pub open spec fn switching(self, from: Option<Loc>, to: Loc) -> bool {
        &&& self.wf()
        &&& !irq_on(self.hart())
        &&& id_of(self.previous) == from
        &&& id_of(self.current) == Some(to)
    }

    /// After a moment with interrupts on, `locals.hart` may describe another CPU
    /// than the rest. Trusted: whoever switched us out and in again swapped
    /// everything at once, and our own pointer is in the new CPU's cell.
    pub axiom fn regroup(
        tracked handle: CpuCoreOwnerHandle<SwitchLocals>,
        tracked locals: SwitchLocals,
        tracked current: Option<RawArc>,
    ) -> (tracked r: ThisCpu)
        requires
            handle.wf(),
            kernel_ok(locals.hart@),
            holds(locals.current.value(), current),
            holds(locals.previous.value(), None),
            handle.current_task() == id_of(current),
        ensures
            r.runs(id_of(current)),
            r.hart() == locals.hart@,
            r.current == current,
    ;
}

/// What a task finds when it starts or continues on a CPU.
pub(crate) tracked struct Arrived {
    pub tracked cpu: ThisCpu,
    pub tracked me: Running,
    pub tracked previous: Option<Suspended>,
    /// Our permit, from whoever chose us.
    pub tracked permit: Permit,
}

impl Arrived {
    /// Without a previous task this was the first switch on that CPU.
    pub(crate) open spec fn ok(self, t: Loc) -> bool {
        &&& self.me.is(t) && self.permit.id() == t
        &&& self.cpu.switching(
            match self.previous {
                None => None,
                Some(s) => Some(s.ctx.id()),
            },
            t,
        )
        &&& self.previous matches Some(s) ==> s.wf()
    }
}

/// Everything the code running on a CPU has: a task, or None while booting.
pub(crate) tracked struct OnCpu {
    pub tracked cpu: ThisCpu,
    pub tracked me: Option<Running>,
    pub tracked permit: Option<Permit>,
}

impl OnCpu {
    pub(crate) open spec fn id(self) -> Option<Loc> {
        match self.me {
            None => None,
            Some(m) => Some(m.ctx.id()),
        }
    }

    pub(crate) open spec fn wf(self) -> bool {
        &&& self.cpu.runs(self.id())
        &&& self.me matches Some(m) ==> m.is(m.ctx.id())
        &&& permit_id(self.permit) == self.id()
    }
}

// ---- new tasks ----

pub uninterp spec fn entry_addr() -> usize;

/// A mapped kernel stack that nobody runs on and that ends at `end()`.
#[verifier::external_body]
pub tracked struct FreeStack {
    _p: (),
}

impl FreeStack {
    pub uninterp spec fn end(self) -> int;
}

/// Entering `kernel_task_entry_wrapper` on an empty stack is safe. The register
/// part is `task_entry_ok`.
pub(crate) axiom fn fresh_frames(tracked st: FreeStack, v: TaskContext) -> (tracked f: Frames)
    requires
        v.rip_spec() == entry_addr(),
        v.stack_pointer_spec() == st.end() - 16,
        st.end() % 16 == 0,
    ensures
        f.regs() == v,
;

} // verus!
