// SPDX-License-Identifier: MPL-2.0
// n=13: TraceeStatus::get_regset, core/src/process/posix_thread/ptrace/mod.rs:662.
// The unwrap needs "stopped ==> arch_state is Some" while the lock is held. That is proved here as an invariant tying
// the lock to the atomic, by checking every critical section that writes is_stopped or arch_state:
// new, detach_tracer_with, do_ptrace_stop (three sections) and resume. Both fields are private to the ptrace module.
// Ghost `armed`: only the tracee thread sets is_stopped, so once it has seen false, it stays false.
#![allow(dead_code, unused_variables, unused_imports)]
use vstd::atomic_ghost::*;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::*;
use vstd::rwlock::*;

macro_rules! errno { ($e:ident, $m:expr) => { Error::$e } }

verus! {

pub enum Error { ESRCH, Other }
type Result<T> = std::result::Result<T, Error>;

// ===== trusted environment (arch/x86/ptrace.rs) =====
#[verifier::external_body]
pub struct PtraceState { x: u8 }
#[verifier::external_body]
pub struct VmWriter { x: u8 }
#[derive(Clone, Copy)]
pub enum Regset { General, Fp }
impl PtraceState {
    #[verifier::external_body]
    fn new() -> Self { unimplemented!() } // arguments (user context) dropped
    /// Copies registers with write_fallible and `?`; no panic.
    #[verifier::external_body]
    fn get_regset(&self, regset: Regset, writer: &mut VmWriter) -> Result<()> { unimplemented!() }
    #[verifier::external_body]
    fn set_single_step(&mut self, on: bool) { unimplemented!() } // enable_/disable_single_step
    #[verifier::external_body]
    fn restore(self) { unimplemented!() }
}
/// Whether the wait in do_ptrace_stop was interrupted by a signal.
#[verifier::external_body]
fn interrupted() -> bool { unimplemented!() }

// ===== state, lock and atomic =====
/// Only the fields that matter; tracer, signal, event, options, is_tracing_syscall are left out.
pub struct TraceeState { arch_state: Option<PtraceState> }

/// What the lock protects: the state, and a ghost copy of is_stopped.
pub struct Cell { s: TraceeState, stopped: Tracked<GhostVar<bool>> }
pub struct StatePred { id: Loc }
impl RwLockPredicate<Cell> for StatePred {
    closed spec fn inv(self, c: Cell) -> bool {
        c.stopped@.id() == self.id && (c.stopped@@ ==> c.s.arch_state is Some)
    }
}

pub tracked struct Flag { stopped: GhostVarAuth<bool>, armed: GhostVarAuth<bool> }

struct_with_invariants! {
pub struct TraceeStatus {
    is_stopped: AtomicBool<_, Flag, _>, // was core AtomicBool with Relaxed; every write is under the lock
    state: RwLock<Cell, StatePred>, // was Mutex; only the write half is used
    armed_id: Ghost<Loc>,
}
#[verifier::type_invariant]
closed spec fn wf(&self) -> bool {
    invariant on is_stopped with (state, armed_id) is (v: bool, g: Flag) {
        g.stopped.id() == state.pred().id && g.stopped@ == v
            && g.armed.id() == armed_id@ && (v ==> g.armed@)
    }
}
}

impl TraceeStatus {
    /// The second result goes to the tracee thread.
    fn new() -> (r: (Self, Tracked<GhostVar<bool>>))
        ensures r.1@.id() == r.0.armed_id@,
    {
        let tracked (sa, sv) = GhostVarAuth::new(false);
        let tracked (aa, av) = GhostVarAuth::new(false);
        let ghost id = sa.id();
        let ghost aid = aa.id();
        let state = RwLock::new(Cell { s: TraceeState { arch_state: None }, stopped: Tracked(sv) }, Ghost(StatePred { id }));
        let is_stopped = AtomicBool::new(Ghost((state, Ghost(aid))), false, Tracked(Flag { stopped: sa, armed: aa }));
        (Self { is_stopped, state, armed_id: Ghost(aid) }, Tracked(av))
    }

    // was: is_ptrace_stopped() under the lock, with an unused `_state_guard`
    fn check_ptrace_stopped(&self, guard: &Cell) -> (r: Result<()>)
        requires guard.stopped@.id() == self.state.pred().id,
        ensures r is Ok ==> guard.stopped@@,
    {
        proof { use_type_invariant(self); }
        let v = atomic_with_ghost!(self.is_stopped => load(); ghost g => { g.stopped.agree(guard.stopped.borrow()); });
        if v {
            Ok(())
        } else {
            Err(errno!(ESRCH, "the thread is not ptrace-stopped"))
        }
    }

    fn store_false(&self, c: &mut Cell)
        requires old(c).stopped@.id() == self.state.pred().id,
        ensures final(c).s == old(c).s, final(c).stopped@.id() == old(c).stopped@.id(), !final(c).stopped@@,
    {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(self.is_stopped => store(false); ghost g => { g.stopped.update(c.stopped.borrow_mut(), false); });
    }

    // ===== the function =====
    fn get_regset(&self, regset: Regset, writer: &mut VmWriter) -> Result<()> {
        // lock()/drop of the guard made explicit; `?` replaced by a match so that the lock is released
        let (state, h) = self.state.acquire_write();
        let r = match self.check_ptrace_stopped(&state) {
            Ok(()) => state.s
                .arch_state
                .as_ref()
                .unwrap()
                .get_regset(regset, writer),
            Err(e) => Err(e),
        };
        h.release_write(state);
        r
    }

    // ===== the other critical sections, reduced to is_stopped and arch_state =====
    fn detach_tracer_with(&self) {
        let (mut state, h) = self.state.acquire_write();
        if let Some(mut a) = state.s.arch_state.take() { // was as_mut()
            a.set_single_step(false);
            state.s.arch_state = Some(a);
        }
        self.store_false(&mut state);
        h.release_write(state);
    }

    fn resume(&self, single_step: bool) -> Result<()> {
        let (mut state, h) = self.state.acquire_write();
        if let Err(e) = self.check_ptrace_stopped(&state) {
            h.release_write(state);
            return Err(e);
        }
        let mut a = state.s.arch_state.take().unwrap(); // was as_mut().unwrap()
        a.set_single_step(single_step);
        state.s.arch_state = Some(a);
        self.store_false(&mut state);
        h.release_write(state);
        Ok(())
    }

    /// Runs on the tracee thread, which owns `armed`.
    fn do_ptrace_stop(&self, Tracked(armed): Tracked<&mut GhostVar<bool>>)
        requires old(armed).id() == self.armed_id@,
        ensures final(armed).id() == old(armed).id(),
    {
        proof { use_type_invariant(self); }
        let (mut state, h) = self.state.acquire_write(); // taken by the three callers
        state.s.arch_state = Some(PtraceState::new());
        atomic_with_ghost!(self.is_stopped => store(true); ghost g => {
            g.stopped.update(state.stopped.borrow_mut(), true);
            g.armed.update(armed, true);
        });
        h.release_write(state);

        // pause_until_by: Ok only if the condition was seen true, Err when interrupted
        let still = atomic_with_ghost!(self.is_stopped => load(); returning v; ghost g => {
            if !v { g.armed.update(armed, false); }
        });
        if still || interrupted() {
            let (mut state, h) = self.state.acquire_write();
            state.s.arch_state = None;
            self.store_false(&mut state);
            h.release_write(state);
            return;
        }

        let (mut state, h) = self.state.acquire_write();
        proof {
            // no other thread can have set the flag again
        }
        let v = atomic_with_ghost!(self.is_stopped => load(); ghost g => { // ghost step only; no such load in the original
            g.stopped.agree(state.stopped.borrow());
            g.armed.agree(armed);
        });
        let taken = state.s.arch_state.take();
        h.release_write(state);
        // The original unwraps here; that unwrap is not part of this proof.
        if let Some(a) = taken { a.restore(); }
    }
}

} // verus!
