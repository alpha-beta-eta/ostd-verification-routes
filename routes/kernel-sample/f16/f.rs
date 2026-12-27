// SPDX-License-Identifier: MPL-2.0
// n=16: add_erased, core/comps/device/src/common/registration.rs:150.
// `unreachable!` needs: after add_steps returned Ok, the state is still Adding although the lock was released.
// Reason: only the thread that moved Initialized -> Preparing may leave Preparing or Adding. The ghost token
// `turn` says so: it sits in the lock, except while a registration is running, when the registering thread has it.
// All code that writes the state (private `state()`, pub(super), used only in registration.rs) is checked:
// add_erased, remove, the end of add_steps, place (parent), teardown (parent), DeviceBase::new (internals.rs:107).
#![allow(dead_code, unused_variables, unused_imports)]
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::*;
use vstd::rwlock::*;

verus! {

pub enum Error { AlreadyAdded, NotAdded, HasChildren, ParentNotAdded, Other }
type Result<T> = std::result::Result<T, Error>;
#[verifier::external_body]
pub struct WeakDevice { x: u8 } // Weak<dyn AnyDevice>
type ChildDevices = Vec<WeakDevice>;

enum State {
    Initialized,
    Preparing,
    Adding(ChildDevices),
    Added(ChildDevices),
    Removed,
}

pub enum Tag { Initialized, Preparing, Adding, Added, Removed }
impl State {
    spec fn tag(self) -> Tag {
        match self {
            State::Initialized => Tag::Initialized,
            State::Preparing => Tag::Preparing,
            State::Adding(_) => Tag::Adding,
            State::Added(_) => Tag::Added,
            State::Removed => Tag::Removed,
        }
    }
}

type Auth = Tracked<GhostVarAuth<Tag>>;
type Turn = Tracked<Option<GhostVar<Tag>>>;
struct Cell { s: State, auth: Auth, turn: Turn }
struct StatePred { id: Loc }
impl RwLockPredicate<Cell> for StatePred {
    closed spec fn inv(self, c: Cell) -> bool {
        &&& c.auth@.id() == self.id && c.auth@@ == c.s.tag()
        &&& c.turn@ is Some ==> c.turn@->0.id() == self.id
        &&& !(c.s is Preparing || c.s is Adding) ==> c.turn@ is Some
    }
}

/// Device with its base; only the state matters.
struct Device { state: RwLock<Cell, StatePred> } // was Mutex<State>; only the write half is used

impl Device {
    spec fn id(self) -> Loc { self.state.pred().id }

    fn new() -> Self { // DeviceBase::new
        let tracked (auth, turn) = GhostVarAuth::new(Tag::Initialized);
        let ghost id = auth.id();
        Device { state: RwLock::new(Cell { s: State::Initialized, auth: Tracked(auth), turn: Tracked(Some(turn)) }, Ghost(StatePred { id })) }
    }
}

// ===== trusted environment =====
pub assume_specification<T: std::default::Default> [core::mem::take::<T>] (x: &mut T) -> (r: T)
    ensures r == *old(x);

/// Steps 1..5 of add_steps without its state accesses (attributes, links, devnode, uevent) and `place`'s tree edits.
/// registry::get() panics before the component init of aster_device.
#[verifier::external_body]
fn fallible_steps(this: &Device) -> Result<()> { unimplemented!() }
/// ops.on_added: arbitrary code that may use the public API on this device; it has no `turn`.
#[verifier::external_body]
fn on_added(this: &Device) { unimplemented!() }
/// The rest of teardown, no state access.
#[verifier::external_body]
fn teardown_tree(this: &Device) { unimplemented!() }
#[verifier::external_body]
fn downgrade(this: &Device) -> WeakDevice { unimplemented!() }
#[verifier::external_body]
fn retain_not(children: &mut ChildDevices, this: &Device) { unimplemented!() }

// ===== the function =====
fn add_erased(this: &Device, parent: Option<&Device>) -> Result<()> { // was Arc<dyn AnyDevice>; parent is base.parent()
    let tracked mut turn: GhostVar<Tag>;
    {
        let (mut state, h) = this.state.acquire_write(); // base.state().lock()
        if !matches!(state.s, State::Initialized) {
            h.release_write(state);
            return Err(Error::AlreadyAdded);
        }
        state.s = State::Preparing;
        proof {
            turn = state.turn.borrow_mut().tracked_take();
            state.auth.borrow_mut().update(&mut turn, Tag::Preparing);
        }
        h.release_write(state);
    }

    match add_steps(this, parent, Tracked(&mut turn)) {
        Ok(()) => {
            let (mut state, h) = this.state.acquire_write();
            proof { state.auth.borrow().agree(&turn); }
            // was `let State::Adding(children) = &mut *state else { unreachable!(..) }`
            let children = match &mut state.s {
                State::Adding(children) => core::mem::take(children),
                _ => { assert(false); vstd::pervasive::unreached() }
            };
            state.s = State::Added(children);
            proof {
                state.auth.borrow_mut().update(&mut turn, Tag::Added);
                *state.turn.borrow_mut() = Some(turn);
            }
            h.release_write(state);
            Ok(())
        }
        Err(e) => {
            {
                let (mut state, h) = this.state.acquire_write(); // *base.state().lock() = State::Removed
                state.s = State::Removed;
                proof {
                    state.auth.borrow_mut().update(&mut turn, Tag::Removed);
                    *state.turn.borrow_mut() = Some(turn);
                }
                h.release_write(state);
            }
            teardown(this, parent);
            Err(e)
        }
    }
}

// ===== the other accesses to a state =====
fn add_steps(this: &Device, parent: Option<&Device>, Tracked(turn): Tracked<&mut GhostVar<Tag>>) -> (r: Result<()>)
    requires old(turn).id() == this.id(),
    ensures final(turn).id() == this.id(), r is Ok ==> final(turn)@ == Tag::Adding,
{
    place(this, parent)?;
    fallible_steps(this)?;
    let (mut state, h) = this.state.acquire_write(); // *base.state().lock() = State::Adding(Vec::new())
    state.s = State::Adding(Vec::new());
    proof { state.auth.borrow_mut().update(turn, Tag::Adding); }
    h.release_write(state);
    on_added(this);
    Ok(())
}

fn place(dev: &Device, parent: Option<&Device>) -> Result<()> {
    if let Some(parent) = parent {
        let (mut state, h) = parent.state.acquire_write();
        let ok = match &mut state.s {
            State::Adding(children) => { children.push(downgrade(dev)); true } // was one or-pattern
            State::Added(children) => { children.push(downgrade(dev)); true }
            _ => false,
        };
        h.release_write(state);
        if !ok { return Err(Error::ParentNotAdded); }
    }
    Ok(())
}

fn teardown(this: &Device, parent: Option<&Device>) {
    teardown_tree(this);
    if let Some(parent) = parent {
        let (mut state, h) = parent.state.acquire_write();
        match &mut state.s {
            State::Adding(children) => retain_not(children, this), // was one or-pattern
            State::Added(children) => retain_not(children, this),
            _ => {}
        }
        h.release_write(state);
    }
}

fn remove(this: &Device, parent: Option<&Device>) -> Result<()> {
    {
        let (mut state, h) = this.state.acquire_write();
        let r = match &state.s {
            State::Added(children) => if children.len() != 0 { Err(Error::HasChildren) } else { Ok(()) },
            _ => Err(Error::NotAdded),
        };
        if let Err(e) = r {
            h.release_write(state);
            return Err(e);
        }
        state.s = State::Removed;
        proof {
            let tracked mut t = state.turn.borrow_mut().tracked_take();
            state.auth.borrow_mut().update(&mut t, Tag::Removed);
            *state.turn.borrow_mut() = Some(t);
        }
        h.release_write(state);
    }
    teardown(this, parent);
    Ok(())
}

} // verus!
