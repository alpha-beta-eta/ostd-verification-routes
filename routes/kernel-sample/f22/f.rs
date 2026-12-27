// SPDX-License-Identifier: MPL-2.0
// <ClassHandle as SubsystemOps>::on_added, core/comps/device/src/class/mod.rs:194
#![allow(unused_imports, dead_code, unused_variables)]
use std::sync::Arc;
use vstd::prelude::*;
verus! {
pub trait Class: Sized { }

// ===== trusted environment =====
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Mutex<T> { x: T }
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct MutexGuard<'a, T> { x: &'a T }
impl<T> Mutex<T> { #[verifier::external_body] pub fn lock(&self) -> MutexGuard<'_, T> { unimplemented!() } }
impl<'a, T> MutexGuard<'a, Vec<T>> { #[verifier::external_body] pub fn push(&mut self, v: T) { unimplemented!() } }

/// dyn AnyDevice.
#[verifier::external_body] pub struct DynAnyDevice { x: u8 }
/// The concrete type behind the trait object is ClassDevice<C>.
pub uninterp spec fn is_class_device<C: Class>(d: DynAnyDevice) -> bool;
impl DynAnyDevice {
    /// CHANGED: `as_any().downcast_ref::<ClassDevice<C>>()`, as one call. `as_any` returns self (common/mod.rs:245).
    #[verifier::external_body]
    pub fn downcast_class<C: Class>(&self) -> (r: Option<&ClassDevice<C>>)
        ensures r is Some <==> is_class_device::<C>(*self),
    { unimplemented!() }
}

#[verifier::external_body]
#[verifier::reject_recursive_types(C)]
pub struct ClassDevice<C: Class> { x: Option<C> }
impl<C: Class> ClassDevice<C> {
    /// Upgrades the self reference. Its `expect` cannot fail: a ClassDevice is only built by
    /// Arc::new_cyclic (class/device.rs:78) and the caller holds an Arc to it.
    #[verifier::external_body] pub fn this(&self) -> Arc<ClassDevice<C>> { unimplemented!() }
}

/// dyn ClassObserver<C>. The kernel has no implementation outside the tests; that a callback returns
/// without a panic is ASSUMED.
#[verifier::external_body]
#[verifier::reject_recursive_types(C)]
pub struct DynClassObserver<C: Class> { x: Option<C> }
impl<C: Class> DynClassObserver<C> { #[verifier::external_body] pub fn on_device_added(&self, d: &Arc<ClassDevice<C>>) { } }

// ===== code =====
#[verifier::reject_recursive_types(C)]
pub struct ClassHandle<C: Class> {
    class: C,
    devices: Mutex<Vec<Arc<ClassDevice<C>>>>,
    observers: Mutex<Vec<Arc<DynClassObserver<C>>>>,
    membership: Mutex<()>,
}
impl<C: Class> ClassHandle<C> {
    /// `self.observers.lock().clone()`: a finite snapshot.
    #[verifier::external_body] fn observers(&self) -> Vec<Arc<DynClassObserver<C>>> { unimplemented!() }

    // Only caller: add_steps (common/registration.rs:232), as `this.subsystem().ops().on_added(this)`.
    // AnyDevice is sealed with three implementations. ClassDevice<C>::subsystem (class/device.rs:89) returns
    // its own Arc<ClassHandle<C>>; BusDevice returns a BusHandle (bus/device.rs:128); BareDevice has no ops
    // (common/bare_device.rs:50). So this function only ever receives a ClassDevice<C>.
    pub fn on_added(&self, dev: &Arc<DynAnyDevice>)
        requires is_class_device::<C>(**dev),
    {
        let dev = dev
            .downcast_class::<C>()
            .expect("a class device reports its own class as its subsystem");
        let dev = dev.this();

        let _guard = self.membership.lock();
        self.devices.lock().push(dev.clone());
        let observers = self.observers();
        // CHANGED: `for observer in self.observers()` as an index loop
        let mut i: usize = 0;
        while i < observers.len()
            invariant i <= observers.len(),
            decreases observers.len() - i,
        {
            observers[i].on_device_added(&dev);
            i += 1;
        }
    }
}
}
