use vstd::prelude::*;
use std::sync::Arc;
verus! {
pub trait G { fn f(&self) -> u8; fn h<X>(&self, x: X) where Self: Sized; } pub fn g(s: &dyn G) -> u8 { s.f() }
}
