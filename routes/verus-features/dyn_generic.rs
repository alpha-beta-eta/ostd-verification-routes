use vstd::prelude::*;
use std::sync::Arc;
verus! {
pub trait Q<A> { fn len(&self) -> (r: usize); fn put(&mut self, a: A); } pub fn g(s: &mut dyn Q<u8>) { s.put(1) }
}
