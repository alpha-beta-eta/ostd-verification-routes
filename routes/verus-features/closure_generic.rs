use vstd::prelude::*;
verus! {
pub trait L { fn n(&mut self) -> bool; }
pub trait S { fn with<F: FnMut(&mut dyn L)>(&self, f: F); }
pub fn g<F: Fn(u8) -> u8>(f: F) -> (r: u8) requires f.requires((1u8,)) ensures f.ensures((1u8,), r) { f(1) }
}
