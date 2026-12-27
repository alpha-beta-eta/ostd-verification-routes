use vstd::prelude::*;
verus! {
pub trait T { fn f(&mut self) -> (r: u8) ensures r < 10; }
pub fn g(s: &mut dyn T) -> (r: u8) ensures r < 10 { s.f() }
}
