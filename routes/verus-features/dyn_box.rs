use vstd::prelude::*;
verus! {
pub trait T { fn f(&self) -> (r: u8) ensures r < 10; }
pub struct A; impl T for A { fn f(&self) -> (r: u8) { 3 } }
pub fn g(s: Box<dyn T>) -> (r: u8) ensures r < 10 { s.f() }
pub fn h() { let b: Box<dyn T> = Box::new(A); let r = g(b); assert(r < 10); }
}
