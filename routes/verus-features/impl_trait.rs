use vstd::prelude::*;
use std::sync::Arc;
verus! {
pub trait T { fn f(&self) -> (r: u8) ensures r < 10; } pub struct A; impl T for A { fn f(&self) -> (r: u8) { 3 } } pub fn g() -> (r: impl T) { A }
}
