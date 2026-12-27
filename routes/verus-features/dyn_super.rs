use vstd::prelude::*;
use std::sync::Arc;
verus! {
pub trait T { fn f(&self) -> (r: u8) ensures r < 10; } pub trait U: T { fn k(&self) -> (r: u8) ensures r < 5; } pub fn g(s: &dyn U) -> (r: u8) ensures r < 15 { s.f() + s.k() }
}
