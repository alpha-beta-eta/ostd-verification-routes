use vstd::prelude::*;
use std::sync::Arc;
verus! {
pub trait T { fn f(&self) -> (r: u8) ensures r < 10; } pub trait U: T { } pub fn g(s: &dyn U) -> (r: u8) ensures r < 10 { let t: &dyn T = s; t.f() }
}
