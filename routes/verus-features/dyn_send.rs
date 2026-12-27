use vstd::prelude::*;
use std::sync::Arc;
verus! {
pub trait T { fn f(&self) -> (r: u8) ensures r < 10; } pub fn g(s: &(dyn T + Send + Sync)) -> (r: u8) ensures r < 10 { s.f() }
}
