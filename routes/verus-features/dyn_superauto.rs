use vstd::prelude::*;
use std::sync::Arc;
verus! {
pub trait U: Send + Sync { fn f(&self) -> (r: u8) ensures r < 10; } pub fn g(s: Arc<dyn U>) -> (r: u8) ensures r < 10 { s.f() }
}
