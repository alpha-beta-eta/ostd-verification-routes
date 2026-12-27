use vstd::prelude::*;
use std::sync::Arc;
verus! {
pub trait T { fn f(&self) -> (r: u8) ensures r < 10; } pub fn g(s: &Vec<Box<dyn T>>) -> (r: u8) requires s.len() > 0 ensures r < 10 { s[0].f() }
}
