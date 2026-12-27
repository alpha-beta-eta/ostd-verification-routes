use vstd::prelude::*;
use std::sync::Arc;
verus! {
pub trait L { fn n(&mut self) -> bool; } pub trait S { fn with(&self, f: &mut dyn FnMut(&mut dyn L)); }
}
