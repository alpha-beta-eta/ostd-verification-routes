use vstd::prelude::*;
use std::sync::Arc;
verus! {
pub fn g(f: &mut dyn FnMut(u8)) { f(1) }
}
