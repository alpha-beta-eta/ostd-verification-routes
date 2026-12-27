use vstd::prelude::*;
verus! {
pub fn g(s: &dyn Fn(u8) -> u8) -> (r: u8) requires s.requires((1u8,)) { s(1) }
}
