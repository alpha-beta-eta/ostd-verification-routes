use vstd::prelude::*;
use std::any::Any;
verus! {
pub fn g(s: &dyn Any) -> bool { s.is::<u8>() }
}
