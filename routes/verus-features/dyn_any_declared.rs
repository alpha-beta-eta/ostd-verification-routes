use vstd::prelude::*;
use std::any::Any;
verus! {
#[verifier::external_trait_specification]
pub trait ExAny: 'static { type ExternalTraitSpecificationFor: Any; }
pub fn g(s: &dyn Any) { }
}
