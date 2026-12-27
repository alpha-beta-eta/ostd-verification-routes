-- External types (trusted model), filled in from TypesExternal_Template.lean.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false

/-- `core::iter::adapters::skip::Skip { iter: I, n: usize }`: same two fields. -/
@[rust_type "core::iter::adapters::skip::Skip"]
structure core.iter.adapters.skip.Skip (I : Type _) where
  iter : I
  n : Std.Usize
