import Lake
open Lake DSL
require aeneas from "../aeneas-lean"
package «rangelock» where
@[default_target] lean_lib «RangeLock» where
  globs := #[.submodules `RangeLock]
