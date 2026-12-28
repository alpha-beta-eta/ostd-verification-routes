prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- No argument is safe: `faults` shows that every call is undefined behavior. -/
def safe (_ : String) (_ : Query) : Prop := False

/-- Every call faults, whatever the address and whatever memory the caller owns. -/
noncomputable def faults (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body => ∀ q : Query, ValidEntryArgsV2 body q →
      ReachesResultV2 (entryProgForBody program 0) q (.fault .undefined)

noncomputable def specs : SpecsV2 := ⟨safe, faults⟩

end Spec
