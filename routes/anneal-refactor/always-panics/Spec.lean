prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- The only behaviour of the function is to unwind. -/
def specs : SpecsV2 := ⟨fun _ _ => True, fun p =>
  SatisfiesPostV2 (entryProgForBody p 0) ⟨[], ⟨[]⟩⟩ (fun o => ∃ m, o = .unwound m)⟩

end Spec
