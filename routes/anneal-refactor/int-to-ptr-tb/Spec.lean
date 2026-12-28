prelude
import Trusted.MirSemantics
import Trusted.Framework.Bridge

namespace Spec

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

/-- Every call of the first body faults, whatever the address and whatever
memory the caller owns. -/
noncomputable def faults (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body => ∀ q : Query, ValidEntryArgsTb body q →
      ReachesResultTbWith (entryProgForBody program 0) { bodyMeta := [] } q (.fault .undefined)

/-- No argument is safe: `faults` shows that every call is undefined behavior. -/
def peek : MirVerifiedEntry where
  identity := "rust-path-v1::peek"
  sig := { isUnsafe := true, abi := .rust, params := [.int .isize false], ret := .int .i64 false }
  contract := { safetyPre := fun _ => False
                effects := { terminates := false, noUnwind := false, noAbort := false } }
  requireInhabited := false

noncomputable def specs : MirEnvelopeSpec where
  entries := [peek]
  claimShapes := [.forallSafety]
  gaps := [.selectedUnitScope, .unbridgedSemantics "mir_profile_v3_tb",
    .waivedInhabitation "rust-path-v1::peek",
    .callerMemoryThreadIsolation "mir_profile_v3_tb", .callerRawPtrAliasing "mir_profile_v3_tb",
    .panicRuntimeAbstraction "mir_profile_v3_tb", .unverifiedDownstream "rustc_mir_opt",
    .unverifiedDownstream "llvm_codegen", .unverifiedDownstream "linker",
    .unverifiedDownstream "microarch_timing"]
  laws := []
  stepBounds := fun program => [faults program]

end Spec
