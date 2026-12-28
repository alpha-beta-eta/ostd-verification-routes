prelude
import Expected
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2ReturnMem
import Anneal.MirSymExec.V2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

noncomputable abbrev P : Program := entryProgForBody Captured.program 0

theorem run (cm : CallerMemory) (h : validCallerMemory cm = true) :
    execProgV2 P 10 ⟨[], cm⟩ (fun o => ∃ m, o = .unwound m) := by
  unfold execProgV2
  rw [initStateV2_ok_of (body := Captured.body_0) rfl rfl h rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl]
  exact ⟨_, rfl⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro d body hF
    match d with
    | 0 =>
      cases hF
      refine ⟨rfl, rfl, fun q hV _ => ?_⟩
      let ⟨args, cm⟩ := q
      cases checkArgsMatchV2_nil_iff.mp hV.2.1
      exact (wellFormed_and_spec_of_execV2_base _ _ _ _ (run cm hV.1)).1.1
    | _ + 1 => cases hF
  · exact (wellFormed_and_spec_of_execV2_base _ _ _ _ (run ⟨[]⟩ rfl)).1

end Proof
