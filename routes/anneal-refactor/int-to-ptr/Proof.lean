prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Expected
import Anneal.InitLemmas
import Anneal.LoopInvV2
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirSymExec.V2 Anneal.LoopInvV2

noncomputable abbrev P : Program := entryProgForBody Captured.program 0

theorem step_of {p : Program} {s : State} {r : StepResult State TerminalOut}
    (h : evalStepV2 p s = r) (hr : r ≠ .fault .unsupported) : StepV2 p s r :=
  h ▸ stepV2_of_evalStepV2_ne_unsupported (h ▸ hr)

/-- An access of nonzero size through a pointer without provenance is undefined. -/
theorem no_provenance {α : Type} {x : Except FaultKind α} (a z : Bool) :
    (if (a || true || z) = true then Except.error FaultKind.undefined else x) =
      Except.error FaultKind.undefined := by
  cases a <;> rfl

theorem peek_faults {q : Query} (hV : ValidEntryArgsV2 Captured.body_0 q) :
    ReachesResultV2 P q (.fault .undefined) := by
  let ⟨args, cm⟩ := q
  let ⟨v, r, e, c, h1⟩ := checkArgsMatchV2_cons_iff.mp hV.2.1
  cases checkArgsMatchV2_nil_iff.mp h1
  cases e
  let ⟨b, eb, hT⟩ := checkValV2_int_iff.mp c
  cases eb
  let U : LocalSlot := .immediate none
  let X : LocalSlot := .immediate (some (.scalar ⟨.isize, false, b⟩))
  let Q : LocalSlot := .immediate (some (.ptr ⟨none, UInt64.ofNat b.toNat, .isize⟩))
  let s (i : Nat) (l : List LocalSlot) : State :=
    stateV2 (frameV2 0 0 i l) cm (entryMemoryWithCaller cm)
  have hI := initStateV2_ok_of (p := P) (body := Captured.body_0) rfl rfl hV.1
    rfl rfl rfl rfl rfl rfl rfl rfl hV.2.1 rfl rfl
  have s2 : evalStepV2 P (s 2 [U, X, U, U]) = .step (s 3 [U, X, U, X]) :=
    evalStepV2_assign_local (body := Captured.body_0) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok c rfl rfl)
  have s3 : evalStepV2 P (s 3 [U, X, U, X]) = .step (s 4 [U, X, Q, U]) :=
    evalStepV2_assign_local (body := Captured.body_0) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl)
  have r5 : readPlaceV2 Captured.body_0.locals [U, X, Q, .dead] (entryMemoryWithCaller cm)
      false ⟨2, [.deref]⟩ = .error .undefined :=
    no_provenance (Nat.beq (UInt64.ofNat b.toNat).toNat 0) _
  have e5 : evalRvalueV2 Captured.body_0.locals [U, X, Q, .dead] (entryMemoryWithCaller cm)
      (.int .i64 false) (.use (.copy ⟨2, [.deref]⟩)) Captured.body_0.vtables = .error .undefined := by
    unfold evalRvalueV2 evalOperandToSlotV2
    dsimp only
    rw [r5]
  have s5 : evalStepV2 P (s 5 [U, X, Q, .dead]) = .fault .undefined := by
    change attachCallers [] (evalStatementV2 Captured.body_0
      (frameV2 0 0 5 [U, X, Q, .dead]) (entryMemoryWithCaller cm) cm
      (.assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref]⟩)))) = _
    unfold evalStatementV2
    dsimp only
    rw [show placeStaticTyV2 Captured.body_0.locals ⟨0, []⟩ = some (.int .i64 false) from rfl]
    dsimp only
    rw [show resolvePlaceDestV2 Captured.body_0.locals [U, X, Q, .dead]
      (entryMemoryWithCaller cm) ⟨0, []⟩ (.int .i64 false) = .ok _ from rfl]
    dsimp only
    rw [e5]
    rfl
  have one {a a' : State} (h : evalStepV2 P a = .step a') :
      StepV2 P a (.step a') := step_of h (fun h => by cases h)
  unfold ReachesResultV2
  rw [hI]
  exact ⟨_, .tail (.tail (.tail (.tail (.tail (.refl _) (one rfl)) (one rfl))
    (one s2)) (one s3)) (one rfl), step_of s5 (fun h => by cases h)⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun _ hV => peek_faults hV⟩
  intro d body hF
  match d with
  | 0 => cases hF; exact ⟨rfl, rfl, fun q _ h => (h rfl).elim⟩
  | _ + 1 => cases hF

end Proof
