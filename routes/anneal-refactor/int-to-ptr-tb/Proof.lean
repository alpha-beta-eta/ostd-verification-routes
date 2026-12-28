prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Expected
import Anneal.InitLemmas
import Anneal.LoopInvV2
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2

noncomputable abbrev P : Program := entryProgForBody Captured.program 0
def M : TbProgramMeta := { bodyMeta := [] }

/-- Giving every caller allocation a borrow tree changes neither the memory nor the frames. -/
theorem register_keeps (l : List Allocation) : ∀ st : StateTb,
    (tbRegisterMissingAllocs st l).mem = st.mem ∧
      (tbRegisterMissingAllocs st l).tbState.frames = st.tbState.frames ∧
      (tbRegisterMissingAllocs st l).exposedTags = st.exposedTags := by
  induction l with
  | nil => intro st; exact ⟨rfl, rfl, rfl⟩
  | cons a l ih =>
    intro st
    unfold tbRegisterMissingAllocs
    dsimp only
    cases miriFindAllocTree? a.allocId st.tbState.allocTrees with
    | some t => exact ih st
    | none => exact ih _

theorem step_of {p : Program} {s : StateTb} {r : StepResult StateTb TerminalOut}
    (h : evalStepTbDet p M s = r) (hr : r ≠ .fault .unsupported) : StepTbWith p M s r := by
  refine ⟨0, ?_, ?_⟩
  · unfold ValidChoiceTb
    cases isFnPtrChoiceStepTb p s with
    | true => exact .inl rfl
    | false => rfl
  · unfold evalStepTbWith
    rw [h]
    cases r with
    | step _ => rfl
    | done _ => rfl
    | fault k =>
      cases k with
      | undefined => rfl
      | unsupported => exact (hr rfl).elim

/-- An access of nonzero size through a pointer without provenance is undefined. -/
theorem no_provenance {α : Type} {x : Except FaultKind α} (a z : Bool) :
    (if (a || true || z) = true then Except.error FaultKind.undefined else x) =
      Except.error FaultKind.undefined := by
  cases a <;> rfl

/-- The state of `peek` before statement `i`. -/
def at_ (st : StateTb) (tg : List TbTagVal) (i : Nat) (l : List LocalSlot) : StateTb :=
  StateTb.mk [FrameTb.mk 1 { defId := 0, blockIdx := 0, stmtIdx := i, locals := l } tg] st.nextFrameId st.nextTag st.tbState st.memTags
    st.allocRootTags st.callerMem st.mem st.exposedTags

abbrev X (b : BitVec 128) : LocalSlot := .immediate (some (.scalar ⟨.isize, false, b⟩))
abbrev U : LocalSlot := .immediate none

theorem init_peek {q : Query} (hV : ValidEntryArgsTb Captured.body_0 q) :
    ∃ (b : BitVec 128) (st : StateTb), checkValV2 (.scalar ⟨.isize, false, b⟩) (.int .isize false) = true ∧
      st.mem.exposedAllocs = [] ∧
      initStateTbWith P M q = .ok (at_ st [.none, .none, .none, .none] 0 [U, X b, .dead, .dead]) := by
  let ⟨args, cm⟩ := q
  let ⟨v, r, e, c, h1⟩ := checkArgsMatchV2_cons_iff.mp hV.2.1
  cases checkArgsMatchV2_nil_iff.mp h1
  cases e
  let ⟨b, eb, hT⟩ := checkValV2_int_iff.mp c
  cases eb
  unfold initStateTbWith
  dsimp only
  rw [ite_bool_false (b := !P.pointerWidthBits.beq 64 || !P.mirProfileVersion.beq 3) rfl,
    ite_bool_false (b := !validCallerMemory cm) (by rw [hV.1]; rfl),
    show Trusted.MirSemantics.getElem? P.bodies P.entryDefId = some Captured.body_0 from rfl]
  dsimp only
  rw [ite_bool_false]
  rw [ite_bool_false]
  rw [ite_bool_false]
  rw [ite_bool_false]
  rw [ite_bool_false]
  · have hE : (entryMemoryForArgsV2 cm (List.take Captured.body_0.argumentCount (List.drop 1 Captured.body_0.locals))
        [Val.scalar ⟨.isize, false, b⟩]) = entryMemoryWithCaller cm := rfl
    rw [hE]
    have ⟨h1, h2, h3⟩ := register_keeps (entryMemoryWithCaller cm).allocations
      { frames := [], nextFrameId := 1, nextTag := 1, tbState := { frames := [], allocTrees := [] },
        memTags := [], allocRootTags := [], callerMem := cm, mem := entryMemoryWithCaller cm }
    generalize tbRegisterMissingAllocs _ (entryMemoryWithCaller cm).allocations = R at h1 h2 h3 ⊢
    have hB : miriBeginFrame R.tbState 1 =
        .ok { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := R.tbState.allocTrees } := by
      unfold miriBeginFrame
      rw [h2]
      rfl
    rw [hB]
    exact ⟨b, { R with nextFrameId := 2, memTags := [], tbState := { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := R.tbState.allocTrees } },
      c, congrArg MemoryState.exposedAllocs h1, rfl⟩
  · rfl
  · exact congrArg Bool.not hV.2.2.1
  · exact congrArg Bool.not hV.2.1
  · rfl
  · rfl

theorem peek_faults {q : Query} (hV : ValidEntryArgsTb Captured.body_0 q) :
    ReachesResultTbWith P M q (.fault .undefined) := by
  let ⟨b, st, c, hE, hI⟩ := init_peek hV
  let ⟨fr, nf, nt, tb, mt, rt, cm, ⟨m1, m2, m3⟩, et⟩ := st
  cases hE
  let S : StateTb := ⟨fr, nf, nt, tb, mt, rt, cm, ⟨m1, m2, []⟩, et⟩
  let N : List TbTagVal := [.none, .none, .none, .none]
  let Q : LocalSlot := .immediate (some (.ptr ⟨none, UInt64.ofNat b.toNat, .isize⟩))
  have s0 : evalStepTbDet P M (at_ S N 0 [U, X b, .dead, .dead]) =
      .step (at_ S N 1 [U, X b, U, .dead]) := rfl
  have s1 : evalStepTbDet P M (at_ S N 1 [U, X b, U, .dead]) = .step (at_ S N 2 [U, X b, U, U]) := rfl
  have s2 : evalStepTbDet P M (at_ S N 2 [U, X b, U, U]) = .step (at_ S N 3 [U, X b, U, X b]) := by
    unfold evalStepTbDet
    dsimp only [at_]
    change evalStatementTb Captured.body_0.tbMeta Captured.body_0 _ [] _ _ = _
    unfold evalStatementTb
    dsimp only
    rw [show placeStaticTyV2 Captured.body_0.locals ⟨3, []⟩ = some (.int .isize false) from rfl]
    dsimp only
    rw [show resolvePlaceDestTb _ _ _ _ _ _ = .ok _ from rfl]
    dsimp only
    rw [show evalRvalueTb _ _ _ _ _ _ _ _ _ = .ok _ from rfl]
    dsimp only
    unfold writePlaceDestTb
    rw [show writePlaceDestV2 _ _ _ _ _ = .ok _ from writePlaceDestV2_immediate_ok c rfl rfl]
    rfl
  have s3 : evalStepTbDet P M (at_ S N 3 [U, X b, U, X b]) = .step (at_ S N 4 [U, X b, Q, U]) := by
    unfold evalStepTbDet
    dsimp only [at_]
    change evalStatementTb Captured.body_0.tbMeta Captured.body_0 _ [] _ _ = _
    unfold evalStatementTb
    dsimp only
    rw [show placeStaticTyV2 Captured.body_0.locals ⟨2, []⟩ = some (.rawPtr .shared (.int .i64 false)) from rfl]
    dsimp only
    rw [show resolvePlaceDestTb _ _ _ _ _ _ = .ok _ from rfl]
    dsimp only
    rw [show evalRvalueTb _ _ _ _ _ _ _ _ _ = .ok _ from rfl]
    dsimp only
    unfold writePlaceDestTb
    rw [show writePlaceDestV2 _ _ _ _ _ = .ok _ from writePlaceDestV2_immediate_ok rfl rfl rfl]
    rfl
  have s4 : evalStepTbDet P M (at_ S N 4 [U, X b, Q, U]) = .step (at_ S N 5 [U, X b, Q, .dead]) := rfl
  have s5 : evalStepTbDet P M (at_ S N 5 [U, X b, Q, .dead]) = .fault .undefined := by
    unfold evalStepTbDet
    dsimp only [at_]
    change evalStatementTb Captured.body_0.tbMeta Captured.body_0 _ [] _ _ = _
    unfold evalStatementTb
    dsimp only
    rw [show placeStaticTyV2 Captured.body_0.locals ⟨0, []⟩ = some (.int .i64 false) from rfl]
    dsimp only
    rw [show resolvePlaceDestTb _ _ _ _ _ _ = .ok _ from rfl]
    dsimp only
    rw [show evalRvalueTb _ _ _ _ _ _ _ _ _ = .error .undefined from ?_]
    · rfl
    · have r5 : readPlaceV2 Captured.body_0.locals [U, X b, Q, .dead] S.mem false ⟨2, [.deref]⟩ =
          .error .undefined := no_provenance (Nat.beq (UInt64.ofNat b.toNat).toNat 0) _
      unfold evalRvalueTb evalOperandToSlotTb
      dsimp only
      unfold readPlaceTb
      rw [show Trusted.MirSemantics.getElem? Captured.body_0.locals 2 =
          some (.rawPtr .shared (.int .i64 false)) from rfl,
        show Trusted.MirSemantics.getElem? [U, X b, Q, LocalSlot.dead] 2 = some Q from rfl]
      dsimp only [Q]
      rw [show readSlotValTb _ _ _ _ = .ok _ from rfl]
      dsimp only
      rw [show tbTouchIndexProjs _ _ _ [] = .ok _ from rfl, show resolveIndexProjsV2 _ _ _ [] = .ok _ from rfl]
      dsimp only
      rw [show tbCheckDowncastProjs _ _ _ _ _ = .ok _ from rfl]
      dsimp only
      rw [r5]
      rfl
  have one {a a' : StateTb} (h : evalStepTbDet P M a = .step a') :
      StepTbWith P M a (.step a') := step_of h (fun h => by cases h)
  unfold ReachesResultTbWith
  rw [hI]
  exact ⟨_, .tail (.tail (.tail (.tail (.tail (.refl _) (one s0)) (one s1)) (one s2)) (one s3)) (one s4),
    step_of s5 (fun h => by cases h)⟩

theorem common : Trusted.Framework.EnvelopeCommonValid Trusted.Framework.MirProfileV3Tb
    Captured.program Spec.specs.claimShapes Spec.specs.gaps := by
  refine ⟨by decide, rfl, fun d body h => ?_, rfl, fun _ => .head _, ⟨rfl, .tail _ (.head _)⟩,
    fun cs h => ?_, fun g h => ?_⟩
  · match d with
    | 0 => cases h; rfl
    | _ + 1 => cases h
  · cases h with
    | head => exact ⟨rfl, fun g h => by cases h⟩
    | tail _ h => cases h
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))

theorem verify : Expected.claim := by
  refine ⟨rfl, fun _ => .head _, ⟨common, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, fun _ hV => peek_faults hV, trivial⟩
  · intro e h
    cases h with
    | head => exact ⟨.head _, fun h => by cases h⟩
    | tail _ h => cases h
  · exact ⟨by decide, (fun _ h => by cases h), trivial⟩
  · intro e h
    cases h with
    | head =>
      refine ⟨0, Captured.body_0, rfl, rfl, rfl, rfl, fun g h => ?_, fun _ _ h => (h rfl).elim,
        fun _ _ h => (h.1 rfl).elim, .inr ⟨rfl, .tail _ (.tail _ (.head _))⟩⟩
      cases h with
      | head => exact .tail _ (.tail _ (.tail _ (.head _)))
      | tail _ h => cases h with
        | head => exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
        | tail _ h => cases h
    | tail _ h => cases h
  · exact fun _ h => by cases h
  · exact fun _ h => by cases h
  · intro d body h
    match d with
    | 0 => cases h; exact .head _
    | _ + 1 => cases h

end Proof
