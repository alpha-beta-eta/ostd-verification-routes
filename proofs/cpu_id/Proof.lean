prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Expected
import Anneal.InitLemmas
import Anneal.LoopInvV2
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2Memory.RefValidCore
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirSymExec.V2 Anneal.LoopInvV2

abbrev isz : MirTy := .int .isize false
noncomputable abbrev P (d : Nat) : Program := entryProgForBody Captured.program d

/-! ## Initialized bytes -/

theorem init_bytes : ∀ {bs : List AllocByte} {raw}, initBytes? bs = some raw →
    raw.length = bs.length ∧ isSliceAllInit bs = true
  | [], _, h => by cases h; exact ⟨rfl, rfl⟩
  | .uninit :: _, _, h => by cases h
  | .init _ _ :: bs, raw, h => by
    unfold initBytes? at h
    cases e : initBytes? bs with
    | none => rw [e] at h; cases h
    | some r =>
      rw [e] at h; cases h
      exact ⟨congrArg Nat.succ (init_bytes e).1, (init_bytes e).2⟩

theorem bytes_init : ∀ {bs : List AllocByte}, isSliceAllInit bs = true →
    ∃ raw, initBytes? bs = some raw
  | [], _ => ⟨[], rfl⟩
  | .uninit :: _, h => by cases h
  | .init b _ :: bs, h => by
    let ⟨r, e⟩ := bytes_init (bs := bs) h
    exact ⟨b :: r, by unfold initBytes?; rw [e]⟩

theorem init_split : ∀ (k : Nat) (bs : List AllocByte),
    isSliceAllInit (bs.take k) = true → isSliceAllInit (bs.drop k) = true →
    isSliceAllInit bs = true
  | 0, _, _, h => h
  | _ + 1, [], _, _ => rfl
  | _ + 1, .uninit :: _, h, _ => by cases h
  | k + 1, .init _ _ :: bs, h, h' => init_split k bs h h'

theorem dec_eq {bs : List AllocByte} (hL : bs.length = 8) :
    decodeValV2 profileV2TargetEndian isz bs =
      match initBytes? bs with
      | none => .ok none
      | some raw => .ok (some (.scalar ⟨.isize, false,
          BitVec.ofNat 128 (natOfLeBytes raw)⟩)) := by
  change decodeVal profileV2TargetEndian isz bs = _
  unfold decodeVal
  dsimp only [layoutOfTy]
  rw [hL]
  cases e : initBytes? bs with
  | none => rfl
  | some raw =>
    have hLt : natOfLeBytes raw < 2 ^ 64 := by
      have h := natOfLeBytes_lt raw
      rw [(init_bytes e).1, hL] at h; exact h
    have hT : truncateBits .isize (BitVec.ofNat 128 (natOfLeBytes raw)) =
        BitVec.ofNat 128 (natOfLeBytes raw) := truncateBits_ofNat_of_lt .isize hLt
    change (match (if (truncateBits .isize (BitVec.ofNat 128 (natOfLeBytes raw)) !=
          BitVec.ofNat 128 (natOfLeBytes raw)) then
          Except.error FaultKind.unsupported
        else Except.ok (Val.scalar ⟨.isize, false, truncateBits .isize
          (BitVec.ofNat 128 (natOfLeBytes raw))⟩)) with
      | Except.ok v => Except.ok (some v)
      | Except.error k => Except.error k) = _
    rw [hT, ite_bool_false (bne_self_eq_false _)]

/-- A successfully decoded `[usize; n]` consists of initialized bytes. -/
theorem chunks_init : ∀ (n : Nat) (bs : List AllocByte) (vs), bs.length = n * 8 →
    decodeFixedChunks 8 (decodeValV2 profileV2TargetEndian isz) n bs =
      .ok (some vs) → isSliceAllInit bs = true
  | 0, [], _, _, _ => rfl
  | n + 1, bs, vs, hL, h => by
    have h8 : (bs.take 8).length = 8 := by
      rw [List.length_take, hL, Nat.succ_mul]
      exact Nat.min_eq_left (Nat.le_add_left _ _)
    have hD : (bs.drop 8).length = n * 8 := by
      rw [List.length_drop, hL, Nat.succ_mul, Nat.add_sub_cancel]
    unfold decodeFixedChunks at h
    rw [dec_eq h8] at h
    cases e : initBytes? (bs.take 8) with
    | none =>
      rw [e] at h
      cases e' : decodeFixedChunks 8 (decodeValV2 profileV2TargetEndian isz) n
        (bs.drop 8) with
      | error _ => rw [e'] at h; cases h
      | ok o => rw [e'] at h; cases o <;> cases h
    | some raw =>
      rw [e] at h
      cases e' : decodeFixedChunks 8 (decodeValV2 profileV2TargetEndian isz) n
        (bs.drop 8) with
      | error _ => rw [e'] at h; cases h
      | ok o =>
        cases o with
        | none => rw [e'] at h; cases h
        | some ws =>
          exact init_split 8 bs (init_bytes e).2 (chunks_init n _ ws hD e')

/-! ## The table of storages -/

/-- `p` points to four initialized, aligned `usize`s. -/
def Table (m : MemoryState) (p : PtrVal) (aid : AllocId) (a : Allocation) : Prop :=
  p.allocId = some aid ∧ findAllocation aid m.allocations = some a ∧ a.live = true ∧
    p.offsetBytes.toNat + 32 ≤ a.bytes.length ∧
    isAligned a p.offsetBytes.toNat 3 = true ∧
    isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take 32) = true

theorem table_of_ref {m : MemoryState} {p : PtrVal}
    (h : refValidInMem m .shared (.array isz 4) (.ptr p) = .ok ()) :
    ∃ aid a, Table m p aid a := by
  rw [V2Memory.Internal.refValidInMem_ptr_eq m .shared (.array isz 4) p rfl] at h
  unfold V2Memory.Internal.refPtrBody at h
  rw [show layoutOfTyV2 (.array isz 4) = some ⟨32, 3⟩ from rfl] at h
  dsimp only at h
  cases hA : p.allocId with
  | none =>
    rw [hA] at h; dsimp only at h
    rw [show (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 32) = true by
      cases Nat.beq p.offsetBytes.toNat 0 <;> rfl] at h
    cases h
  | some aid =>
    rw [hA] at h; dsimp only at h
    cases hF : findAllocation aid m.allocations with
    | none => rw [hF] at h; cases h
    | some a =>
      rw [hF] at h; dsimp only at h
      cases hL : a.live with
      | false => rw [hL] at h; cases h
      | true =>
      cases hB : isInBounds a p.offsetBytes.toNat 32 with
      | false => rw [hL, hB] at h; cases h
      | true =>
      cases hAl : isAligned a p.offsetBytes.toNat 3 with
      | false => rw [hL, hB, hAl] at h; cases h
      | true =>
        rw [hL, hB, hAl] at h
        have hB' : p.offsetBytes.toNat + 32 ≤ a.bytes.length :=
          Nat.le_of_ble_eq_true hB
        have hLen : ((a.bytes.drop p.offsetBytes.toNat).take 32).length = 4 * 8 := by
          rw [List.length_take, List.length_drop]
          exact Nat.min_eq_left (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hB'))
        refine ⟨aid, a, hA, hF, hL, hB', hAl, ?_⟩
        change (match decodeValV2 profileV2TargetEndian (.array isz 4)
            ((a.bytes.drop p.offsetBytes.toNat).take 32) with
          | .ok (some d) => recOwnedValidFromV2 m false [aid] (.array isz 4) d
          | .ok none => .error .undefined
          | .error k => .error k) = _ at h
        have e : decodeValV2 profileV2TargetEndian (.array isz 4)
            ((a.bytes.drop p.offsetBytes.toNat).take 32) =
          match decodeFixedChunks 8 (decodeValV2 profileV2TargetEndian isz) 4
              ((a.bytes.drop p.offsetBytes.toNat).take 32) with
          | .error k => .error k
          | .ok none => .ok none
          | .ok (some vs) => .ok (some (.array vs)) := by
          conv => lhs; unfold decodeValV2
          rw [show layoutOfTyV2 isz = some ⟨8, 3⟩ from rfl]
          dsimp only
          rw [hLen]; rfl
        rw [e] at h
        cases hD : decodeFixedChunks 8 (decodeValV2 profileV2TargetEndian isz) 4
            ((a.bytes.drop p.offsetBytes.toNat).take 32) with
        | error _ => rw [hD] at h; cases h
        | ok o =>
          cases o with
          | none => rw [hD] at h; cases h
          | some vs => exact chunks_init 4 _ vs hLen hD

theorem slice_of_table {m : MemoryState} {p : PtrVal} {aid a}
    (h : Table m p aid a) :
    refValidInMem m .shared (.slice isz) (.slicePtr p 4) = .ok () := by
  let ⟨hA, hF, hL, hB, hAl, hI⟩ := h
  rw [V2Memory.Internal.refValidInMem_slice_int_eq,
    show layoutOfTyV2 (.int .isize false) = some ⟨8, 3⟩ from rfl]
  dsimp only
  unfold sliceFromRawPartsCheck sliceRefRawCheck
  rw [hA]
  dsimp only
  rw [hF]
  dsimp only
  rw [hL, show isInBounds a p.offsetBytes.toNat (UInt64.toNat 4 * 8) = true
    from nat_ble_true hB, show isAligned a p.offsetBytes.toNat 3 = true from hAl]
  change (match (if !isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take 32) then
    Except.error FaultKind.undefined else Except.ok (Val.slicePtr p 4)) with
    | .error k => Except.error k | .ok _ => Except.ok ()) = _
  rw [hI]; rfl

/-- Element `k` can be addressed and read. -/
theorem elem_ok {cm : CallerMemory} {p : PtrVal} {aid a} {k : Nat}
    (hCM : validCallerMemory cm = true) (hk : k < 4)
    (h : Table (entryMemoryWithCaller cm) p aid a) :
    ∃ p' n, ptrAddInMem (entryMemoryWithCaller cm) 8 p k = .ok p' ∧
      p'.width = p.width ∧ n < 2 ^ 64 ∧
      readMemPtrV2 (entryMemoryWithCaller cm) isz p' =
        .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩) := by
  let ⟨hA, hF, hL, hB, hAl, hI⟩ := h
  have hk8 : k * 8 + 8 ≤ 32 := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 8 hk
  have hIn : p.offsetBytes.toNat + k * 8 + 8 ≤ a.bytes.length := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hk8 _) hB
  have hOff : p.offsetBytes.toNat + k * 8 < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 8) hIn)
      (entryMemoryWithCaller_bytes_lt cm hCM hF)
  have hI8 := isSliceAllInit_drop_take p.offsetBytes.toNat 32 (k * 8) 8 a.bytes hk8 hI
  have hL8 : ((a.bytes.drop (p.offsetBytes.toNat + k * 8)).take 8).length = 8 := by
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hIn))
  let ⟨raw, hR⟩ := bytes_init hI8
  have hAl' : isAligned a (p.offsetBytes.toNat + k * 8) 3 = true := by
    unfold isAligned at hAl ⊢
    rw [bool_and_left hAl]
    have : (p.offsetBytes.toNat + k * 8) % 8 = p.offsetBytes.toNat % 8 :=
      Nat.add_mul_mod_self_right _ _ _
    change Nat.beq ((p.offsetBytes.toNat + k * 8) % 8) 0 = true
    rw [this]; exact bool_and_right hAl
  refine ⟨{ p with offsetBytes := UInt64.ofNat (p.offsetBytes.toNat + k * 8) },
    natOfLeBytes raw, ?_, rfl, ?_, ?_⟩
  · unfold ptrAddInMem
    dsimp only
    rw [nat_blt_true (show k * 8 < isizeMaxBytes from Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right _ 8) hk8) (by decide)), hA]
    dsimp only
    rw [hF]
    dsimp only
    rw [hL, nat_ble_true (Nat.le_trans (Nat.le_add_right _ 8) hIn)]
    rfl
  · have h := natOfLeBytes_lt raw
    rw [(init_bytes hR).1, hL8] at h; exact h
  · unfold readMemPtrV2
    rw [show isUnsizedTy isz = false from rfl,
      show layoutOfTyV2 isz = some ⟨8, 3⟩ from rfl]
    dsimp only
    rw [hA]
    dsimp only
    rw [toNat_uint64_ofNat_lt hOff]
    unfold loadIndirectV2
    rw [show layoutOfTyV2 isz = some ⟨8, 3⟩ from rfl]
    dsimp only
    rw [readBytes_ok_of_alloc (m := entryMemoryWithCaller cm)
      (place := ⟨aid, p.offsetBytes.toNat + k * 8⟩) hF hL (nat_ble_true hIn) hAl']
    dsimp only
    rw [dec_eq hL8, hR]
    rfl

/-! ## `storage_of` -/

noncomputable abbrev st (cm : CallerMemory) (b i : Nat) (l : List LocalSlot) : State :=
  stateV2 (frameV2 2 b i l) cm (entryMemoryWithCaller cm)

abbrev sliceTy : MirTy := .ref .shared (.slice isz)
abbrev arrTy : MirTy := .ref .shared (.array isz 4)

theorem idx_eq {k : Nat} (hk : k < 4) :
    (truncateBits .isize (BitVec.ofNat 128 k)).toNat = k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem step8 {cm : CallerMemory} {A B : LocalSlot} {k : Nat} (hk : k < 4) :
    evalStepV2 (P 2) (st cm 0 8 [.immediate none, A,
      .immediate (some (Spec.cpuId (BitVec.ofNat 128 k))), .immediate none, B, .dead,
      .immediate none, .immediate none]) =
    .step (st cm 0 9 [.immediate none, A,
      .immediate (some (Spec.cpuId (BitVec.ofNat 128 k))), .immediate none, B, .dead,
      .immediate none, .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 k⟩))]) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem step9 {cm : CallerMemory} {A B C : LocalSlot} {k : Nat} (hk : k < 4) :
    evalStepV2 (P 2) (st cm 0 9 [.immediate none, A, C, .immediate none, B, .dead,
      .immediate none, .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 k⟩))]) =
    .step (st cm 0 10 [.immediate none, A, C, .immediate none, B, .dead,
      .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 k⟩)),
      .immediate none]) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem storage_run {cm : CallerMemory} {t : Val} {k : Nat} (hk : k < 4)
    (hV : ValidEntryArgsV2 Captured.body_2
      ⟨[t, Spec.cpuId (BitVec.ofNat 128 k)], cm⟩) :
    WellFormedV2 (P 2) ⟨[t, Spec.cpuId (BitVec.ofNat 128 k)], cm⟩ := by
  let ⟨v0, r0, e0, c0, _⟩ := checkArgsMatchV2_cons_iff.mp hV.2.1
  cases e0
  let ⟨p, ep, hw⟩ := (checkValV2_ref_sized_iff rfl rfl).mp c0
  subst ep
  have hR : refValidInMem (entryMemoryWithCaller cm) .shared (.array isz 4)
      (.ptr p) = .ok () := by
    have h := bool_and_left hV.2.2.1
    change (match refValidInMem (entryMemoryWithCaller cm) .shared (.array isz 4)
      (.ptr p) with | .ok _ => true | .error _ => false) = true at h
    cases e : refValidInMem (entryMemoryWithCaller cm) .shared (.array isz 4)
      (.ptr p) with
    | error x => rw [e] at h; cases h
    | ok u => cases u; rfl
  let ⟨aid, a, hT⟩ := table_of_ref hR
  have hS := slice_of_table hT
  let ⟨p', n, hAdd, hw', hn, hRead⟩ := elem_ok hV.1 hk hT
  let c : Val := Spec.cpuId (BitVec.ofNat 128 k)
  let kv : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 k⟩
  have hInit := initStateV2_ok_of (p := P 2)
    (q := ⟨[.ptr p, c], cm⟩) (body := Captured.body_2)
    rfl rfl hV.1 rfl rfl rfl rfl rfl rfl rfl rfl hV.2.1 hV.2.2.1 hV.2.2.2.1
  let r : Val := .slicePtr p 4
  let x : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
  let k32 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 k⟩
  let U : LocalSlot := .immediate none
  let A : LocalSlot := .immediate (some (.ptr p))
  let C : LocalSlot := .immediate (some c)
  have cS : checkValV2 r sliceTy = true := c0
  have cP : checkValV2 (.ptr p') (.ref .shared isz) = true :=
    (checkValV2_ref_sized_iff rfl rfl).mpr ⟨p', rfl, by rw [hw']; exact hw⟩
  have cX : checkValV2 x isz = true := by
    have : (BitVec.ofNat 128 n).toNat = n :=
      toNat_bvOfNat_128 (Nat.lt_trans hn (by decide))
    exact checkVal_scalar_of_toNat_lt (w := .isize) (s := false)
      (by rw [this]; exact hn)
  have s3 : evalStepV2 (P 2) (st cm 0 3 [U, A, C, U, U, U, .dead, .dead]) =
      .step (st cm 0 4 [U, A, C, U, U, .immediate (some (.ptr p)), .dead, .dead]) :=
    evalStepV2_assign_local (body := Captured.body_2) rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl hR)
      (writePlaceDestV2_immediate_ok c0 rfl rfl)
  have s4 : evalStepV2 (P 2)
      (st cm 0 4 [U, A, C, U, U, .immediate (some (.ptr p)), .dead, .dead]) =
      .step (st cm 0 5 [U, A, C, U, .immediate (some r), U, .dead, .dead]) := by
    refine evalStepV2_assign_local (body := Captured.body_2) (v := r)
      (l1 := [U, A, C, U, U, U, .dead, .dead])
      (m1 := entryMemoryWithCaller cm) rfl rfl rfl rfl ?_
      (writePlaceDestV2_immediate_ok cS rfl rfl)
    change (match refValidInMem (entryMemoryWithCaller cm) .shared (.array isz 4)
        (.ptr p) with
      | .error k => Except.error k
      | .ok () => match refValidInMem (entryMemoryWithCaller cm) .shared
          (.slice isz) (.slicePtr p 4) with
        | .error k => Except.error k
        | .ok () => Except.ok (Val.slicePtr p 4, [U, A, C, U, U, U, .dead, .dead],
            entryMemoryWithCaller cm)) = _
    rw [hR, hS]
  have s8 : evalStepV2 (P 2)
      (st cm 0 8 [U, A, C, U, .immediate (some r), .dead, U, U]) =
      .step (st cm 0 9 [U, A, C, U, .immediate (some r), .dead, U,
        .immediate (some k32)]) := step8 hk
  have s9 : evalStepV2 (P 2)
      (st cm 0 9 [U, A, C, U, .immediate (some r), .dead, U,
        .immediate (some k32)]) =
      .step (st cm 0 10 [U, A, C, U, .immediate (some r), .dead,
        .immediate (some kv), U]) := step9 hk
  have hArgs : evalArgOperandsV2 Captured.body_2.locals
      [U, A, C, U, .immediate (some r), .dead, .immediate (some kv), .dead]
      (entryMemoryWithCaller cm) [.move ⟨4, []⟩, .move ⟨6, []⟩] =
      .ok ([(sliceTy, r), (.int .isize false, kv)],
        [U, A, C, U, U, .dead, U, .dead], entryMemoryWithCaller cm) := rfl
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      .sliceGetUncheckedIndex [(sliceTy, r), (.int .isize false, kv)]
      (.ref .shared isz) = .ok (.ptr p') (entryMemoryWithCaller cm) := by
    have hIdx := idx_eq hk
    have hC : execCoreCallOp (entryMemoryWithCaller cm) .sliceGetUncheckedIndex
        [(sliceTy, r), (.int .isize false, kv)] (.ref .shared isz) =
        .ok (.ptr p') := by
      change (match refValidInMem (entryMemoryWithCaller cm) .shared (.slice isz)
          (.slicePtr p 4) with
        | .error k => Except.error k
        | .ok () =>
          if (!Nat.blt (truncateBits .isize (BitVec.ofNat 128 k)).toNat 4) = true
          then Except.error .undefined
          else match ptrAddInMem (entryMemoryWithCaller cm) 8 p
              (truncateBits .isize (BitVec.ofNat 128 k)).toNat with
            | .error k => Except.error k
            | .ok p' => Except.ok (Val.ptr p')) = _
      rw [hS, hIdx, hAdd, nat_blt_true hk]; rfl
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [hC] <;> rfl
  have sT : evalStepV2 (P 2)
      (st cm 0 11 [U, A, C, U, .immediate (some r), .dead, .immediate (some kv),
        .dead]) =
      .step (st cm 1 0 [U, A, C, .immediate (some (.ptr p')), U, .dead, U, .dead]) :=
    evalStepV2_coreCall_ok (body := Captured.body_2) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hArgs hCall (writePlaceV2_immediate_ok cP rfl rfl)
  have t2 : evalStepV2 (P 2)
      (st cm 1 2 [U, A, C, .immediate (some (.ptr p')), .dead, .dead, .dead, .dead]) =
      .step (st cm 1 3 [.immediate (some x), A, C, .immediate (some (.ptr p')),
        .dead, .dead, .dead, .dead]) := by
    refine evalStepV2_assign_local (body := Captured.body_2) (v := x)
      (l1 := [U, A, C, .immediate (some (.ptr p')), .dead, .dead, .dead, .dead])
      (m1 := entryMemoryWithCaller cm) rfl rfl rfl rfl ?_
      (writePlaceDestV2_immediate_ok cX rfl rfl)
    have h := readMemPtrV2_to_readPlaceV2_deref
      (bodyLocals := Captured.body_2.locals)
      (ls := [U, A, C, .immediate (some (.ptr p')), .dead, .dead, .dead, .dead])
      (lid := 3) (isRef := true) (reqMut := .shared) rfl rfl hRead
    unfold evalRvalueV2 evalOperandToSlotV2
    dsimp only
    rw [h]
    rfl
  have tR : evalStepV2 (P 2)
      (st cm 1 4 [.immediate (some x), A, C, .dead, .dead, .dead, .dead, .dead]) =
      .done (.returned ⟨x, cm⟩) :=
    evalStepV2_return_entry_ok (body := Captured.body_2) hV.1 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl
  exact wellFormedV2_of_runsV2 (post := fun _ => True) hInit
    (runsV2_step rfl (runsV2_step rfl (runsV2_step rfl (runsV2_step s3
      (runsV2_step s4 (runsV2_step rfl (runsV2_step rfl (runsV2_step rfl
      (runsV2_step s8 (runsV2_step s9 (runsV2_step rfl (runsV2_step sT
      (runsV2_step rfl (runsV2_step rfl (runsV2_step t2 (runsV2_step rfl
      (runsV2_done tR trivial)))))))))))))))))

/-! ## The constructors -/

theorem bsp_run (cm : CallerMemory) (h : validCallerMemory cm = true) :
    execProgV2 (P 0) 5 ⟨[], cm⟩ (fun o => ∃ cm', o = .returned ⟨Spec.cpuId 0, cm'⟩) := by
  unfold execProgV2
  rw [initStateV2_ok_of (body := Captured.body_0) rfl rfl h rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl]
  exact ⟨_, rfl⟩
/-- `from_raw(k)` returns `Some(CpuId(k))` for `k < 4`. -/
theorem raw_lt (b : BitVec 128) (k : Nat) (e : b = BitVec.ofNat 128 k)
    (cm : CallerMemory) (h : validCallerMemory cm = true) (hk : k < 4) :
    execProgV2 (P 1) 20 ⟨[.scalar ⟨.isize, false, b⟩], cm⟩
      (fun o => ∃ cm', o = .returned
        ⟨.adtVal 1 (.tuple [Spec.cpuId (BitVec.ofNat 128 k)]), cm'⟩) := by
  subst e
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    unfold execProgV2
    rw [initStateV2_ok_of (body := Captured.body_1) rfl rfl h rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl]
    exact ⟨_, rfl⟩

/-- `from_raw` returns `None` when the comparison is false. -/
theorem raw_ge {b : BitVec 128} {cm : CallerMemory} (h : validCallerMemory cm = true)
    (hC : checkArgsMatchV2 [.scalar ⟨.isize, false, b⟩] [.int .isize false] = true)
    (hb : decide (decodeScalar ⟨.isize, false, b⟩ <
      decodeScalar ⟨.isize, false, BitVec.ofNat 128 4⟩) = false) :
    ∃ fuel, execProgV2 (P 1) fuel ⟨[.scalar ⟨.isize, false, b⟩], cm⟩
      (fun o => ∃ v cm', o = .returned ⟨.adtVal 0 v, cm'⟩) := by
  refine execProgV2_of_runsV2 (initStateV2_ok_of (body := Captured.body_1) rfl rfl h
    rfl rfl rfl rfl rfl rfl rfl rfl hC rfl rfl) ?_
  let U : LocalSlot := .immediate none
  let X : LocalSlot := .immediate (some (.scalar ⟨.isize, false, b⟩))
  let s (i : Nat) (l : List LocalSlot) : State :=
    stateV2 (frameV2 1 0 i l) cm (entryMemoryWithCaller cm)
  have s2 : evalStepV2 (P 1) (s 2 [liveUninitSlot Captured.ty_3, X, U, U, .dead, .dead, .dead]) =
      .step (s 3 [liveUninitSlot Captured.ty_3, X, U, X, .dead, .dead, .dead]) :=
    evalStepV2_assign_local (body := Captured.body_1) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (bool_and_left hC) rfl rfl)
  have s3 : evalStepV2 (P 1) (s 3 [liveUninitSlot Captured.ty_3, X, U, X, .dead, .dead, .dead]) =
      .step (s 4 [liveUninitSlot Captured.ty_3, X, .immediate (some (.bool false)), U,
        .dead, .dead, .dead]) := by
    rw [← hb]
    exact evalStepV2_assign_local (body := Captured.body_1) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl)
  exact runsV2_step rfl (runsV2_step rfl (runsV2_step s2 (runsV2_step s3
    (show RunsV2 _ _ _ from ⟨16, _, _, rfl⟩))))

/-! ## `storage_of` declared safe -/

noncomputable abbrev S : Program := Spec.declaredSafe Captured.program
noncomputable abbrev sb : Body := { Captured.body_2 with isUnsafe := false }

noncomputable def b0 : AllocByte := .init 0 none

/-- A caller memory with a table of four zeros. -/
noncomputable def tbl : CallerMemory :=
  ⟨[Allocation.mk 1 3 .shared
    [b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0,
     b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0] true]⟩

/-- The call `storage_of(&table, CpuId(4))`. -/
noncomputable def bad : Query := ⟨[.ptr ⟨some 1, 0, .isize⟩, Spec.cpuId 4], tbl⟩

theorem bad_valid : ValidEntryArgsV2 sb bad := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bad_run : ∃ s0, initStateV2 (entryProgForBody S 2) bad = .ok s0 ∧
    execOutcomeStateV2 (entryProgForBody S 2) (fun _ => False)
      (fun k => k = .undefined) 40 s0 := ⟨_, rfl, rfl⟩

theorem un : Spec.UnverifiableIfSafe S := by
  have hF : ReachesResultV2 (entryProgForBody S 2) bad (.fault .undefined) := by
    let ⟨s0, h0, h1⟩ := bad_run
    let ⟨e, res, hR, hT, hRes⟩ := exists_terminal_of_execOutcomeStateV2_of_noFmt rfl h1
    unfold ReachesResultV2
    rw [h0]
    cases res with
    | step _ => exact hRes.elim
    | done _ => exact hRes.elim
    | fault k => cases hRes; exact ⟨e, hR, hT⟩
  refine ⟨⟨bad, bad_valid, hF⟩, fun specs h => ?_⟩
  have hB := h.2.2.2.2.2.2.1 2 sb rfl
  exact (hB.2.2 bad bad_valid (fun h => by cases h)).2 _ hF

/-! ## The theorem -/

/-- What `from_raw` returns: `None`, or `Some` of a value with the invariant. -/
def RawPost (o : TerminalOut) : Prop :=
  (∃ v cm', o = .returned ⟨.adtVal 0 v, cm'⟩) ∨
  ∃ v cm', o = .returned ⟨.adtVal 1 (.tuple [v]), cm'⟩ ∧ Spec.Inv v

theorem bv_eq (b : BitVec 128) : b = BitVec.ofNat 128 b.toNat :=
  BitVec.eq_of_toNat_eq (toNat_bvOfNat_128 b.isLt).symm

theorem inv_of_lt {k : Nat} (hk : k < 4) : Spec.Inv (Spec.cpuId (BitVec.ofNat 128 k)) :=
  ⟨_, rfl, by rw [toNat_bvOfNat_128 (Nat.lt_trans hk (by decide))]; exact hk⟩

theorem bsp_ok {q : Query} (hV : ValidEntryArgsV2 Captured.body_0 q) :
    SatisfiesPostV2 (P 0) q (fun o => ∃ v cm', o = .returned ⟨v, cm'⟩ ∧ Spec.Inv v) := by
  let ⟨args, cm⟩ := q
  cases checkArgsMatchV2_nil_iff.mp hV.2.1
  have h := (wellFormed_and_spec_of_execV2_base _ _ _ _ (bsp_run cm hV.1)).1
  exact ⟨h.1, fun o ho => let ⟨cm', e⟩ := h.2 o ho
    ⟨_, cm', e, inv_of_lt (k := 0) (by decide)⟩⟩

theorem raw_ok {q : Query} (hV : ValidEntryArgsV2 Captured.body_1 q) :
    SatisfiesPostV2 (P 1) q RawPost := by
  let ⟨args, cm⟩ := q
  let ⟨v, r, e, c, h1⟩ := checkArgsMatchV2_cons_iff.mp hV.2.1
  cases checkArgsMatchV2_nil_iff.mp h1
  cases e
  let ⟨b, eb, hT⟩ := checkValV2_int_iff.mp c
  cases eb
  have hb : b.toNat < intWidthModulus .isize := by
    rw [← hT, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
  cases hd : decide (decodeScalar ⟨.isize, false, b⟩ <
      decodeScalar ⟨.isize, false, BitVec.ofNat 128 4⟩) with
  | false =>
    let ⟨fuel, hR⟩ := raw_ge hV.1 hV.2.1 hd
    have h := (wellFormed_and_spec_of_execV2_base _ _ _ _ hR).1
    exact ⟨h.1, fun o ho => .inl (h.2 o ho)⟩
  | true =>
    have hlt := of_decide_eq_true hd
    rw [decodeScalar_unsigned_of_lt hb] at hlt
    have hk : b.toNat < 4 := Int.ofNat_lt.mp hlt
    have e : b = BitVec.ofNat 128 b.toNat := bv_eq b
    have h := (wellFormed_and_spec_of_execV2_base _ _ _ _ (raw_lt b _ e cm hV.1 hk)).1
    exact ⟨h.1, fun o ho => let ⟨cm', eo⟩ := h.2 o ho
      .inr ⟨_, cm', eo, inv_of_lt hk⟩⟩

theorem storage_ok {t c : Val} {cm : CallerMemory} (hI : Spec.Inv c)
    (hV : ValidEntryArgsV2 Captured.body_2 ⟨[t, c], cm⟩) :
    WellFormedV2 (P 2) ⟨[t, c], cm⟩ := by
  let ⟨id, e, hk⟩ := hI
  have e' : id = BitVec.ofNat 128 id.toNat := bv_eq id
  rw [e'] at e
  subst e
  exact storage_run hk hV

theorem obtainable_inv {v : Val} (h : Spec.Obtainable Captured.program v) :
    Spec.Inv v := by
  cases h with
  | bsp hB hV hR =>
    cases hB
    let ⟨_, _, e, hI⟩ := (bsp_ok hV).2 _ hR
    cases e; exact hI
  | from_raw hB hV hR =>
    cases hB
    match (raw_ok hV).2 _ hR with
    | .inl ⟨_, _, e⟩ => cases e
    | .inr ⟨_, _, e, hI⟩ => cases e; exact hI

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, un⟩
  · intro d body hF
    match d with
    | 0 => cases hF; exact ⟨rfl, rfl, fun _ hV _ => (bsp_ok hV).1⟩
    | 1 => cases hF; exact ⟨rfl, rfl, fun _ hV _ => (raw_ok hV).1⟩
    | 2 =>
      cases hF
      refine ⟨rfl, rfl, fun q hV hS => ?_⟩
      let ⟨args, cm⟩ := q
      let ⟨t, r0, e0, _, h1⟩ := checkArgsMatchV2_cons_iff.mp hV.2.1
      let ⟨c, r1, e1, _, h2⟩ := checkArgsMatchV2_cons_iff.mp h1
      cases checkArgsMatchV2_nil_iff.mp h2
      cases e1; cases e0
      exact storage_ok (hS rfl) hV
    | _ + 3 => cases hF
  · exact fun v h => ⟨obtainable_inv h, fun _ _ hV => storage_ok (obtainable_inv h) hV⟩

end Proof
