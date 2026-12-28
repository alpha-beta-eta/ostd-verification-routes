prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Expected
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2ReturnMem
import Anneal.MirSymExec.V2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.MirSymExec.V2 Anneal.SccSharding

abbrev isz : MirTy := .int .isize false
abbrev u8 : MirTy := .int .i8 false
abbrev n (k : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 k⟩
abbrev pairT : MirTy := .tuple [isz, .bool]
abbrev byte (b : UInt8) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩

/-! ## Scalars -/

theorem n_toNat {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 128 k).toNat = k :=
  toNat_bvOfNat_128 (Nat.lt_trans h (by decide))

theorem n_ok {k : Nat} (h : k < 2 ^ 64) : checkValV2 (n k) isz = true :=
  checkVal_scalar_of_toNat_lt (w := .isize) (s := false)
    (by rw [n_toNat h]; exact h)

theorem n_dec {k : Nat} (h : k < 2 ^ 64) :
    decodeScalar ⟨.isize, false, BitVec.ofNat 128 k⟩ = Int.ofNat k := by
  rw [decodeScalar_unsigned_of_lt (by rw [n_toNat h]; exact h), n_toNat h]

theorem lt_ev {i l : Nat} (hi : i < 2 ^ 64) (hl : l < 2 ^ 64) :
    evalBinOp .lt (n i) (n l) =
      .ok (.bool (decide (Int.ofNat i < Int.ofNat l))) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.1, n_dec hi, n_dec hl]

theorem succ_ev {i : Nat} (h : i + 1 < 2 ^ 64) :
    evalBinOp .add (n i) (n 1) = .ok (n (i + 1)) := by
  have hi : i < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self i) h
  have h1 : (1 : Nat) < 2 ^ 64 := by decide
  rw [evalBinOp_add_unsigned_eq .isize (by rw [n_toNat hi]; exact hi)
    (by rw [n_toNat h1]; exact h1), n_toNat hi, n_toNat h1]
  rw [show Nat.mod (i + 1) (intWidthModulus .isize) = i + 1 from
    Nat.mod_eq_of_lt h]

theorem succ_ovf {i : Nat} (h : i + 1 < 2 ^ 64) :
    evalBinOp .addWithOverflow (n i) (n 1) =
      .ok (.tuple [n (i + 1), .bool false]) := by
  have hi : i < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self i) h
  have h1 : (1 : Nat) < 2 ^ 64 := by decide
  rw [evalBinOp_addWithOverflow_unsigned_eq .isize (by rw [n_toNat hi]; exact hi)
    (by rw [n_toNat h1]; exact h1), n_toNat hi, n_toNat h1]
  rw [show Nat.mod (i + 1) (intWidthModulus .isize) = i + 1 from
    Nat.mod_eq_of_lt h, show decide (intWidthModulus .isize ≤ i + 1) = false from
      decide_eq_false (Nat.not_le_of_lt h)]

theorem byte_lt (b : UInt8) : b.toNat < 2 ^ 8 := b.toBitVec.isLt

theorem byte_toNat (b : UInt8) : (BitVec.ofNat 128 b.toNat).toNat = b.toNat :=
  toNat_bvOfNat_128 (Nat.lt_trans (byte_lt b) (by decide))

theorem ne_ev (b : UInt8) :
    evalBinOp .ne (byte b) (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩) =
      .ok (.bool (Int.ofNat b.toNat != Int.ofNat 0)) := by
  rw [(evalBinOp_cmp_eq .i8 false _ _).2.1,
    decodeScalar_unsigned_of_lt (by rw [byte_toNat]; exact byte_lt b), byte_toNat]
  rfl

/-! ## Reading one byte of the slice -/

theorem init_at : ∀ (l : List AllocByte) (k : Nat), k < l.length →
    isSliceAllInit ((l.drop k).take 1) = true →
    ∃ b pr, Trusted.MirSemantics.getElem? l k = some (.init b pr) ∧
      (l.drop k).take 1 = [.init b pr]
  | [], _, h, _ => False.elim (Nat.not_lt_zero _ h)
  | .init b pr :: _, 0, _, _ => ⟨b, pr, rfl, rfl⟩
  | .uninit :: _, 0, _, h => by cases h
  | _ :: l, k + 1, h, hi => init_at l k (Nat.lt_of_succ_lt_succ h) hi

theorem decode_byte (b : UInt8) (pr : Option AllocId) :
    decodeValV2 profileV2TargetEndian u8 [.init b pr] =
      .ok (some (byte b)) := by
  have hN : decodeUInt TargetEndian.little [b] = b.toNat := by
    change b.toNat + 256 * 0 = b.toNat; rfl
  have hT : truncateBits .i8 (BitVec.ofNat 128 b.toNat) =
      BitVec.ofNat 128 b.toNat :=
    truncateBits_of_toNat_lt (by rw [byte_toNat]; exact byte_lt b)
  change (match (if (truncateBits .i8 (BitVec.ofNat 128
        (decodeUInt TargetEndian.little [b])) !=
        BitVec.ofNat 128 (decodeUInt TargetEndian.little [b])) then
        Except.error FaultKind.unsupported
      else Except.ok (Val.scalar ⟨.i8, false, truncateBits .i8
        (BitVec.ofNat 128 (decodeUInt TargetEndian.little [b]))⟩)) with
    | Except.ok v => Except.ok (some v)
    | Except.error k => Except.error k) = _
  rw [hN, hT, ite_bool_false (bne_self_eq_false _)]

/-- Everything the loop needs to know about `used[k]`. -/
theorem elem_ok {cm : CallerMemory} {p : PtrVal} {len : UInt64} {k : Nat}
    (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8)
      (.slicePtr p len) = .ok ())
    (hk : k < len.toNat) :
    ∃ aid off b pr, Spec.byteAt cm p k = some (.init b pr) ∧
      sliceElemAddrV2 (entryMemoryWithCaller cm) u8 p len.toNat
        [.constantIndex k (k + 1) false] = .ok (u8, aid, off) ∧
      off < Nat.pow 2 64 ∧
      readMemPtrV2 (entryMemoryWithCaller cm) u8
        ⟨some aid, UInt64.ofNat off, .isize⟩ = .ok (byte b) := by
  let ⟨_, _, hNone, hSome⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hRef)
  cases hA : p.allocId with
  | none =>
    rw [(hNone hA).2] at hk; exact False.elim (Nat.not_lt_zero _ hk)
  | some aid =>
    let ⟨a, hFind, hLive, hBnd, _, hInit⟩ := hSome aid hA
    have hIn : p.offsetBytes.toNat + k < a.bytes.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hBnd
    let ⟨b, pr, hGet, hTake⟩ := init_at a.bytes _ hIn
      (isSliceAllInit_drop_take _ _ k 1 _ hk hInit)
    have hOff : p.offsetBytes.toNat + k < Nat.pow 2 64 :=
      Nat.lt_trans hIn (entryMemoryWithCaller_bytes_lt cm hCM hFind)
    have hB : isInBounds a (p.offsetBytes.toNat + k) 1 = true :=
      Nat.ble_eq_true_of_le hIn
    refine ⟨aid, p.offsetBytes.toNat + k, b, pr, ?_, ?_, hOff, ?_⟩
    · unfold Spec.byteAt
      rw [hA]; dsimp only
      rw [show findAllocation aid cm.allocations = some a from hFind]
      exact hGet
    · unfold sliceElemAddrV2
      rw [show layoutOfTyV2 u8 = some ⟨1, 0⟩ from rfl]
      dsimp only
      rw [show constantIndexOffset len.toNat k (k + 1) false = .ok k by
        unfold constantIndexOffset
        rw [nat_ble_true hk, nat_blt_true hk]; rfl]
      dsimp only
      rw [show projectMemoryLayoutV2 u8 [] = .ok (u8, 0) from rfl, hA]
      dsimp only
      rw [hFind]
      dsimp only
      rw [Nat.mul_one, hLive, hB, isAligned_zero]
      rfl
    · unfold readMemPtrV2
      rw [show isUnsizedTy u8 = false from rfl,
        show layoutOfTyV2 u8 = some ⟨1, 0⟩ from rfl]
      dsimp only
      rw [toNat_uint64_ofNat_lt hOff]
      unfold loadIndirectV2
      rw [show layoutOfTyV2 u8 = some ⟨1, 0⟩ from rfl]
      dsimp only
      rw [readBytes_ok_of_alloc (m := entryMemoryWithCaller cm)
        (place := ⟨aid, p.offsetBytes.toNat + k⟩) hFind hLive hB
        (isAligned_zero _ _)]
      dsimp only
      rw [hTake, decode_byte]
      rfl

/-! ## The loop -/

/-- Symbolic state at the loop head (`bb1`). Locals 5 (`()`) and 13 (the
slice length) are uninitialised on entry and initialised after an iteration. -/
noncomputable abbrev headLocals (i : SymValV2) : Option SymValV2 → List SymSlotV2
  | none => [.uninit isz, .val (.arg 0), .val (.arg 1), .val i, .uninit .unit,
      .uninit .unit, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
      .uninit isz, .uninit .bool, .uninit pairT, .uninit .never, .dead,
      .uninit .never]
  | some l => [.uninit isz, .val (.arg 0), .val (.arg 1), .val i, .uninit .unit,
      .val (.conc .unit), .dead, .dead, .dead, .dead, .dead, .dead, .dead,
      .val l, .uninit .bool, .uninit pairT, .uninit .never, .dead,
      .uninit .never]

noncomputable abbrev head (i : SymValV2) (l : Option SymValV2) : SymFrameV2 :=
  { defId := 0, blockIdx := 1, stmtIdx := 0,
    locals := binTreeOfList (headLocals i l), mem := .entry }

abbrev cuts : SymCutConfigV2 := ⟨[1], [], []⟩
abbrev used : SymValV2 := .arg 0
abbrev len : SymValV2 := .sliceLen used
abbrev cond (i : SymValV2) : SymValV2 := .binOp .lt i len
abbrev elemP (i : SymValV2) : SymValV2 := .sliceDynElemPtr .entry u8 used i
abbrev elem (i : SymValV2) : SymValV2 := .load .entry (elemP i) u8
abbrev busy (i : SymValV2) : SymValV2 :=
  .binOp .ne (elem i) (.conc (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩))
abbrev sum (i : SymValV2) : SymValV2 := .binOp .addWithOverflow i (.conc (n 1))
abbrev next (i : SymValV2) : SymValV2 := .projField 0 (sum i)
abbrev reb : SymObligationV2 := .reborrowValid .entry .shared (.slice u8) used
abbrev exitT (i : SymValV2) : SymTreeV2 :=
  .ret isz i [.checkVal (.conc .unit) .unit, .checkVal i isz] .entry

theorem entry_tree :
    symExecTreeV2 Captured.body_0 cuts 10 (initSymFrameV2 0 Captured.body_0) [] =
      .ok (.cutBlock 1 (head (.arg 1) none) [.checkVal (.arg 1) isz]) := rfl

/-- One iteration of the loop, as computed by the symbolic executor. -/
noncomputable abbrev bodyT (i : SymValV2) : SymTreeV2 :=
  .splitBool (cond i)
    [.checkVal i isz, reb, .checkVal used (.ref .shared (.slice u8)), reb,
      .checkVal len isz, .checkVal (cond i) .bool]
    (exitT i)
    (.assertGuard (cond i) true
      [.checkVal i isz, reb, .checkVal len isz, .checkVal (cond i) .bool]
      (.splitBool (busy i)
        [.sliceDynElemValid .entry u8 used i, .readable .entry (elemP i) u8,
          .checkVal (elem i) u8, .checkVal (busy i) .bool]
        (exitT i)
        (.assertGuard (.projField 1 (sum i)) false
          [.checkVal (sum i) pairT, .checkVal (sum i) pairT]
          (.cutBlock 1 (head (next i) (some len))
            [.checkVal (next i) isz, .checkVal (.conc .unit) .unit]))))

theorem body_tree (i : SymValV2) (l : Option SymValV2) :
    symExecFromCutStepV2 Captured.body_0 cuts 60 (head i l) [] = .ok (bodyT i) := by
  cases l <;> rfl

/-- Values of the locals at the loop head when `i = k`; `l` is `none` on the
first visit and holds the slice length afterwards. -/
noncomputable abbrev lsAt (u s : Val) (k : Nat) (l : Option Val) : List LocalSlot :=
  [.immediate none, .immediate (some u), .immediate (some s),
    .immediate (some (n k)), .immediate (some .unit), .immediate (some .unit),
    .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .immediate l, .immediate none, liveUninitSlot pairT, liveUninitSlot .never, .dead,
    liveUninitSlot .never]

theorem head_conc {u s : Val} {base : MemoryState} {i : SymValV2} {k : Nat}
    {l : Option SymValV2} {v : Option Val}
    (hi : i.evalFrom [u, s] base = some (n k))
    (hl : (l.map fun x => x.evalFrom [u, s] base) = v.map some) :
    concretizeLocalsV2From [u, s] base (head i l).locals = some (lsAt u s k v) := by
  dsimp only [head, concretizeLocalsV2From]
  rw [binTreeToListMapOpt_ofList]
  cases l with
  | none =>
    cases v with
    | some _ => cases hl
    | none =>
      dsimp only [headLocals, listMapOpt, List.foldr, SymSlotV2.concretizeFrom]
      rw [hi]; rfl
  | some x =>
    cases v with
    | none => cases hl
    | some w =>
      have hx : x.evalFrom [u, s] base = some w := Option.some.inj hl
      dsimp only [headLocals, listMapOpt, List.foldr, SymSlotV2.concretizeFrom]
      rw [hi, hx]; rfl

noncomputable abbrev P : Program := entryProgForBody Captured.program 0

section
variable {cm : CallerMemory} {p : PtrVal} {ln : UInt64} {start : BitVec 128}

noncomputable abbrev call (cm : CallerMemory) (p : PtrVal) (ln : UInt64)
    (start : BitVec 128) : Query :=
  ⟨[.slicePtr p ln, .scalar ⟨.isize, false, start⟩], cm⟩

noncomputable abbrev at_ (cm : CallerMemory) (p : PtrVal) (ln : UInt64)
    (start : BitVec 128) (k : Nat) (l : Option Val) : State :=
  stateV2 (frameV2 0 1 0 (lsAt (.slicePtr p ln) (.scalar ⟨.isize, false, start⟩) k l))
    cm (entryMemoryWithCaller cm)

/-- Everything before `k` is in use; `m` bounds the remaining iterations. -/
def Inv (cm : CallerMemory) (p : PtrVal) (ln : UInt64) (start : BitVec 128)
    (m : Nat) (s : State) : Prop :=
  ∃ k l, k < 2 ^ 64 ∧ ln.toNat - k < m ∧ start.toNat ≤ k ∧
    (∀ j, start.toNat ≤ j → j < k → j < ln.toNat ∧ Spec.isUsed cm p j) ∧
    s = at_ cm p ln start k l

abbrev Post (cm : CallerMemory) (p : PtrVal) (ln : UInt64) (start : BitVec 128)
    (out : TerminalOut) : Prop :=
  ∃ r : Nat, r < 2 ^ 64 ∧ Spec.FirstFree cm p ln.toNat start.toNat r ∧
    out = .returned ⟨n r, cm⟩

theorem step (hV : ValidEntryArgsV2 Captured.body_0 (call cm p ln start))
    (m : Nat) (s : State) (h : Inv cm p ln start (m + 1) s) :
    ∃ f, wpUntilOkV2 P (fun s' => Inv cm p ln start m s' ∨ False)
      (Post cm p ln start) f s := by
  let ⟨k, l, hk, hm, hsk, hpre, hs⟩ := h
  subst hs
  have hCM : validCallerMemory cm = true := hV.1
  have hU : checkValV2 (.slicePtr p ln) (.ref .shared (.slice u8)) = true :=
    bool_and_left hV.2.1
  have hR : refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8)
      (.slicePtr p ln) = .ok () := by
    have h := hV.2.2.1
    dsimp only [Captured.body_0, List.append, List.drop, List.take,
      refsValidInMemList, refsValidInMem] at h
    cases e : refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8)
      (.slicePtr p ln) with
    | error x => rw [e] at h; cases h
    | ok u => cases u; rfl
  have hl : ln.toNat < 2 ^ 64 := ln.toBitVec.isLt
  let args : List Val := (call cm p ln start).args
  let base := entryMemoryWithCaller cm
  let i : SymValV2 := .conc (n k)
  have eL : len.evalFrom args base = some (n ln.toNat) := by
    change some (Val.scalar ⟨.isize, false,
      truncateBits .isize (BitVec.ofNat 128 ln.toNat)⟩) = _
    rw [truncateBits_ofNat_of_lt .isize hl]
  have eC : (cond i).evalFrom args base =
      some (.bool (decide (Int.ofNat k < Int.ofNat ln.toNat))) := by
    rw [SymValV2.evalFrom_binOp, eL]
    change (match evalBinOp .lt (n k) (n ln.toNat) with
      | .ok r => some r | .error _ => none) = _
    rw [lt_ev hk hl]
  have cI : ∃ v, i.evalFrom args base = some v ∧ checkValV2 v isz = true :=
    ⟨n k, rfl, n_ok hk⟩
  have cR : symObligationHoldsV2From args base reb := ⟨base, _, rfl, rfl, hR⟩
  have cL : ∃ v, len.evalFrom args base = some v ∧ checkValV2 v isz = true :=
    ⟨_, eL, n_ok hl⟩
  have cC : ∃ v, (cond i).evalFrom args base = some v ∧
      checkValV2 v .bool = true := ⟨_, eC, rfl⟩
  -- Leaving the loop at `k`.
  have hExit (hEnd : ln.toNat ≤ k ∨ Spec.isFree cm p k) :
      SymTreeHoldsV2 P (call cm p ln start) (Post cm p ln start)
        (fun _ fr ms => Inv cm p ln start m (stateV2 fr cm ms))
        (fun _ _ _ _ _ _ => False) (exitT i) :=
    SymTreeHoldsV2.ret_entry ⟨⟨.unit, rfl, rfl⟩, cI, trivial⟩ hCM rfl rfl rfl
      ⟨k, hk, ⟨hsk, hpre, hEnd⟩, rfl⟩
  have hTree : SymTreeHoldsV2 P (call cm p ln start) (Post cm p ln start)
      (fun _ fr ms => Inv cm p ln start m (stateV2 fr cm ms))
      (fun _ _ _ _ _ _ => False) (bodyT i) := by
    refine ⟨⟨cI, cR, ⟨_, rfl, hU⟩, cR, cL, cC, trivial⟩, _, eC, ?_, ?_⟩
    · intro hF
      exact hExit (.inl (Nat.le_of_not_lt fun hlt =>
        of_decide_eq_false hF ((int_ofNat_lt_iff _ _).mpr hlt)))
    · intro hT
      have hlt : k < ln.toNat := (int_ofNat_lt_iff _ _).mp (of_decide_eq_true hT)
      refine ⟨⟨cI, cR, cL, cC, trivial⟩, by rw [eC, hT], ?_⟩
      let ⟨aid, off, b, pr, hAt, hAddr, hOff, hRead⟩ := elem_ok hCM hR hlt
      have hAddr' : sliceElemAddrV2 base u8 p ln.toNat
          [.constantIndex (BitVec.ofNat 128 k).toNat
            ((BitVec.ofNat 128 k).toNat + 1) false] = .ok (u8, aid, off) := by
        rw [n_toNat hk]; exact hAddr
      have eP : (elemP i).evalFrom args base =
          some (.ptr ⟨some aid, UInt64.ofNat off, .isize⟩) := by
        change (match sliceElemAddrV2 base u8 p ln.toNat
            [.constantIndex (BitVec.ofNat 128 k).toNat
              ((BitVec.ofNat 128 k).toNat + 1) false] with
          | .ok (_, aid, offOut) =>
            if Nat.blt offOut (Nat.pow 2 64) then
              some (Val.ptr ⟨some aid, UInt64.ofNat offOut, .isize⟩)
            else none
          | .error _ => none) = _
        rw [hAddr']; dsimp only; rw [ite_bool_true (nat_blt_true hOff)]
      have eE : (elem i).evalFrom args base = some (byte b) := by
        rw [SymValV2.evalFrom_load, eP]
        change (match readMemPtrV2 base u8 ⟨some aid, UInt64.ofNat off, .isize⟩ with
          | .ok v => some v | .error _ => none) = _
        rw [hRead]
      have eB : (busy i).evalFrom args base =
          some (.bool (Int.ofNat b.toNat != Int.ofNat 0)) := by
        rw [SymValV2.evalFrom_binOp, eE]
        change (match evalBinOp .ne (byte b)
            (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩) with
          | .ok r => some r | .error _ => none) = _
        rw [ne_ev]
      have cE : checkValV2 (byte b) u8 = true :=
        checkVal_scalar_of_toNat_lt (w := .i8) (s := false)
          (by rw [byte_toNat]; exact byte_lt b)
      refine ⟨⟨⟨base, p, ln, _, aid, off, rfl, rfl, rfl, rfl, rfl, hAddr',
        nat_blt_true hOff⟩, ⟨base, _, _, rfl, eP, hRead⟩, ⟨_, eE, cE⟩,
        ⟨_, eB, rfl⟩, trivial⟩, _, eB, ?_, ?_⟩
      · intro hZ
        have hb : b.toNat = 0 := by
          cases e : b.toNat with
          | zero => rfl
          | succ x => rw [e] at hZ; cases hZ
        have : b = 0 := by
          cases b with
          | ofBitVec x => exact congrArg UInt8.ofBitVec (bitVec_eq_of_toNat_eq hb)
        exact hExit (.inr ⟨pr, by rw [hAt, this]⟩)
      · intro hN
        have hb : b.toNat ≠ 0 := by intro e; rw [e] at hN; cases hN
        have hk1 : k + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hlt hl
        have eS : (sum i).evalFrom args base =
            some (.tuple [n (k + 1), .bool false]) := by
          change (match evalBinOp .addWithOverflow (n k) (n 1) with
            | .ok r => some r | .error _ => none) = _
          rw [succ_ovf hk1]
        have eN : (next i).evalFrom args base = some (n (k + 1)) := by
          rw [SymValV2.evalFrom_projField, eS]; rfl
        have cS : ∃ v, (sum i).evalFrom args base = some v ∧
            checkValV2 v pairT = true := ⟨_, eS, by
              change (checkValV2 (n (k + 1)) isz && (true && true)) = true
              rw [n_ok hk1]; rfl⟩
        refine ⟨⟨cS, cS, trivial⟩, by rw [SymValV2.evalFrom_projField, eS]; rfl, ?_⟩
        refine ⟨⟨⟨_, eN, n_ok hk1⟩, ⟨.unit, rfl, rfl⟩, trivial⟩, base,
          frameV2 0 1 0 (lsAt (.slicePtr p ln)
            (.scalar ⟨.isize, false, start⟩) (k + 1) (some (n ln.toNat))), rfl, ?_, ?_⟩
        · dsimp only [SymFrameV2.concretizeFrom]
          rw [head_conc (l := some len) (v := some (n ln.toNat)) eN (congrArg some eL)]
        · refine ⟨k + 1, some (n ln.toNat), hk1, ?_, Nat.le_succ_of_le hsk, ?_, rfl⟩
          · exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left hlt (Nat.lt_succ_self k))
              (Nat.le_of_lt_succ hm)
          · intro j h1 h2
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with
            | inl h => exact hpre j h1 h
            | inr h => rw [h]; exact ⟨hlt, b, pr, hAt, hb⟩
  exact symExecFromCutStepV2_wpUntilOkV2 (p := P) (body := Captured.body_0)
    (q := call cm p ln start) (cuts := cuts)
    (stop := fun s' => Inv cm p ln start m s' ∨ False) hCM
    (fun _ _ _ h => ⟨0, wpUntilV2_stop (.inl h)⟩) (fun _ _ _ _ _ _ h => h.elim)
    rfl rfl (by cases l <;> rfl)
    (head_conc rfl (by cases l <;> rfl))
    (body_tree i (l.map .conc)) hTree

end

theorem verify : Expected.claim := by
  have main : ∀ cm p ln start,
      ValidEntryArgsV2 Captured.body_0 (call cm p ln start) →
      WellFormedV2 P (call cm p ln start) ∧
      SatisfiesPostV2 P (call cm p ln start) (Post cm p ln start) ∧
      ¬ DivergesV2 P (call cm p ln start) := by
    intro cm p ln start hV
    have hs : start.toNat < 2 ^ 64 := by
      let ⟨_, _, _, hA, _, hW⟩ := checkArgsMatchV2_slice_u8_isize_inv hV.2.1
      cases hA
      have e := eq_of_beq hW
      dsimp only at e
      rw [← e, toNat_truncateBits]
      exact Nat.mod_lt _ (by decide)
    have hn : n start.toNat = .scalar ⟨.isize, false, start⟩ :=
      congrArg (fun b => Val.scalar ⟨.isize, false, b⟩)
        (bitVec_eq_of_toNat_eq (n_toNat hs))
    let ⟨h1, h2, h3, _⟩ := runsV2_of_symCutLoop_countdown
      (p := Captured.program) (defId := 0) (body := Captured.body_0)
      (q := call cm p ln start) (cuts := cuts) (entryFuel := 10)
      (n0 := ln.toNat + 1) (Inv := Inv cm p ln start) (Exit := fun _ => False)
      (post := Post cm p ln start)
      (onCutBlock := fun _ fr ms => Inv cm p ln start (ln.toNat + 1) (stateV2 fr cm ms))
      (onCutCall := fun _ _ _ _ _ _ => False)
      rfl (by decide) hV rfl
      (fun k hk => match k, hk with
        | 0, _ => ⟨_, rfl⟩
        | 1, _ => ⟨_, rfl⟩
        | _ + 2, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))
            (Nat.not_lt_zero _))
      entry_tree (fun _ _ _ h => .inl h) (fun _ _ _ _ _ _ h => h.elim)
      ⟨⟨⟨_, rfl, by rw [← hn]; exact n_ok hs⟩, trivial⟩,
        entryMemoryWithCaller cm, frameV2 0 1 0 (lsAt _ _ start.toNat none), rfl,
        by dsimp only [SymFrameV2.concretizeFrom]
           rw [head_conc (i := .arg 1) (l := none) (k := start.toNat) (v := none)
             (congrArg some hn.symm) rfl],
        start.toNat, none, hs, Nat.lt_succ_of_le (Nat.sub_le _ _), Nat.le_refl _,
        fun j h1 h2 => absurd h2 (Nat.not_lt_of_le h1), rfl⟩
      (fun _ ⟨_, _, _, h, _⟩ => Nat.not_lt_zero _ h)
      (fun m s h => step hV m s h) (fun _ h => h.elim)
    exact ⟨h1, h2, h3⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro d body hF
    cases d with
    | succ _ => cases hF
    | zero =>
      have e : Captured.body_0 = body := Option.some.inj hF
      subst e
      refine ⟨hF, rfl, fun q hV _ => ?_⟩
      let ⟨args, cm⟩ := q
      let ⟨p, ln, start, hA, _, _⟩ := checkArgsMatchV2_slice_u8_isize_inv hV.2.1
      cases hA
      exact (main cm p ln start hV).1
  · intro cm p ln start _ hV
    exact (main cm p ln start hV).2

end Proof
