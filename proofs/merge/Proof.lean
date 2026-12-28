prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Expected
import Anneal.InitLemmas
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2Memory.RefValidCore
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirSymExec.V2 Spec

noncomputable abbrev T : TargetEndian := profileV2TargetEndian
abbrev rng : MirTy := Captured.ty_4
noncomputable abbrev P : Program := entryProgForBody Captured.program 0

/-! ## Words -/

theorem n_toNat {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 128 k).toNat = k :=
  toNat_bvOfNat_128 (Nat.lt_trans h (by decide))

theorem w_ok {k : Nat} (h : k < 2 ^ 64) : checkValV2 (word k) usize = true :=
  checkVal_scalar_of_toNat_lt (w := .isize) (s := false) (by rw [n_toNat h]; exact h)

theorem w_dec {k : Nat} (h : k < 2 ^ 64) :
    decodeScalar ⟨.isize, false, BitVec.ofNat 128 k⟩ = Int.ofNat k := by
  rw [decodeScalar_unsigned_of_lt (by rw [n_toNat h]; exact h), n_toNat h]

theorem lt_ev {i l : Nat} (hi : i < 2 ^ 64) (hl : l < 2 ^ 64) :
    evalBinOp .lt (word i) (word l) = .ok (.bool (decide (i < l))) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.1, w_dec hi, w_dec hl,
    decide_eq_decide.mpr (int_ofNat_lt_iff i l)]

theorem gt_ev {i l : Nat} (hi : i < 2 ^ 64) (hl : l < 2 ^ 64) :
    evalBinOp .gt (word i) (word l) = .ok (.bool (decide (l < i))) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.2.1, w_dec hi, w_dec hl,
    decide_eq_decide.mpr (int_ofNat_lt_iff l i)]

theorem init_len : ∀ {bs : List AllocByte} {raw}, initBytes? bs = some raw →
    raw.length = bs.length
  | [], _, h => by cases h; rfl
  | .uninit :: _, _, h => by cases h
  | .init _ _ :: bs, raw, h => by
    unfold initBytes? at h
    cases e : initBytes? bs with
    | none => rw [e] at h; cases h
    | some r => rw [e] at h; cases h; exact congrArg Nat.succ (init_len e)

/-- Eight bytes decode to a word or to nothing. -/
theorem dec_word {bs : List AllocByte} (hL : bs.length = 8) :
    decodeValV2 T usize bs = .ok none ∨
      ∃ n, n < 2 ^ 64 ∧ decodeValV2 T usize bs = .ok (some (word n)) := by
  change decodeVal T usize bs = _ ∨ ∃ n, _ ∧ decodeVal T usize bs = _
  unfold decodeVal
  dsimp only [layoutOfTy]
  rw [hL]
  cases e : initBytes? bs with
  | none => exact .inl rfl
  | some raw =>
    have hLt : natOfLeBytes raw < 2 ^ 64 := by
      have h := natOfLeBytes_lt raw
      rw [init_len e, hL] at h; exact h
    have hT : truncateBits .isize (BitVec.ofNat 128 (natOfLeBytes raw)) =
        BitVec.ofNat 128 (natOfLeBytes raw) := truncateBits_ofNat_of_lt .isize hLt
    refine .inr ⟨natOfLeBytes raw, hLt, ?_⟩
    change (match (if (truncateBits .isize (BitVec.ofNat 128 (natOfLeBytes raw)) !=
          BitVec.ofNat 128 (natOfLeBytes raw)) then
          Except.error FaultKind.unsupported
        else Except.ok (Val.scalar ⟨.isize, false, truncateBits .isize
          (BitVec.ofNat 128 (natOfLeBytes raw))⟩)) with
      | Except.ok v => Except.ok (some v)
      | Except.error k => Except.error k) = _
    rw [hT, ite_bool_false (bne_self_eq_false _)]

theorem dec_rng {bs : List AllocByte} (hL : bs.length = 16) {v}
    (h : decodeValV2 T rng bs = .ok (some v)) :
    ∃ s e, s < 2 ^ 64 ∧ e < 2 ^ 64 ∧
      decodeValV2 T usize ((bs.drop 0).take 8) = .ok (some (word s)) ∧
      decodeValV2 T usize ((bs.drop 8).take 8) = .ok (some (word e)) := by
  have l0 : ((bs.drop 0).take 8).length = 8 := by
    rw [List.length_take, List.length_drop, hL]; rfl
  have l8 : ((bs.drop 8).take 8).length = 8 := by
    rw [List.length_take, List.length_drop, hL]; rfl
  unfold decodeValV2 at h
  rw [show layoutOfTyV2 (.struct_ (StructLayout.mk 230322870 16 3 [0, 8])
    [usize, usize]) = some ⟨16, 3⟩ from rfl] at h
  dsimp only at h
  rw [hL] at h
  unfold decodeStructFieldsV2 at h
  unfold decodeStructFieldsV2 at h
  rw [show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl] at h
  dsimp only at h
  cases dec_word l0 with
  | inl a =>
    rw [a] at h
    cases dec_word l8 with
    | inl b => rw [b] at h; cases h
    | inr b => let ⟨_, _, b⟩ := b; rw [b] at h; cases h
  | inr a =>
    let ⟨s, hs, a⟩ := a
    cases dec_word l8 with
    | inl b => rw [a, b] at h; cases h
    | inr b => let ⟨e, he, b⟩ := b; exact ⟨s, e, hs, he, a, b⟩

/-! ## Ranges in memory -/

/-- `p` points to sixteen live, aligned bytes of allocation `a`. -/
def Obj (c : CallerMemory) (p : PtrVal) (aid : AllocId) (a : Allocation) : Prop :=
  p.allocId = some aid ∧ findAllocation aid c.allocations = some a ∧ a.live = true ∧
    p.offsetBytes.toNat + 16 ≤ a.bytes.length ∧ isAligned a p.offsetBytes.toNat 3 = true

section
variable {cm c : CallerMemory} {p q : PtrVal} {aid bid : AllocId} {a b : Allocation}
  {k j n : Nat}

theorem in_bounds (h : Obj c p aid a) (hk : k = 0 ∨ k = 8) :
    p.offsetBytes.toNat + k + 8 ≤ a.bytes.length := by
  refine Nat.le_trans ?_ h.2.2.2.1
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  cases hk with
  | inl h => subst h; decide
  | inr h => subst h; decide

theorem aligned (h : Obj c p aid a) (hk : k = 0 ∨ k = 8) :
    isAligned a (p.offsetBytes.toNat + k) 3 = true := by
  cases hk with
  | inl e => subst e; exact h.2.2.2.2
  | inr e =>
    subst e
    have h := h.2.2.2.2
    unfold isAligned at h ⊢
    rw [bool_and_left h]
    change Nat.beq ((p.offsetBytes.toNat + 8) % 8) 0 = true
    rw [Nat.add_mod_right]; exact bool_and_right h

theorem load_alloc {m m' : MemoryState} (h : m.allocations = m'.allocations) (ty pl) :
    loadIndirectV2 m ty pl = loadIndirectV2 m' ty pl := by
  unfold loadIndirectV2 readBytes
  rw [h]

theorem load_eq (h : Obj c p aid a) (hk : k = 0 ∨ k = 8) :
    loadIndirectV2 (entryMemoryWithCaller c) usize ⟨aid, p.offsetBytes.toNat + k⟩ =
      decodeValV2 T usize ((a.bytes.drop (p.offsetBytes.toNat + k)).take 8) := by
  unfold loadIndirectV2
  rw [show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [readBytes_ok_of_alloc (m := entryMemoryWithCaller c)
    (place := ⟨aid, p.offsetBytes.toNat + k⟩) h.2.1 h.2.2.1
    (nat_ble_true (in_bounds h hk)) (aligned h hk)]

theorem sub_bytes (l : List AllocByte) (o : Nat) (hk : k = 0 ∨ k = 8) :
    (((l.drop o).take 16).drop k).take 8 = (l.drop (o + k)).take 8 := by
  rw [V2Memory.Internal.list_take_drop, V2Memory.Internal.list_drop_drop,
    V2Memory.Internal.list_take_take_le]
  cases hk with
  | inl h => subst h; decide
  | inr h => subst h; decide

/-- A valid reference to a `FileRange` points to an initialized range. -/
theorem of_ref {rm : Mutability}
    (h : refValidInMem (entryMemoryWithCaller c) rm rng (.ptr p) = .ok ()) :
    ∃ aid a s e, Obj c p aid a ∧ (rm = .mut → a.mutability = .mut) ∧ Range c p s e := by
  rw [V2Memory.Internal.refValidInMem_ptr_eq _ rm rng p (by cases rm <;> rfl)] at h
  unfold V2Memory.Internal.refPtrBody at h
  rw [show layoutOfTyV2 rng = some ⟨16, 3⟩ from rfl] at h
  dsimp only at h
  cases hA : p.allocId with
  | none =>
    rw [hA] at h; dsimp only at h
    rw [show (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 16) = true by
      cases Nat.beq p.offsetBytes.toNat 0 <;> rfl] at h
    cases h
  | some aid =>
    rw [hA] at h; dsimp only at h
    cases hF : findAllocation aid (entryMemoryWithCaller c).allocations with
    | none => rw [hF] at h; cases h
    | some a =>
      rw [hF] at h; dsimp only at h
      cases hL : a.live with
      | false => rw [hL] at h; cases h
      | true =>
      cases hB : isInBounds a p.offsetBytes.toNat 16 with
      | false => rw [hL, hB] at h; cases h
      | true =>
      cases hAl : isAligned a p.offsetBytes.toNat 3 with
      | false => rw [hL, hB, hAl] at h; cases h
      | true =>
      cases hM : (Mutability.beq rm .mut && Nat.blt 0 16 &&
          !Mutability.beq a.mutability .mut) with
      | true => rw [hL, hB, hAl, hM] at h; cases h
      | false =>
        rw [hL, hB, hAl, hM] at h
        have hB' : p.offsetBytes.toNat + 16 ≤ a.bytes.length := Nat.le_of_ble_eq_true hB
        have hLen : ((a.bytes.drop p.offsetBytes.toNat).take 16).length = 16 := by
          rw [List.length_take, List.length_drop]
          exact Nat.min_eq_left (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hB'))
        have hO : Obj c p aid a := ⟨hA, hF, hL, hB', hAl⟩
        change (match decodeValV2 T rng ((a.bytes.drop p.offsetBytes.toNat).take 16) with
          | .ok (some d) => recOwnedValidFromV2 (entryMemoryWithCaller c)
              (Mutability.beq rm .mut) [aid] rng d
          | .ok none => .error .undefined
          | .error k => .error k) = _ at h
        cases hD : decodeValV2 T rng ((a.bytes.drop p.offsetBytes.toNat).take 16) with
        | error _ => rw [hD] at h; cases h
        | ok o =>
          cases o with
          | none => rw [hD] at h; cases h
          | some v =>
            let ⟨s, e, hs, he, h0, h8⟩ := dec_rng hLen hD
            rw [sub_bytes _ _ (.inl rfl), ← load_eq hO (.inl rfl)] at h0
            rw [sub_bytes _ _ (.inr rfl), ← load_eq hO (.inr rfl)] at h8
            refine ⟨aid, a, s, e, hO, fun hr => ?_, ⟨hs, aid, hA, h0⟩, ⟨he, aid, hA, h8⟩⟩
            subst hr
            cases hm : a.mutability with
            | «mut» => rfl
            | shared => rw [hm] at hM; cases hM

/-! ## Writing a field -/

/-- The memory of the running function when the caller's memory is `c`. -/
noncomputable abbrev M (cm c : CallerMemory) : MemoryState :=
  { entryMemoryWithCaller cm with allocations := c.allocations }

noncomputable abbrev upd (a : Allocation) (o n : Nat) : Allocation :=
  { a with bytes := a.bytes.take o ++ wordBytes n ++ a.bytes.drop (o + 8) }

theorem find_id : ∀ {xs : List Allocation} {i : AllocId} {a : Allocation},
    findAllocation i xs = some a → a.allocId = i
  | [], _, _, h => by cases h
  | x :: xs, i, a, h => by
    unfold findAllocation at h
    cases e : Nat.beq x.allocId i with
    | true => rw [e] at h; cases h; exact nat_eq_of_beq e
    | false => rw [e] at h; exact find_id h

theorem set_eq (h : Obj c p aid a) :
    setField c p k n =
      ⟨replaceAllocation (upd a (p.offsetBytes.toNat + k) n) c.allocations⟩ := by
  unfold setField
  rw [h.1]; dsimp only; rw [h.2.1]

theorem enc (hn : n < 2 ^ 64) :
    encodeValV2 T usize (word n) = .ok (wordBytes n) := by
  change (if !checkValV2 (word n) usize then Except.error FaultKind.unsupported
    else encodeVal T usize (word n)) = _
  rw [w_ok hn]
  unfold encodeVal
  rw [show checkVal (word n) usize = true from w_ok hn]
  change Except.ok ((encodeUInt .little 8 (BitVec.ofNat 128 n).toNat).map
    fun b => AllocByte.init b none) = _
  rw [n_toNat hn]; rfl

theorem store_ok (h : Obj c p aid a) (hM : a.mutability = .mut) (hk : k = 0 ∨ k = 8)
    (hn : n < 2 ^ 64) :
    storeIndirectV2 (M cm c) usize ⟨aid, p.offsetBytes.toNat + k⟩ (word n) =
      .ok (M cm (setField c p k n)) := by
  unfold storeIndirectV2
  rw [show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [enc hn]
  dsimp only
  rw [writeBytes_nonempty_ok_of_alloc (m := M cm c)
    (place := ⟨aid, p.offsetBytes.toNat + k⟩) (bytes := wordBytes n) rfl h.2.1 h.2.2.1 hM
    (nat_ble_true (in_bounds h hk)) (aligned h hk), set_eq h]
  rfl

theorem upd_len {o : Nat} (h : o + 8 ≤ a.bytes.length) :
    (upd a o n).bytes.length = a.bytes.length :=
  listSplice_length (bs := wordBytes n) h

theorem obj_set (h : Obj c p aid a) (hk : k = 0 ∨ k = 8) (hQ : Obj c q bid b) :
    ∃ b', Obj (setField c p k n) q bid b' ∧ b'.mutability = b.mutability := by
  have hI := find_id h.2.1
  rw [set_eq h]
  by_cases e : aid = bid
  · subst e
    cases Option.some.inj (h.2.1.symm.trans hQ.2.1)
    refine ⟨upd a (p.offsetBytes.toNat + k) n, ⟨hQ.1, ?_, hQ.2.2.1, ?_, hQ.2.2.2.2⟩, rfl⟩
    · have := findAllocation_replaceAllocation_same c.allocations a
        (upd a (p.offsetBytes.toNat + k) n) (by dsimp only; rw [hI]; exact h.2.1)
      dsimp only at this ⊢
      rw [hI] at this; exact this
    · rw [upd_len (in_bounds h hk)]; exact hQ.2.2.2.1
  · refine ⟨b, ⟨hQ.1, ?_, hQ.2.2⟩, rfl⟩
    dsimp only
    rw [findAllocation_replaceAllocation_ne _ _ (by dsimp only; rw [hI]; exact e)]
    exact hQ.2.1

theorem field_same (h : Obj c p aid a) (hM : a.mutability = .mut) (hk : k = 0 ∨ k = 8)
    (hn : n < 2 ^ 64) : Field (setField c p k n) p k n := by
  refine ⟨hn, aid, h.1, ?_⟩
  let ⟨bs, e, hL, hD⟩ := decodeValV2_encodeValV2_int (w := .isize) (s := false) (w_ok hn)
  rw [load_alloc (m := entryMemoryWithCaller (setField c p k n))
      (m' := M c (setField c p k n)) rfl,
    loadIndirectV2_storeIndirectV2_same (lay := ⟨8, 3⟩) rfl e hL (store_ok h hM hk hn)]
  exact hD

theorem field_other (h : Obj c p aid a) (hM : a.mutability = .mut) (hk : k = 0 ∨ k = 8)
    (hn : n < 2 ^ 64) {v : Nat} (hF : Field c q j v)
    (hD : p.allocId ≠ q.allocId ∨
      p.offsetBytes.toNat + k + 8 ≤ q.offsetBytes.toNat + j ∨
      q.offsetBytes.toNat + j + 8 ≤ p.offsetBytes.toNat + k) :
    Field (setField c p k n) q j v := by
  let ⟨hv, bid, hB, hL⟩ := hF
  refine ⟨hv, bid, hB, ?_⟩
  rw [load_alloc (m := entryMemoryWithCaller (setField c p k n))
      (m' := M c (setField c p k n)) rfl,
    loadIndirectV2_storeIndirectV2_disjoint (rLay := ⟨8, 3⟩) rfl (enc hn) ?_
      (store_ok h hM hk hn)]
  · exact hL
  · cases hD with
    | inl hD => exact .inl fun e => hD (by rw [h.1, hB]; exact congrArg some e)
    | inr hD => exact .inr hD

theorem valid_replace {a a' : Allocation} (hL : a'.bytes.length = a.bytes.length)
    (hA : a'.alignLog2 = a.alignLog2) (hI : a'.allocId = a.allocId) :
    ∀ (xs : List Allocation) (seen : List AllocId),
      findAllocation a'.allocId xs = some a →
      allocIdsValid seen (replaceAllocation a' xs) = allocIdsValid seen xs ∧
      allocIdsOf (replaceAllocation a' xs) = allocIdsOf xs
  | [], _, h => by cases h
  | x :: xs, seen, h => by
    unfold findAllocation at h
    cases e : Nat.beq x.allocId a'.allocId with
    | true =>
      rw [e] at h; cases h
      rw [replaceAllocation_cons_eq e]
      constructor
      · unfold allocIdsValid; rw [hL, hA, hI]
      · change a'.allocId :: _ = a.allocId :: _; rw [hI]
    | false =>
      rw [e] at h
      rw [replaceAllocation_cons_ne e]
      constructor
      · conv => lhs; unfold allocIdsValid
        conv => rhs; unfold allocIdsValid
        rw [(valid_replace hL hA hI xs _ h).1]
      · exact congrArg (x.allocId :: ·) (valid_replace hL hA hI xs seen h).2

theorem extract_ids {m : MemoryState} : ∀ (xs ys : List Allocation),
    allocIdsOf xs = allocIdsOf ys →
    (∀ y ∈ ys, findAllocation y.allocId m.allocations = some y) →
    extractCallerAllocations m xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, h, hF => by
    have h1 : x.allocId = y.allocId := (List.cons.inj h).1
    change (findAllocation x.allocId m.allocations).getD x ::
      extractCallerAllocations m xs = _
    rw [h1, hF y (.head _), extract_ids xs ys (List.cons.inj h).2
      fun z hz => hF z (.tail _ hz)]
    rfl

end

/-- What holds of the caller's memory `c` at every point of the run. -/
structure Good (cm c : CallerMemory) (p q : PtrVal) (s1 e1 s2 e2 : Nat) : Prop where
  valid : validCallerMemory c = true
  ids : allocIdsOf c.allocations = allocIdsOf cm.allocations
  self : ∃ aid a, Obj c p aid a ∧ a.mutability = .mut
  other : ∃ aid a, Obj c q aid a
  fself : Range c p s1 e1
  fother : Range c q s2 e2
  disj : p.allocId ≠ q.allocId ∨ p.offsetBytes.toNat + 16 ≤ q.offsetBytes.toNat ∨
    q.offsetBytes.toNat + 16 ≤ p.offsetBytes.toNat

section
variable {cm c : CallerMemory} {p q : PtrVal} {s1 e1 s2 e2 : Nat}

theorem Good.extract (G : Good cm c p q s1 e1 s2 e2) :
    extractCallerMemory cm (M cm c) = c := by
  unfold extractCallerMemory
  rw [extract_ids cm.allocations c.allocations G.ids.symm]
  exact findAllocation_in_allocIdsValid [] c.allocations [] (fun _ h => by cases h)
    (fun _ h => by cases h) G.valid

theorem Good.scope (G : Good cm c p q s1 e1 s2 e2) : memInCallerScope cm (M cm c) :=
  fun a ha => by rw [← G.ids]; exact mem_allocIdsOf ha

theorem Good.set (G : Good cm c p q s1 e1 s2 e2) {k n : Nat} (hk : k = 0 ∨ k = 8)
    (hn : n < 2 ^ 64) {s1' e1' : Nat} (hR : Range (setField c p k n) p s1' e1') :
    Good cm (setField c p k n) p q s1' e1' s2 e2 := by
  let ⟨aid, a, hO, hM⟩ := G.self
  let ⟨bid, b, hQ⟩ := G.other
  let ⟨a', hO', hM'⟩ := obj_set (n := n) hO hk hO
  let ⟨b', hQ', _⟩ := obj_set (n := n) hO hk hQ
  have hV := valid_replace (a := a) (a' := upd a (p.offsetBytes.toNat + k) n)
    (upd_len (in_bounds hO hk)) rfl rfl c.allocations []
    (by dsimp only; rw [find_id hO.2.1]; exact hO.2.1)
  have far : ∀ j, (j = 0 ∨ j = 8) → p.allocId ≠ q.allocId ∨
      p.offsetBytes.toNat + k + 8 ≤ q.offsetBytes.toNat + j ∨
      q.offsetBytes.toNat + j + 8 ≤ p.offsetBytes.toNat + k := by
    intro j hj
    have b8 : ∀ i, (i = 0 ∨ i = 8) → i + 8 ≤ 16 := fun i h => by
      cases h with
      | inl h => subst h; decide
      | inr h => subst h; decide
    cases G.disj with
    | inl h => exact .inl h
    | inr h =>
      cases h with
      | inl h =>
        exact .inr (.inl (Nat.le_trans (by
          rw [Nat.add_assoc]; exact Nat.add_le_add_left (b8 k hk) _)
          (Nat.le_trans h (Nat.le_add_right _ _))))
      | inr h =>
        exact .inr (.inr (Nat.le_trans (by
          rw [Nat.add_assoc]; exact Nat.add_le_add_left (b8 j hj) _)
          (Nat.le_trans h (Nat.le_add_right _ _))))
  exact {
    valid := by rw [set_eq hO]; exact hV.1.trans G.valid
    ids := by rw [set_eq hO]; exact hV.2.trans G.ids
    self := ⟨aid, a', hO', hM'.trans hM⟩
    other := ⟨bid, b', hQ'⟩
    fself := hR
    fother := ⟨field_other hO hM hk hn G.fother.1 (far 0 (.inl rfl)),
      field_other hO hM hk hn G.fother.2 (far 8 (.inr rfl))⟩
    disj := G.disj }

theorem Good.set0 (G : Good cm c p q s1 e1 s2 e2) {n : Nat} (hn : n < 2 ^ 64) :
    Good cm (setField c p 0 n) p q n e1 s2 e2 :=
  let ⟨_, _, hO, hM⟩ := G.self
  G.set (.inl rfl) hn ⟨field_same hO hM (.inl rfl) hn,
    field_other hO hM (.inl rfl) hn G.fself.2 (.inr (.inl (Nat.le_refl _)))⟩

theorem Good.set8 (G : Good cm c p q s1 e1 s2 e2) {n : Nat} (hn : n < 2 ^ 64) :
    Good cm (setField c p 8 n) p q s1 n s2 e2 :=
  let ⟨_, _, hO, hM⟩ := G.self
  G.set (.inr rfl) hn ⟨field_other hO hM (.inr rfl) hn G.fself.1
    (.inr (.inr (Nat.le_refl _))), field_same hO hM (.inr rfl) hn⟩

end

/-! ## Steps that access memory -/

noncomputable abbrev st (cm c : CallerMemory) (b i : Nat) (l : List LocalSlot) : State :=
  stateV2 (frameV2 0 b i l) cm (M cm c)

abbrev fld (x j : Nat) : Place := ⟨x, [.deref, .field j usize]⟩

/-- `_t = copy (*_x).j`. -/
theorem rd {cm c : CallerMemory} {r : PtrVal} {b i t x j k n : Nat} {rm : Mutability}
    {bb : BasicBlock} {l l2 : List LocalSlot}
    (hO : ∃ aid a, Obj c r aid a) (hV : validCallerMemory c = true) (hF : Field c r k n)
    (hBB : Trusted.MirSemantics.getElem? Captured.body_0.basicBlocks b = some bb)
    (hS : Trusted.MirSemantics.getElem? bb.statements i =
      some (.assign ⟨t, []⟩ (.use (.copy (fld x j)))))
    (hX : Trusted.MirSemantics.getElem? Captured.body_0.locals x = some (.ref rm rng))
    (hL : Trusted.MirSemantics.getElem? l x = some (.immediate (some (.ptr r))))
    (hP : projectMemoryLayoutV2 rng [.field j usize] = .ok (usize, k))
    (hk : k = 0 ∨ k = 8)
    (hU : underAlignedPlaceAlignV2 (.rawPtr .shared rng) [.deref, .field j usize] = none)
    (hT : placeStaticTyV2 Captured.body_0.locals ⟨t, []⟩ = some usize)
    (hOld : Trusted.MirSemantics.getElem? l t = some (.immediate none))
    (hSet : Trusted.MirSemantics.setElem? l t (.immediate (some (word n))) = some l2) :
    evalStepV2 P (st cm c b i l) = .step (st cm c b (i + 1) l2) := by
  refine evalStepV2_assign_local (body := Captured.body_0) (v := word n) (l1 := l)
    (m1 := M cm c) rfl hBB hS hT ?_ (writePlaceDestV2_immediate_ok (w_ok hF.1) hOld hSet)
  let ⟨aid, a, hO⟩ := hO
  let ⟨_, bid, hB, hLd⟩ := hF
  cases Option.some.inj (hO.1.symm.trans hB)
  have hLt : r.offsetBytes.toNat + k < Nat.pow 2 64 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_right _ 8) (in_bounds hO hk))
    (entryMemoryWithCaller_bytes_lt c hV hO.2.1)
  have h : readPlaceV2 Captured.body_0.locals l (M cm c) false (fld x j) =
      .ok (usize, some (word n), l, M cm c) := by
    unfold readPlaceV2
    dsimp only
    rw [hX, hL]
    change readDerefProjectedV2 l (M cm c) true rng (.immediate (some (.ptr r)))
      [.field j usize] = _
    unfold readDerefProjectedV2
    rw [show isUnsizedTy rng = false from rfl, show layoutOfTyV2 rng = some ⟨16, 3⟩ from rfl]
    dsimp only
    rw [hP]
    dsimp only
    rw [show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl, hO.1]
    dsimp only
    rw [show findAllocation aid (M cm c).allocations = some a from hO.2.1]
    dsimp only
    rw [hO.2.2.2.2, hO.2.2.1, show isInBounds a r.offsetBytes.toNat 16 = true from
      nat_ble_true hO.2.2.2.1, nat_blt_true hLt]
    unfold loadPlaceLeafAtV2
    rw [hU]
    dsimp only
    rw [load_alloc (m := M cm c) (m' := entryMemoryWithCaller c) rfl, hLd]
    rfl
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [h]
  rfl

/-- `(*_1).j = move _t`. -/
theorem wr {cm c : CallerMemory} {r : PtrVal} {b i t j k n : Nat}
    {bb : BasicBlock} {l l2 : List LocalSlot}
    (hO : ∃ aid a, Obj c r aid a ∧ a.mutability = .mut) (hn : n < 2 ^ 64)
    (hk : k = 0 ∨ k = 8)
    (hBB : Trusted.MirSemantics.getElem? Captured.body_0.basicBlocks b = some bb)
    (hS : Trusted.MirSemantics.getElem? bb.statements i =
      some (.assign (fld 1 j) (.use (.move ⟨t, []⟩))))
    (hT : placeStaticTyV2 Captured.body_0.locals (fld 1 j) = some usize)
    (hD : resolvePlaceDestV2 Captured.body_0.locals l (M cm c) (fld 1 j) usize =
      .ok (.derefProjected rng ⟨16, 3⟩ usize k r))
    (hR : evalRvalueV2 Captured.body_0.locals l (M cm c) usize (.use (.move ⟨t, []⟩))
      Captured.body_0.vtables = .ok (word n, l2, M cm c)) :
    evalStepV2 P (st cm c b i l) = .step (st cm (setField c r k n) b (i + 1) l2) := by
  let ⟨aid, a, hO, hM⟩ := hO
  have hW : writePlaceDestV2 l2 (M cm c) (.derefProjected rng ⟨16, 3⟩ usize k r) usize
      (word n) = .ok (l2, M cm (setField c r k n)) := by
    unfold writePlaceDestV2
    rw [w_ok hn]
    dsimp only
    rw [hO.1]
    dsimp only
    rw [show findAllocation aid (M cm c).allocations = some a from hO.2.1]
    dsimp only
    rw [hO.2.2.2.2, hO.2.2.1, show isInBounds a r.offsetBytes.toNat 16 = true from
      nat_ble_true hO.2.2.2.1, store_ok hO hM hk hn]
    rfl
  rw [evalStepV2_stmt (body := Captured.body_0) rfl hBB hS]
  unfold evalStatementV2
  dsimp only
  rw [hT]
  dsimp only
  rw [hD]
  dsimp only
  rw [hR]
  dsimp only
  rw [show checkAssignCopyHazardV2 Captured.body_0.locals l (M cm c)
    (.derefProjected rng ⟨16, 3⟩ usize k r) usize (.use (.move ⟨t, []⟩)) = .ok () from rfl]
  dsimp only
  rw [hW]

/-! ## The run -/

theorem weaken {Q Q' : TerminalOut → Prop} {s : State} (hI : ∀ o, Q o → Q' o)
    (hR : RunsV2 P Q s) : RunsV2 P Q' s := by
  let ⟨fuel, h⟩ := hR
  refine ⟨fuel, ?_⟩
  clear hR
  induction fuel generalizing s with
  | zero => exact h
  | succ f ih =>
    change (match evalStepV2 P s with
      | .step s' => execOutcomeStateV2 P Q (fun _ => False) f s'
      | .done o => Q o
      | .fault _ => False) at h
    change (match evalStepV2 P s with
      | .step s' => execOutcomeStateV2 P Q' (fun _ => False) f s'
      | .done o => Q' o
      | .fault _ => False)
    cases e : evalStepV2 P s with
    | step t => rw [e] at h; exact ih h
    | done o => rw [e] at h; exact hI o h
    | fault _ => rw [e] at h; exact h

abbrev N : LocalSlot := .immediate none
abbrev S (v : Val) : LocalSlot := .immediate (some v)
abbrev B (b : Bool) : LocalSlot := S (.bool b)
abbrev D : LocalSlot := .dead
noncomputable abbrev U : LocalSlot := liveUninitSlot .unit

/-- Locals before the overlap test is decided. -/
noncomputable abbrev lA (p q : PtrVal) (x3 x4 x5 x6 x7 x8 x9 : LocalSlot) : List LocalSlot :=
  [N, S (.ptr p), S (.ptr q), x3, x4, x5, x6, x7, x8, x9, liveUninitSlot .never,
    D, D, D, D, D, D, D, D, D, D, D, D, D, D, D]

/-- Locals after that. -/
noncomputable abbrev lB (p q : PtrVal) (x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
    x25 : LocalSlot) : List LocalSlot :=
  [N, S (.ptr p), S (.ptr q), D, D, D, D, D, D, D, liveUninitSlot .never,
    D, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25]

/-- `k` steps that do not depend on unknown values. -/
noncomputable def runN : Nat → State → Option State
  | 0, s => some s
  | k + 1, s =>
    match evalStepV2 P s with
    | .step s' => runN k s'
    | _ => none

theorem nx {Q : TerminalOut → Prop} : ∀ (k : Nat) {s : State} (s' : State),
    runN k s = some s' → RunsV2 P Q s' → RunsV2 P Q s
  | 0, _, _, h, hR => by cases h; exact hR
  | k + 1, s, s', h, hR => by
    unfold runN at h
    cases e : evalStepV2 P s with
    | step t => rw [e] at h; exact runsV2_step e (nx k s' h hR)
    | done _ => rw [e] at h; cases h
    | fault _ => rw [e] at h; cases h

/-- `_t = _x < _y` and `_t = _x > _y`. -/
theorem cmp {cm c : CallerMemory} {b i t x y m n : Nat} {r : Bool} {op : BinOp}
    {bb : BasicBlock} {l l1 l2 : List LocalSlot}
    (hE : evalBinOp op (word m) (word n) = .ok (.bool r))
    (hBB : Trusted.MirSemantics.getElem? Captured.body_0.basicBlocks b = some bb)
    (hS : Trusted.MirSemantics.getElem? bb.statements i =
      some (.assign ⟨t, []⟩ (.binaryOp op (.move ⟨x, []⟩) (.move ⟨y, []⟩))))
    (hT : placeStaticTyV2 Captured.body_0.locals ⟨t, []⟩ = some .bool)
    (hR : evalRvalueV2 Captured.body_0.locals l (M cm c) .bool
      (.binaryOp op (.move ⟨x, []⟩) (.move ⟨y, []⟩)) Captured.body_0.vtables =
      match evalBinOp op (word m) (word n) with
      | .ok v => .ok (v, l1, M cm c)
      | .error k => .error k)
    (hOld : Trusted.MirSemantics.getElem? l1 t = some N)
    (hSet : Trusted.MirSemantics.setElem? l1 t (B r) = some l2) :
    evalStepV2 P (st cm c b i l) = .step (st cm c b (i + 1) l2) :=
  evalStepV2_assign_local (body := Captured.body_0) (v := .bool r) rfl hBB hS hT
    (by rw [hR, hE]) (writePlaceDestV2_immediate_ok rfl hOld hSet) rfl

section
variable {cm c : CallerMemory} {p q : PtrVal} {s1 e1 s2 e2 : Nat}

abbrev Is (v : Val) (c : CallerMemory) (o : TerminalOut) : Prop := o = .returned ⟨v, c⟩

theorem ret {v : Val} {l : List LocalSlot} (G : Good cm c p q s1 e1 s2 e2)
    (hL : Trusted.MirSemantics.getElem? l 0 = some (S v))
    (hV : refsValidInMem (M cm c) Captured.ty_3 v = true)
    (hD : spansPairwiseDisjoint (valueAccessSpans (M cm c) Captured.ty_3 v) = true) :
    RunsV2 P (Is v c) (st cm c 12 0 l) :=
  runsV2_done (evalStepV2_return_callerScope (body := Captured.body_0) G.scope
    rfl rfl rfl rfl rfl rfl rfl hL hV hD) (by rw [G.extract])

/-- Blocks 11 and 12. -/
theorem run11 {i : Nat} (hi : i = 0 ∨ i = 1) (G : Good cm c p q s1 e1 s2 e2) :
    RunsV2 P (Is (ok i) c) (st cm c 11 0
      (lB p q (S (change i)) D D D D D D (S .unit) N D D D D D)) := by
  cases hi with
  | inl h =>
    subst h
    exact nx 8 (st cm c 12 0 (S (ok 0) :: (lB p q D D D D D D D D D D D D D D).tail)) rfl
      (ret G rfl rfl rfl)
  | inr h =>
    subst h
    exact nx 8 (st cm c 12 0 (S (ok 1) :: (lB p q D D D D D D D D D D D D D D).tail)) rfl
      (ret G rfl rfl rfl)

/-- From block 8 on: the test and update of `end`. -/
theorem run8 {i : Nat} (hi : i = 0 ∨ i = 1) (G : Good cm c p q s1 e1 s2 e2) :
    RunsV2 P (Is (ok (if e1 < e2 then 1 else i)) (if e1 < e2 then setField c p 8 e2 else c))
      (st cm c 8 0 (lB p q (S (change i)) (S .unit) N D D D D D D D D D D D)) := by
  have o1 : ∃ aid a, Obj c p aid a := let ⟨x, y, h, _⟩ := G.self; ⟨x, y, h⟩
  refine nx 5 (st cm c 8 5 (lB p q (S (change i)) D D D D D D U N N D D D D)) rfl ?_
  refine runsV2_step (rd (l2 := lB p q (S (change i)) D D D D D D U N (S (word e2)) D D D D)
    (x := 2) (j := 1) G.other G.valid G.fother.2
    rfl rfl rfl rfl rfl (.inr rfl) rfl rfl rfl rfl) ?_
  refine nx 1 (st cm c 8 7
    (lB p q (S (change i)) D D D D D D U N (S (word e2)) N D D D)) rfl ?_
  refine runsV2_step (rd
    (l2 := lB p q (S (change i)) D D D D D D U N (S (word e2)) (S (word e1)) D D D)
    (x := 1) (j := 1) o1 G.valid G.fself.2
    rfl rfl rfl rfl rfl (.inr rfl) rfl rfl rfl rfl) ?_
  refine runsV2_step (cmp (l1 := lB p q (S (change i)) D D D D D D U N N N D D D)
    (l2 := lB p q (S (change i)) D D D D D D U (B (decide (e1 < e2))) N N D D D)
    (gt_ev G.fother.2.1 G.fself.2.1) rfl rfl rfl rfl rfl rfl) ?_
  by_cases h : e1 < e2
  · rw [ite_eq_left h, ite_eq_left h, show decide (e1 < e2) = true from decide_eq_true h]
    have G' := G.set8 G.fother.2.1
    refine nx 4 (st cm c 9 3 (lB p q (S (change i)) D D D D D D U N D D N D D)) rfl ?_
    refine runsV2_step (rd
      (l2 := lB p q (S (change i)) D D D D D D U N D D (S (word e2)) D D)
      (x := 2) (j := 1) G.other G.valid G.fother.2
      rfl rfl rfl rfl rfl (.inr rfl) rfl rfl rfl rfl) ?_
    refine runsV2_step (wr (l2 := lB p q (S (change i)) D D D D D D U N D D N D D)
      G.self G.fother.2.1 (.inr rfl) rfl rfl rfl rfl rfl) ?_
    refine nx 7 (st cm _ 11 0 (lB p q (S (change 1)) D D D D D D (S .unit) N D D D D D)) ?_
      (run11 (.inr rfl) G')
    cases hi with
    | inl h => subst h; rfl
    | inr h => subst h; rfl
  · rw [ite_eq_right h, ite_eq_right h, show decide (e1 < e2) = false from decide_eq_false h]
    exact nx 5 (st cm c 11 0 (lB p q (S (change i)) D D D D D D (S .unit) N D D D D D)) rfl
      (run11 hi G)

/-- From block 5 on: the ranges overlap or touch. -/
theorem run5 (G : Good cm c p q s1 e1 s2 e2) :
    RunsV2 P (Is (ok (if e1 < e2 then 1 else if s2 < s1 then 1 else 0))
        (merged c p s1 e1 s2 e2))
      (st cm c 5 0 (lA p q U N D D N N N)) := by
  have o1 : ∃ aid a, Obj c p aid a := let ⟨x, y, h, _⟩ := G.self; ⟨x, y, h⟩
  unfold merged
  refine nx 11 (st cm c 5 11 (lB p q (S (change 0)) U N N D D D D D D D D D D)) rfl ?_
  refine runsV2_step (rd (l2 := lB p q (S (change 0)) U N (S (word s2)) D D D D D D D D D D)
    (x := 2) (j := 0) G.other G.valid G.fother.1
    rfl rfl rfl rfl rfl (.inl rfl) rfl rfl rfl rfl) ?_
  refine nx 1 (st cm c 5 13
    (lB p q (S (change 0)) U N (S (word s2)) N D D D D D D D D D)) rfl ?_
  refine runsV2_step (rd
    (l2 := lB p q (S (change 0)) U N (S (word s2)) (S (word s1)) D D D D D D D D D)
    (x := 1) (j := 0) o1 G.valid G.fself.1
    rfl rfl rfl rfl rfl (.inl rfl) rfl rfl rfl rfl) ?_
  refine runsV2_step (cmp (l1 := lB p q (S (change 0)) U N N N D D D D D D D D D)
    (l2 := lB p q (S (change 0)) U (B (decide (s2 < s1))) N N D D D D D D D D D)
    (lt_ev G.fother.1.1 G.fself.1.1) rfl rfl rfl rfl rfl rfl) ?_
  by_cases h : s2 < s1
  · rw [ite_eq_left h, ite_eq_left h, show decide (s2 < s1) = true from decide_eq_true h]
    refine nx 4 (st cm c 6 3 (lB p q (S (change 0)) U N D D N D D D D D D D D)) rfl ?_
    refine runsV2_step (rd
      (l2 := lB p q (S (change 0)) U N D D (S (word s2)) D D D D D D D D)
      (x := 2) (j := 0) G.other G.valid G.fother.1
      rfl rfl rfl rfl rfl (.inl rfl) rfl rfl rfl rfl) ?_
    refine runsV2_step (wr (l2 := lB p q (S (change 0)) U N D D N D D D D D D D D)
      G.self G.fother.1.1 (.inl rfl) rfl rfl rfl rfl rfl) ?_
    exact nx 7 (st cm _ 8 0 (lB p q (S (change 1)) (S .unit) N D D D D D D D D D D D)) rfl
      (run8 (.inr rfl) (G.set0 G.fother.1.1))
  · rw [ite_eq_right h, ite_eq_right h, show decide (s2 < s1) = false from decide_eq_false h]
    exact nx 5 (st cm c 8 0 (lB p q (S (change 0)) (S .unit) N D D D D D D D D D D D)) rfl
      (run8 (.inl rfl) G)

/-- The result `Err(())`. -/
theorem runE (G : Good cm c p q s1 e1 s2 e2) :
    RunsV2 P (Is err c) (st cm c 12 0 (S err :: (lA p q D D D D D D D).tail)) :=
  ret G rfl rfl rfl

theorem run0 (G : Good cm c p q s1 e1 s2 e2) :
    RunsV2 P (Post c p q s1 e1 s2 e2) (st cm c 0 0 (lA p q D D D D D D D)) := by
  have o1 : ∃ aid a, Obj c p aid a := let ⟨x, y, h, _⟩ := G.self; ⟨x, y, h⟩
  have hErr (h : e1 < s2 ∨ e2 < s1) : ∀ o, Is err c o → Post c p q s1 e1 s2 e2 o :=
    fun o ho => ⟨fun _ => ho, fun hn => absurd h hn⟩
  refine nx 3 (st cm c 0 3 (lA p q U N N D D D D)) rfl ?_
  refine runsV2_step (rd (l2 := lA p q U N (S (word e1)) D D D D)
    (x := 1) (j := 1) o1 G.valid G.fself.2
    rfl rfl rfl rfl rfl (.inr rfl) rfl rfl rfl rfl) ?_
  refine nx 1 (st cm c 0 5 (lA p q U N (S (word e1)) N D D D)) rfl ?_
  refine runsV2_step (rd (l2 := lA p q U N (S (word e1)) (S (word s2)) D D D)
    (x := 2) (j := 0) G.other G.valid G.fother.1
    rfl rfl rfl rfl rfl (.inl rfl) rfl rfl rfl rfl) ?_
  refine runsV2_step (cmp (l1 := lA p q U N N N D D D)
    (l2 := lA p q U (B (decide (e1 < s2))) N N D D D)
    (lt_ev G.fself.2.1 G.fother.1.1) rfl rfl rfl rfl rfl rfl) ?_
  by_cases h : e1 < s2
  · rw [show decide (e1 < s2) = true from decide_eq_true h]
    exact nx 12 (st cm c 12 0 (S err :: (lA p q D D D D D D D).tail)) rfl
      (weaken (hErr (.inl h)) (runE G))
  · rw [show decide (e1 < s2) = false from decide_eq_false h]
    refine nx 5 (st cm c 2 4 (lA p q U N D D N N D)) rfl ?_
    refine runsV2_step (rd (l2 := lA p q U N D D N (S (word e2)) D)
      (x := 2) (j := 1) G.other G.valid G.fother.2
      rfl rfl rfl rfl rfl (.inr rfl) rfl rfl rfl rfl) ?_
    refine nx 1 (st cm c 2 6 (lA p q U N D D N (S (word e2)) N)) rfl ?_
    refine runsV2_step (rd (l2 := lA p q U N D D N (S (word e2)) (S (word s1)))
      (x := 1) (j := 0) o1 G.valid G.fself.1
      rfl rfl rfl rfl rfl (.inl rfl) rfl rfl rfl rfl) ?_
    refine runsV2_step (cmp (l1 := lA p q U N D D N N N)
      (l2 := lA p q U N D D (B (decide (e2 < s1))) N N)
      (lt_ev G.fother.2.1 G.fself.1.1) rfl rfl rfl rfl rfl rfl) ?_
    by_cases h' : e2 < s1
    · rw [show decide (e2 < s1) = true from decide_eq_true h']
      exact nx 12 (st cm c 12 0 (S err :: (lA p q D D D D D D D).tail)) rfl
        (weaken (hErr (.inr h')) (runE G))
    · rw [show decide (e2 < s1) = false from decide_eq_false h']
      refine nx 1 (st cm c 5 0 (lA p q U N D D N N N)) rfl
        (weaken (fun o ho => ⟨fun hn => ?_, fun _ => ⟨_, _, ho, ?_⟩⟩) (run5 G))
      · cases hn with
        | inl hn => exact absurd hn h
        | inr hn => exact absurd hn h'
      · have hR : Range (merged c p s1 e1 s2 e2) p (min s1 s2) (max e1 e2) ∧
            Range (merged c p s1 e1 s2 e2) q s2 e2 := by
          unfold merged
          by_cases a : s2 < s1
          · have G1 := G.set0 G.fother.1.1
            rw [ite_eq_left a, Nat.min_eq_right (Nat.le_of_lt a)]
            by_cases b : e1 < e2
            · have G2 := G1.set8 G.fother.2.1
              rw [ite_eq_left b, Nat.max_eq_right (Nat.le_of_lt b)]; exact ⟨G2.fself, G2.fother⟩
            · rw [ite_eq_right b, Nat.max_eq_left (Nat.le_of_not_lt b)]; exact ⟨G1.fself, G1.fother⟩
          · rw [ite_eq_right a, Nat.min_eq_left (Nat.le_of_not_lt a)]
            by_cases b : e1 < e2
            · have G2 := G.set8 G.fother.2.1
              rw [ite_eq_left b, Nat.max_eq_right (Nat.le_of_lt b)]; exact ⟨G2.fself, G2.fother⟩
            · rw [ite_eq_right b, Nat.max_eq_left (Nat.le_of_not_lt b)]; exact ⟨G.fself, G.fother⟩
        refine ⟨fun hc => ?_, fun hc => ?_, hR.1, hR.2, rfl⟩
        · by_cases b : e1 < e2
          · rw [ite_eq_left b]
          · rw [ite_eq_right b]
            cases hc with
            | inl a => rw [ite_eq_left a]
            | inr a => exact absurd a b
        · rw [ite_eq_right fun b => hc (.inr b), ite_eq_right fun a => hc (.inl a)]

end

/-! ## The claim -/

theorem ref_ok {m : MemoryState} {rm : Mutability} {p : PtrVal}
    (h : refsValidInMem m (.ref rm rng) (.ptr p) = true) :
    refValidInMem m rm rng (.ptr p) = .ok () := by
  change (match refValidInMem m rm rng (.ptr p) with | .ok _ => true | .error _ => false) = true at h
  cases e : refValidInMem m rm rng (.ptr p) with
  | error x => rw [e] at h; cases h
  | ok u => cases u; rfl

theorem disj_of {p q : PtrVal} {aid bid : AllocId} (hA : p.allocId = some aid)
    (hB : q.allocId = some bid)
    (h : spansPairwiseDisjoint (refAccessSpansList
      [.ref .mut rng, .ref .shared rng] [.ptr p, .ptr q]) = true) :
    p.allocId ≠ q.allocId ∨ p.offsetBytes.toNat + 16 ≤ q.offsetBytes.toNat ∨
      q.offsetBytes.toNat + 16 ≤ p.offsetBytes.toNat := by
  by_cases e : aid = bid
  · subst e
    refine .inr ?_
    change spansPairwiseDisjoint (
      (match (some ⟨16, 3⟩ : Option LayoutData), p.allocId with
        | some lay, some aid => [(true, aid, p.offsetBytes.toNat, lay.size)]
        | _, _ => []) ++
      ((match (some ⟨16, 3⟩ : Option LayoutData), q.allocId with
        | some lay, some aid => [(false, aid, q.offsetBytes.toNat, lay.size)]
        | _, _ => []) ++ [])) = true at h
    rw [hA, hB] at h
    change (((if (!Nat.beq aid aid) = true then true else
      (Nat.ble (p.offsetBytes.toNat + 16) q.offsetBytes.toNat ||
        Nat.ble (q.offsetBytes.toNat + 16) p.offsetBytes.toNat)) && true) && true) = true at h
    rw [nat_beq_refl] at h
    have h := bool_and_left (bool_and_left h)
    cases x : Nat.ble (p.offsetBytes.toNat + 16) q.offsetBytes.toNat with
    | true => exact .inl (Nat.le_of_ble_eq_true x)
    | false =>
      change (Nat.ble _ _ || Nat.ble _ _) = true at h
      rw [x] at h; exact .inr (Nat.le_of_ble_eq_true h)
  · exact .inl fun h => e (Option.some.inj (hA.symm.trans (h.trans hB)))

theorem main (call : Query) (hV : ValidEntryArgsV2 Captured.body_0 call) :
    ∃ p q s1 e1 s2 e2, call.args = [.ptr p, .ptr q] ∧
      Range call.callerMem p s1 e1 ∧ Range call.callerMem q s2 e2 ∧
      ∃ fuel, execProgV2 P fuel call (Post call.callerMem p q s1 e1 s2 e2) := by
  let ⟨args, cm⟩ := call
  let ⟨v0, r0, x0, c0, h1⟩ := checkArgsMatchV2_cons_iff.mp hV.2.1
  let ⟨v1, r1, x1, c1, h2⟩ := checkArgsMatchV2_cons_iff.mp h1
  let ⟨p, ep, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp c0
  let ⟨q, eq, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp c1
  cases checkArgsMatchV2_nil_iff.mp h2
  cases ep; cases eq; cases x1; cases x0
  let ⟨aid, a, s1, e1, hO, hM, hR⟩ := of_ref (ref_ok (bool_and_left hV.2.2.1))
  let ⟨bid, b, s2, e2, hQ, _, hS⟩ :=
    of_ref (ref_ok (bool_and_left (bool_and_right hV.2.2.1)))
  refine ⟨p, q, s1, e1, s2, e2, rfl, hR, hS, ?_⟩
  exact execProgV2_of_runsV2
    (BodyCtx.initStateV2_ok_frameV2 ⟨Captured.program, 0, Captured.body_0⟩ rfl (by decide) hV)
    (run0 ⟨hV.1, rfl, ⟨aid, a, hO, hM rfl⟩, ⟨bid, b, hQ⟩, hR, hS,
      disj_of hO.1 hQ.1 hV.2.2.2.1⟩)

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro d body hF
    cases d with
    | succ _ => cases hF
    | zero =>
      have e : Captured.body_0 = body := Option.some.inj hF
      subst e
      refine ⟨hF, rfl, fun call hV _ => ?_⟩
      let ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := main call hV
      exact (wellFormed_and_spec_of_execV2_base _ _ _ _ h).1.1
  · intro call hV
    let ⟨p, q, s1, e1, s2, e2, hA, hR, hS, _, h⟩ := main call hV
    have h := wellFormed_and_spec_of_execV2_base _ _ _ _ h
    exact ⟨p, q, s1, e1, s2, e2, hA, hR, hS, h.1, h.2.1⟩

end Proof
