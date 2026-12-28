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
open Anneal.MirSymExec.V2

abbrev isz : MirTy := .int .isize false
abbrev ptrTy : MirTy := .rawPtr .mut isz
noncomputable abbrev P : Program := entryProgForBody Captured.program 0

/-! ## The caller's memory after one allocation is replaced -/

theorem ids_ne {s : AllocId} : ∀ (xs : List Allocation) (seen : List AllocId),
    s ∈ seen → allocIdsValid seen xs = true → ∀ y ∈ xs, y.allocId ≠ s
  | [], _, _, _, _, h => by cases h
  | x :: xs, seen, hs, hV, y, hy => by
    unfold allocIdsValid at hV
    have hN := bool_and_right (bool_and_left (bool_and_left (bool_and_left hV)))
    cases hy with
    | head => exact (natNotElem_iff_not_mem _ _).mp hN s hs
    | tail _ h => exact ids_ne xs _ (.tail _ hs) (bool_and_right hV) y h

theorem extract_replace {m : MemoryState} {a' : Allocation} :
    ∀ (xs : List Allocation) (seen : List AllocId),
      allocIdsValid seen xs = true →
      (∀ x ∈ xs, findAllocation x.allocId m.allocations =
        some (if Nat.beq x.allocId a'.allocId then a' else x)) →
      extractCallerAllocations m xs = replaceAllocation a' xs
  | [], _, _, _ => rfl
  | x :: xs, seen, hV, hF => by
    have hT : allocIdsValid (x.allocId :: seen) xs = true := by
      unfold allocIdsValid at hV; exact bool_and_right hV
    change (findAllocation x.allocId m.allocations).getD x ::
      extractCallerAllocations m xs = _
    rw [hF x (.head _)]
    cases e : Nat.beq x.allocId a'.allocId with
    | true =>
      rw [replaceAllocation_cons_eq e, extractCallerAllocations_of_found m xs]
      · rfl
      · intro y hy
        have hne := ids_ne xs _ (.head _) hT y hy
        rw [nat_eq_of_beq e] at hne
        rw [hF y (.tail _ hy), ite_bool_false (bool_eq_false_of_ne_true
          fun h => hne (nat_eq_of_beq h))]
    | false =>
      rw [replaceAllocation_cons_ne e,
        extract_replace xs _ hT fun y hy => hF y (.tail _ hy)]
      rfl

theorem extract_write {cm : CallerMemory} {k : Nat} {e} {a a' : Allocation}
    (hCM : validCallerMemory cm = true)
    (hF : findAllocation a'.allocId cm.allocations = some a) :
    extractCallerMemory cm ⟨k, replaceAllocation a' cm.allocations, e⟩ =
      ⟨replaceAllocation a' cm.allocations⟩ := by
  unfold extractCallerMemory
  rw [extract_replace cm.allocations [] hCM]
  intro x hx
  dsimp only
  cases h : Nat.beq x.allocId a'.allocId with
  | true =>
    rw [nat_eq_of_beq h]
    exact findAllocation_replaceAllocation_same _ a a' hF
  | false =>
    rw [findAllocation_replaceAllocation_ne _ _
      (fun e => by rw [e, nat_beq_refl] at h; cases h)]
    exact findAllocation_in_allocIdsValid [] cm.allocations []
      (fun _ h => by cases h) (fun _ h => by cases h) hCM x hx

theorem find_id : ∀ {xs : List Allocation} {i : AllocId} {a : Allocation},
    findAllocation i xs = some a → a.allocId = i
  | [], _, _, h => by cases h
  | x :: xs, i, a, h => by
    unfold findAllocation at h
    cases e : Nat.beq x.allocId i with
    | true => rw [e] at h; cases h; exact nat_eq_of_beq e
    | false => rw [e] at h; exact find_id h

/-! ## The two memory operations -/

section
variable {cm : CallerMemory} {p : PtrVal} {idx pte : BitVec 128}
  {aid : AllocId} {a : Allocation}

noncomputable abbrev target (p : PtrVal) (idx : BitVec 128) : PtrVal :=
  { p with offsetBytes := UInt64.ofNat (Spec.off p idx) }

theorem off_lt (hCM : validCallerMemory cm = true)
    (h : Spec.Writable cm p idx aid a) : Spec.off p idx < Nat.pow 2 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 8) h.2.2.2.2.1)
    (entryMemoryWithCaller_bytes_lt cm hCM h.2.1)

theorem add_ok (hCM : validCallerMemory cm = true)
    (h : Spec.Writable cm p idx aid a) :
    ptrAddInMem (entryMemoryWithCaller cm) 8 p idx.toNat = .ok (target p idx) := by
  let ⟨hA, hF, hL, _, hB, _⟩ := h
  have hB' : p.offsetBytes.toNat + idx.toNat * 8 ≤ a.bytes.length :=
    Nat.le_trans (Nat.le_add_right _ 8) hB
  have hD : idx.toNat * 8 < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hB')
      (allocIdsValid_bytes_lt_isize _ _ hCM _ (findAllocation_mem hF))
  unfold ptrAddInMem
  dsimp only
  rw [nat_blt_true hD, hA]
  dsimp only
  rw [show findAllocation aid (entryMemoryWithCaller cm).allocations = some a from hF]
  dsimp only
  rw [hL, nat_ble_true hB']
  dsimp only [target]
  rw [hA]
  rfl

theorem write_ok (hCM : validCallerMemory cm = true)
    (hC : checkValV2 (.scalar ⟨.isize, false, pte⟩) isz = true)
    (h : Spec.Writable cm p idx aid a) :
    writeMemPtrV2 (entryMemoryWithCaller cm) isz (target p idx)
        (.scalar ⟨.isize, false, pte⟩) =
      .ok { entryMemoryWithCaller cm with
        allocations := (Spec.written cm a (Spec.off p idx) pte).allocations } := by
  let ⟨hA, hF, hL, hM, hB, hAl⟩ := h
  have hEnc : encodeValV2 profileV2TargetEndian isz (.scalar ⟨.isize, false, pte⟩) =
      .ok (Spec.entryBytes pte) := by
    change (if !checkValV2 (.scalar ⟨.isize, false, pte⟩) isz then
        Except.error FaultKind.unsupported
      else encodeVal profileV2TargetEndian isz (.scalar ⟨.isize, false, pte⟩)) = _
    rw [hC]
    unfold encodeVal
    rw [show checkVal (.scalar ⟨.isize, false, pte⟩) isz = true from hC]
    rfl
  have hLen : (Spec.entryBytes pte).length = 8 := rfl
  unfold writeMemPtrV2
  rw [hC, show layoutOfTyV2 isz = some ⟨8, 3⟩ from rfl]
  dsimp only [target]
  rw [hA]
  dsimp only
  rw [show findAllocation aid (entryMemoryWithCaller cm).allocations = some a from hF]
  dsimp only
  rw [hL, hM, toNat_uint64_ofNat_lt (off_lt hCM h)]
  unfold storeIndirectV2
  rw [show layoutOfTyV2 isz = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [hEnc]
  dsimp only
  rw [writeBytes_nonempty_ok_of_alloc (m := entryMemoryWithCaller cm)
    (place := ⟨aid, Spec.off p idx⟩) (by rw [hLen]; rfl) hF hL hM
    (by rw [hLen]; exact nat_ble_true hB) hAl]
  rfl

end

/-! ## The function -/

abbrev ptr' : SymValV2 := .ptrAdd .entry isz (.arg 0) (.arg 1)

theorem tree :
    symExecTreeV2 Captured.body_0 SymCutConfigV2.empty 20
        (initSymFrameV2 0 Captured.body_0) [] =
      .ok (.ret .unit (.conc .unit)
        [.checkVal (.arg 2) isz, .checkVal (.arg 0) ptrTy, .checkVal (.arg 1) isz,
          .ptrAddInBounds .entry isz (.arg 0) (.arg 1), .checkVal ptr' ptrTy,
          .writable .entry ptr' isz (.arg 2), .checkVal (.conc .unit) .unit]
        (.store .entry ptr' isz (.arg 2))) := rfl

/-- `symExecV2_exact_of_tree_forArgs` for a tree without cuts, also concluding
termination, which the library version drops. -/
theorem exact_of_tree {p : Program} {defId : DefId} {body : Body} {q : Query}
    {fuel : Nat} {tree : SymTreeV2} {out : TerminalOut}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v)
    (hExec : symExecTreeV2 body SymCutConfigV2.empty fuel (initSymFrameV2 defId body) [] =
      .ok tree)
    (hHolds : SymTreeHoldsV2From (entryProgForBody p defId) q
      (entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args)
      (fun o => o = out) (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) tree) :
    WellFormedV2 (entryProgForBody p defId) q ∧
      SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out) ∧
      ¬ DivergesV2 (entryProgForBody p defId) q := by
  let ctx : BodyCtx := ⟨p, defId, body⟩
  have hInit := ctx.initStateV2_ok_frameV2_forArgs hBody hAdm hValid
  have hRuns := symExecTreeV2_sound_from hValid.1
    (memInCallerScope_entryForArgs q.callerMem
      ((body.locals.drop 1).take body.argumentCount) q.args)
    (fun _ _ _ h => h.elim) (fun _ _ _ _ _ _ h => h.elim)
    (show Trusted.MirSemantics.getElem? (entryProgForBody p defId).bodies defId =
      some body from hBody)
    rfl (initSymFrameV2_locals_wf defId body)
    (initSymFrameV2_concretizeFrom (defId := defId) hArgLen) hExec hHolds
  let ⟨_, hE⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨h1, _, h2, h3⟩ := spec_and_behaviorV2_of_exec_eq hE
  exact ⟨h1, h3 _ rfl, h2⟩

theorem main (cm : CallerMemory) (p : PtrVal) (idx pte : BitVec 128)
    (aid : AllocId) (a : Allocation)
    (hV : ValidEntryArgsV2 Captured.body_0 ⟨[.ptr p, .scalar ⟨.isize, false, idx⟩,
      .scalar ⟨.isize, false, pte⟩], cm⟩)
    (hW : Spec.Writable cm p idx aid a) :
    let call : Query := ⟨[.ptr p, .scalar ⟨.isize, false, idx⟩,
      .scalar ⟨.isize, false, pte⟩], cm⟩
    WellFormedV2 P call ∧ SatisfiesPostV2 P call (fun out =>
      out = .returned ⟨.unit, Spec.written cm a (Spec.off p idx) pte⟩) ∧
      ¬ DivergesV2 P call := by
  have hCM : validCallerMemory cm = true := hV.1
  have c0 : checkValV2 (.ptr p) ptrTy = true := bool_and_left hV.2.1
  have c1 : checkValV2 (.scalar ⟨.isize, false, idx⟩) isz = true :=
    bool_and_left (bool_and_right hV.2.1)
  have c2 : checkValV2 (.scalar ⟨.isize, false, pte⟩) isz = true :=
    bool_and_left (bool_and_right (bool_and_right hV.2.1))
  have c' : checkValV2 (.ptr (target p idx)) ptrTy = true := by
    let ⟨_, e, w⟩ := (checkValV2_rawPtr_sized_iff rfl rfl).mp c0
    cases e; exact (checkValV2_rawPtr_sized_iff rfl rfl).mpr ⟨_, rfl, w⟩
  let args : List Val := [.ptr p, .scalar ⟨.isize, false, idx⟩,
    .scalar ⟨.isize, false, pte⟩]
  let base := entryMemoryWithCaller cm
  have hBase : entryMemoryForArgsV2 cm
      ((Captured.body_0.locals.drop 1).take Captured.body_0.argumentCount) args =
        base := by
    apply entryMemoryForArgsV2_eq_entryMemoryWithCaller
    dsimp only [args, maxValPtrAllocIdList, maxValPtrAllocId]
    rw [hW.1]
    change Nat.max aid 0 + 1 ≤ _
    rw [show Nat.max aid 0 = aid from Nat.max_eq_left (Nat.zero_le _)]
    exact entryMemoryWithCaller_nextAllocId_ge_succ hW.2.1
  have eP : ptr'.evalFrom args base = some (.ptr (target p idx)) := by
    change (match ptrAddInMem base 8 p idx.toNat with
      | .ok p' => some (Val.ptr p') | .error _ => none) = _
    rw [add_ok hCM hW]
  have eM : (SymMemV2.store .entry ptr' isz (.arg 2)).evalFrom args base =
      some { base with
        allocations := (Spec.written cm a (Spec.off p idx) pte).allocations } := by
    rw [SymMemV2.evalFrom_store, eP]
    change (match writeMemPtrV2 base isz (target p idx)
        (.scalar ⟨.isize, false, pte⟩) with
      | .ok m => some m | .error _ => none) = _
    rw [write_ok hCM c2 hW]
  have hX : extractCallerMemory cm { base with
        allocations := (Spec.written cm a (Spec.off p idx) pte).allocations } =
      Spec.written cm a (Spec.off p idx) pte :=
    extract_write (a := a) hCM (by
      dsimp only; rw [find_id hW.2.1]; exact hW.2.1)
  exact exact_of_tree
    (p := Captured.program) (defId := 0) (body := Captured.body_0)
    (q := ⟨args, cm⟩)
    (out := .returned ⟨.unit, Spec.written cm a (Spec.off p idx) pte⟩)
    rfl (by decide) hV
    (fun k hk => match k, hk with
      | 0, _ => ⟨_, rfl⟩
      | 1, _ => ⟨_, rfl⟩
      | 2, _ => ⟨_, rfl⟩
      | _ + 3, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
          (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero _))
    tree
    (by
      rw [hBase]
      exact ⟨⟨⟨_, rfl, c2⟩, ⟨_, rfl, c0⟩, ⟨_, rfl, c1⟩,
        ⟨base, ⟨8, 3⟩, p, _, _, rfl, rfl, rfl, rfl, add_ok hCM hW⟩, ⟨_, eP, c'⟩,
        ⟨base, _, _, _, rfl, eP, rfl, c2, write_ok hCM c2 hW⟩, ⟨.unit, rfl, rfl⟩,
        trivial⟩, _, .unit, eM, rfl, rfl, rfl, by rw [hX]⟩)

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro d body hF
    cases d with
    | succ _ => cases hF
    | zero =>
      have e : Captured.body_0 = body := Option.some.inj hF
      subst e
      refine ⟨hF, rfl, fun q hV hS => ?_⟩
      let ⟨args, cm⟩ := q
      let ⟨v0, r0, e0, c0, h1⟩ := checkArgsMatchV2_cons_iff.mp hV.2.1
      let ⟨v1, r1, e1, c1, h2⟩ := checkArgsMatchV2_cons_iff.mp h1
      let ⟨v2, r2, e2, c2, h3⟩ := checkArgsMatchV2_cons_iff.mp h2
      let ⟨p, ep, _⟩ := (checkValV2_rawPtr_sized_iff rfl rfl).mp c0
      let ⟨idx, ei, _⟩ := checkValV2_isize_inv c1
      let ⟨pte, ev, _⟩ := checkValV2_isize_inv c2
      cases checkArgsMatchV2_nil_iff.mp h3
      cases ep; cases ei; cases ev; cases e2; cases e1; cases e0
      let ⟨aid, a, hW⟩ := hS rfl
      exact (main cm p idx pte aid a hV hW).1
  · intro cm p idx pte aid a _ hV hW
    exact (main cm p idx pte aid a hV hW).2

end Proof
