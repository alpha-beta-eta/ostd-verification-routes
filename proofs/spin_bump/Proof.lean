prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Expected
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2.MemLawsCodec

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.V2Memory.Internal

/-! ## Program points of one thread -/

noncomputable abbrev P : Program := Captured.program
abbrev lockTy : MirTy := Captured.ty_1
abbrev D : LocalSlot := .dead
abbrev N : LocalSlot := .immediate none
abbrev V (v : Val) : LocalSlot := .immediate (some v)
abbrev U : LocalSlot := V .unit
abbrev L (i : AllocId) : LocalSlot := .indirect ⟨i, 0⟩
abbrev Lp (i : AllocId) : LocalSlot := V (.ptr ⟨some i, UInt64.ofNat 0, .isize⟩)
abbrev O (n : Nat) : LocalSlot := V (.enumVal
  { id := 3149635540, discrWidth := .isize, discrSigned := true
    tagRepr := .scalar .i8 false, discriminants := [0, 1, 2, 3, 4] } n)
/-- Address of the byte `k` of the lock that `p` points to. -/
abbrev fld (p : PtrVal) (a : AllocId) (k : Nat) : PtrVal :=
  ⟨some a, UInt64.ofNat (p.offsetBytes.toNat + k), .isize⟩
abbrev F (p : PtrVal) (a : AllocId) (k : Nat) : LocalSlot := V (.ptr (fld p a k))
/-- Result of the compare-exchange: `Ok(false)` or `Err(true)`. -/
abbrev R (ok : Bool) : Val := .adtVal (cond ok 0 1) (.tuple [.bool (!ok)])

/-! Stacks with `bump`, `acquire_lock`, `release_lock`, or `try_acquire_lock`
on top, each with its callers. -/
abbrev fB (_ : PtrVal) (b i : Nat) (l : List LocalSlot) : List FrameState :=
  [{ defId := 0, blockIdx := b, stmtIdx := i, locals := l }]
abbrev fA (p : PtrVal) (b i : Nat) (l : List LocalSlot) : List FrameState :=
  { defId := 1, blockIdx := b, stmtIdx := i, locals := l
    retDst? := some ⟨2, []⟩, retTarget? := some 1 } ::
  fB p 0 3 [U, V (.ptr p), U, N, D, D, D, D, D]
abbrev fR (p : PtrVal) (b i : Nat) (l : List LocalSlot) : List FrameState :=
  { defId := 2, blockIdx := b, stmtIdx := i, locals := l
    retDst? := some ⟨7, []⟩, retTarget? := some 3 } ::
  fB p 2 8 [U, V (.ptr p), D, D, D, D, D, U, N]
abbrev fT (p : PtrVal) (b i : Nat) (l : List LocalSlot) : List FrameState :=
  { defId := 3, blockIdx := b, stmtIdx := i, locals := l
    retDst? := some ⟨3, []⟩, retTarget? := some 2 } ::
  fA p 1 3 [U, V (.ptr p), U, N, N, D, N, D, N]

/-- Progress of a thread: before it gets the lock, holding it (`true` after the
increment), or after it released the lock. -/
inductive Ph where
  | pre | own (added : Bool) | post

abbrev W (ok : Bool) : Ph := cond ok (.own false) .pre

/-- `PC p a ph loc fs`: a thread with stack `fs` is in phase `ph`; `loc` is the
stack allocation that holds the result of its compare-exchange, if any. -/
inductive PC (p : PtrVal) (a : AllocId) : Ph → Option AllocId → List FrameState → Prop
  | c000 : PC p a .pre none (fB p 0 0 [U, V (.ptr p), D, D, D, D, D, D, D])
  | c001 : PC p a .pre none (fB p 0 1 [U, V (.ptr p), U, D, D, D, D, D, D])
  | c002 : PC p a .pre none (fB p 0 2 [U, V (.ptr p), U, N, D, D, D, D, D])
  | c003 : PC p a .pre none (fB p 0 3 [U, V (.ptr p), U, V (.ptr p), D, D, D, D, D])
  | c010 : PC p a (.own false) none (fB p 1 0 [U, V (.ptr p), U, N, D, D, D, D, D])
  | c011 : PC p a (.own false) none (fB p 1 1 [U, V (.ptr p), U, D, D, D, D, D, D])
  | c012 : PC p a (.own false) none (fB p 1 2 [U, V (.ptr p), D, D, D, D, D, D, D])
  | c013 : PC p a (.own false) none (fB p 1 3 [U, V (.ptr p), D, D, U, D, D, D, D])
  | c014 : PC p a (.own false) none (fB p 1 4 [U, V (.ptr p), D, D, U, N, D, D, D])
  | c015 : PC p a (.own false) none (fB p 1 5 [U, V (.ptr p), D, D, U, N, N, D, D])
  | c016 : PC p a (.own false) none (fB p 1 6 [U, V (.ptr p), D, D, U, N, F p a 8, D, D])
  | c020 : PC p a (.own false) none (fB p 2 0 [U, V (.ptr p), D, D, U, F p a 8, N, D, D])
  | c021 : PC p a (.own false) none (fB p 2 1 [U, V (.ptr p), D, D, U, F p a 8, D, D, D])
  | c022 : PC p a (.own true) none (fB p 2 2 [U, V (.ptr p), D, D, U, F p a 8, D, D, D])
  | c023 : PC p a (.own true) none (fB p 2 3 [U, V (.ptr p), D, D, U, F p a 8, D, D, D])
  | c024 : PC p a (.own true) none (fB p 2 4 [U, V (.ptr p), D, D, U, D, D, D, D])
  | c025 : PC p a (.own true) none (fB p 2 5 [U, V (.ptr p), D, D, D, D, D, D, D])
  | c026 : PC p a (.own true) none (fB p 2 6 [U, V (.ptr p), D, D, D, D, D, U, D])
  | c027 : PC p a (.own true) none (fB p 2 7 [U, V (.ptr p), D, D, D, D, D, U, N])
  | c028 : PC p a (.own true) none (fB p 2 8 [U, V (.ptr p), D, D, D, D, D, U, V (.ptr p)])
  | c030 : PC p a .post none (fB p 3 0 [U, V (.ptr p), D, D, D, D, D, U, N])
  | c031 : PC p a .post none (fB p 3 1 [U, V (.ptr p), D, D, D, D, D, U, D])
  | c032 : PC p a .post none (fB p 3 2 [U, V (.ptr p), D, D, D, D, D, D, D])
  | c033 : PC p a .post none (fB p 3 3 [U, V (.ptr p), D, D, D, D, D, D, D])
  | c100 : PC p a .pre none (fA p 0 0 [U, V (.ptr p), U, D, D, D, N, D, N])
  | c110 : PC p a .pre none (fA p 1 0 [U, V (.ptr p), U, D, D, D, N, D, N])
  | c111 : PC p a .pre none (fA p 1 1 [U, V (.ptr p), U, N, D, D, N, D, N])
  | c112 : PC p a .pre none (fA p 1 2 [U, V (.ptr p), U, N, N, D, N, D, N])
  | c113 : PC p a .pre none (fA p 1 3 [U, V (.ptr p), U, N, V (.ptr p), D, N, D, N])
  | c120 (r) : PC p a (W r) none (fA p 2 0 [U, V (.ptr p), U, V (.bool r), N, D, N, D, N])
  | c130 : PC p a (.own false) none (fA p 3 0 [U, V (.ptr p), U, N, N, D, N, D, N])
  | c131 : PC p a (.own false) none (fA p 3 1 [U, V (.ptr p), U, N, D, D, N, D, N])
  | c132 : PC p a (.own false) none (fA p 3 2 [U, V (.ptr p), U, N, D, D, N, U, N])
  | c133 : PC p a (.own false) none (fA p 3 3 [U, V (.ptr p), U, N, D, D, N, U, N])
  | c134 : PC p a (.own false) none (fA p 3 4 [U, V (.ptr p), U, N, D, D, N, D, N])
  | c135 : PC p a (.own false) none (fA p 3 5 [U, V (.ptr p), U, D, D, D, N, D, N])
  | c140 : PC p a .pre none (fA p 4 0 [U, V (.ptr p), U, N, N, D, N, D, N])
  | c141 : PC p a .pre none (fA p 4 1 [U, V (.ptr p), U, N, D, D, N, D, N])
  | c142 : PC p a .pre none (fA p 4 2 [U, V (.ptr p), U, N, D, U, N, D, N])
  | c150 : PC p a .pre none (fA p 5 0 [U, V (.ptr p), U, N, D, U, N, D, N])
  | c151 : PC p a .pre none (fA p 5 1 [U, V (.ptr p), U, N, D, D, N, D, N])
  | c152 : PC p a .pre none (fA p 5 2 [U, V (.ptr p), U, N, D, D, N, D, N])
  | c153 : PC p a .pre none (fA p 5 3 [U, V (.ptr p), U, D, D, D, N, D, N])
  | c200 : PC p a (.own true) none (fR p 0 0 [U, V (.ptr p), D, D, D])
  | c201 : PC p a (.own true) none (fR p 0 1 [U, V (.ptr p), U, D, D])
  | c202 : PC p a (.own true) none (fR p 0 2 [U, V (.ptr p), U, N, D])
  | c203 : PC p a (.own true) none (fR p 0 3 [U, V (.ptr p), U, F p a 0, D])
  | c204 : PC p a (.own true) none (fR p 0 4 [U, V (.ptr p), U, F p a 0, N])
  | c205 : PC p a (.own true) none (fR p 0 5 [U, V (.ptr p), U, F p a 0, O 1])
  | c210 : PC p a .post none (fR p 1 0 [U, V (.ptr p), U, N, N])
  | c211 : PC p a .post none (fR p 1 1 [U, V (.ptr p), U, N, D])
  | c212 : PC p a .post none (fR p 1 2 [U, V (.ptr p), U, D, D])
  | c213 : PC p a .post none (fR p 1 3 [U, V (.ptr p), D, D, D])
  | c214 : PC p a .post none (fR p 1 4 [U, V (.ptr p), D, D, D])
  | c300 : PC p a .pre none (fT p 0 0 [N, V (.ptr p), D, D, D, D, D])
  | c301 : PC p a .pre none (fT p 0 1 [N, V (.ptr p), N, D, D, D, D])
  | c302 : PC p a .pre none (fT p 0 2 [N, V (.ptr p), N, N, D, D, D])
  | c303 : PC p a .pre none (fT p 0 3 [N, V (.ptr p), N, N, N, D, D])
  | c304 : PC p a .pre none (fT p 0 4 [N, V (.ptr p), N, N, F p a 0, D, D])
  | c305 : PC p a .pre none (fT p 0 5 [N, V (.ptr p), N, N, F p a 0, N, D])
  | c306 : PC p a .pre none (fT p 0 6 [N, V (.ptr p), N, N, F p a 0, O 2, D])
  | c307 : PC p a .pre none (fT p 0 7 [N, V (.ptr p), N, N, F p a 0, O 2, N])
  | c308 : PC p a .pre none (fT p 0 8 [N, V (.ptr p), N, N, F p a 0, O 2, O 0])
  | c310 (r) : PC p a (W r) none (fT p 1 0 [N, V (.ptr p), N, V (R r), N, N, N])
  | c311 (r) (i) : PC p a (W r) (some i) (fT p 1 1 [N, V (.ptr p), Lp i, L i, N, N, N])
  | c312 (r) (i) : PC p a (W r) (some i) (fT p 1 2 [N, V (.ptr p), Lp i, L i, N, N, D])
  | c313 (r) (i) : PC p a (W r) (some i) (fT p 1 3 [N, V (.ptr p), Lp i, L i, N, D, D])
  | c314 (r) (i) : PC p a (W r) (some i) (fT p 1 4 [N, V (.ptr p), Lp i, L i, D, D, D])
  | c320 (r) (i) : PC p a (W r) (some i) (fT p 2 0 [V (.bool r), V (.ptr p), N, L i, D, D, D])
  | c321 (r) : PC p a (W r) none (fT p 2 1 [V (.bool r), V (.ptr p), N, D, D, D, D])
  | c322 (r) : PC p a (W r) none (fT p 2 2 [V (.bool r), V (.ptr p), D, D, D, D, D])
/-! ## Steps that do not change memory -/

/-- The state after a step that only changes the frames of one thread. -/
noncomputable def next (s : ConcurrentState) (tid : Nat) (th : ConcThreadState)
    (fs : List FrameState) (st : ConcThreadStatus) : ConcurrentState :=
  { s with
    concExtras := syncExtrasWithMem s.mem s.concExtras
    threads := Trusted.Concurrency.listSet s.threads tid
      (tickThreadHb (settleWaitEpisode { th with frames := fs, status := st })) }

/-- What borrowing the lock and its fields needs from memory. -/
def Live (a : AllocId) (o : Nat) (m : MemoryState) : Prop :=
  o + 16 < 2 ^ 64 ∧ ∃ al, findAllocation a m.allocations = some al ∧ al.live = true ∧
    o + 16 ≤ al.bytes.length ∧ isAligned al o 3 = true

abbrev u64 : MirTy := .int .i64 false
abbrev flagTy : MirTy := .atomic .bool
abbrev dataTy : MirTy := .unsafeCell u64

/-- The reference is a well-formed 64-bit pointer value. -/
abbrev PtrOk (p : PtrVal) : Prop := checkValV2 (.ptr p) (.ref .shared lockTy) = true

section
variable {p : PtrVal} {a : AllocId} {s : ConcurrentState} {tid : ThreadId} {th : ConcThreadState}

theorem fld_toNat {k : Nat} (h : p.offsetBytes.toNat + 16 < 2 ^ 64) (hk : k ≤ 16) :
    (fld p a k).offsetBytes.toNat = p.offsetBytes.toNat + k :=
  toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) h)

theorem aligned_mono {al : Allocation} {o k k' : Nat} (h : isAligned al o k = true)
    (hk : k' ≤ k) (hd : 2 ^ k' ∣ 2 ^ k) : isAligned al o k' = true := by
  unfold isAligned at h ⊢
  have h1 := Nat.le_of_ble_eq_true (Anneal.InitLemmas.bool_and_left h)
  have h2 := nat_eq_of_beq (Anneal.InitLemmas.bool_and_right h)
  rw [nat_ble_true (Nat.le_trans hk h1)]
  have h3 : 2 ^ k ∣ o := Nat.dvd_of_mod_eq_zero h2
  have h4 : Nat.mod o (Nat.pow 2 k') = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd h3)
  rw [h4]; rfl

theorem aligned_add {al : Allocation} {o : Nat} (h : isAligned al o 3 = true) :
    isAligned al (o + 8) 3 = true := by
  unfold isAligned at h ⊢
  rw [Anneal.InitLemmas.bool_and_left h]
  have h2 := nat_eq_of_beq (Anneal.InitLemmas.bool_and_right h)
  have h4 : Nat.mod (o + 8) (Nat.pow 2 3) = 0 := (Nat.add_mod_right o 8).trans h2
  rw [h4]; rfl

theorem ref_lock {m} (hA : p.allocId = some a) (hM : Live a p.offsetBytes.toNat m) :
    refValidInMem m .shared lockTy (.ptr p) = .ok () := by
  let ⟨_, al, hF, hL, hB, hAl⟩ := hM
  rw [refValidInMem_ptr_eq m .shared lockTy p rfl]
  unfold refPtrBody
  dsimp only
  rw [show layoutOfTyV2 lockTy = some ⟨16, 3⟩ from rfl, hA]
  dsimp only
  rw [hF]
  dsimp only
  rw [hL, show isInBounds al p.offsetBytes.toNat 16 = true from nat_ble_true hB, hAl]
  rfl

theorem ref_flag {m} (hM : Live a p.offsetBytes.toNat m) :
    refValidInMem m .shared flagTy (.ptr (fld p a 0)) = .ok () := by
  let ⟨h64, al, hF, hL, hB, hAl⟩ := hM
  rw [refValidInMem_ptr_eq m .shared flagTy _ rfl]
  unfold refPtrBody
  dsimp only
  rw [show layoutOfTyV2 flagTy = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [hF]
  dsimp only
  rw [fld_toNat h64 (Nat.zero_le _), hL,
    show isInBounds al (p.offsetBytes.toNat + 0) 1 = true from
      nat_ble_true (Nat.le_trans (Nat.add_le_add_left (by decide) _) hB),
    show isAligned al (p.offsetBytes.toNat + 0) 0 = true from
      aligned_mono hAl (by decide) (by decide)]
  rfl

theorem ref_data {m} (hM : Live a p.offsetBytes.toNat m) :
    refValidInMem m .shared dataTy (.ptr (fld p a 8)) = .ok () := by
  let ⟨h64, al, hF, hL, hB, hAl⟩ := hM
  rw [refValidInMem_ptr_eq m .shared dataTy _ rfl]
  unfold refPtrBody
  dsimp only
  rw [show layoutOfTyV2 dataTy = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [hF]
  dsimp only
  rw [fld_toNat h64 (by decide), hL,
    show isInBounds al (p.offsetBytes.toNat + 8) 8 = true from nat_ble_true hB,
    aligned_add hAl]
  rfl

theorem write_local {l l' : List LocalSlot} {m id ty v old} (hC : checkValV2 v ty = true)
    (hG : Trusted.MirSemantics.getElem? l id = some (.immediate old))
    (hS : setElem? l id (.immediate (some v)) = some l') :
    writePlaceDestV2 l m (.local id) ty v = .ok (l', m) := by
  unfold writePlaceDestV2
  rw [hC]
  dsimp only
  rw [hG, hS]; rfl

/-- One non-atomic step, split into its memory accesses, their race check, and
the sequential step. -/
theorem step_of {f cs body bb accs ex fs m} (hst : th.status = .active)
    (hf : th.frames = f :: cs)
    (hB : Trusted.MirSemantics.getElem? P.bodies f.defId = some body)
    (hA : stepAccessesV2 P body f cs s.mem = .ok accs)
    (hX : applyMemAccesses tid th.hbClocks.hbCur accs s.concExtras = .ok ex)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hC : (Nat.beq f.stmtIdx bb.statements.length && isCallTerminatorV2 bb.terminator) = false)
    (hS : evalStepV2 P (stackStateV2 (f :: cs) s.callerMem s.mem) =
      .step (stackStateV2 fs s.callerMem m)) :
    evalNonAtomicConcStepV2 P tid s th = .step { s with
      mem := m
      concExtras := syncExtrasWithMem m ex
      threads := Trusted.Concurrency.listSet s.threads tid
        (tickThreadHb (settleWaitEpisode { th with frames := fs, status := .active })) } := by
  cases th
  cases hst; cases hf
  unfold evalNonAtomicConcStepV2
  dsimp only
  rw [hB]
  dsimp only
  rw [hA]
  dsimp only
  rw [hX]
  dsimp only
  rw [hBB]
  dsimp only
  have hS' : evalStepV2 P { frames := f :: cs, callerMem := s.callerMem, mem := s.mem } = _ := hS
  cases e : Nat.beq f.stmtIdx bb.statements.length with
  | false => rw [ite_bool_false rfl]; dsimp only; rw [hS']
  | true =>
    rw [e] at hC
    rw [ite_bool_true rfl]
    cases e' : bb.terminator with
    | call _ _ _ _ _ => rw [e'] at hC; cases hC
    | _ => dsimp only; rw [hS']
end

section
variable {p : PtrVal} {a : AllocId} {s : ConcurrentState} {tid : ThreadId} {th : ConcThreadState}

/-- `_lid = &place` for a place inside the lock. -/
theorem step_ref {f cs body bb lid ty pl v l2} (hst : th.status = .active)
    (hf : th.frames = f :: cs)
    (hB : activeFrameBody P f = some body)
    (hB' : Trusted.MirSemantics.getElem? P.bodies f.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hS : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx =
      some (.assign ⟨lid, []⟩ (.ref .shared pl)))
    (hN : Nat.beq f.stmtIdx bb.statements.length = false)
    (hT : placeStaticTyV2 body.locals ⟨lid, []⟩ = some (.ref .shared ty))
    (hR : evalRefRvalueV2 body.locals f.locals s.mem (.ref .shared ty) .shared pl =
      .ok (v, f.locals, s.mem))
    (hA : (match pl.projection with
      | .deref :: _ => localSlotReadAccess body.locals f.locals pl.localId ++
          indexProjReadAccesses body.locals f.locals pl.projection
      | projs => indexProjReadAccesses body.locals f.locals projs) ++
        refValAccesses s.mem (.ref .shared ty) v ++
        destReadAndWriteAccesses body.locals f.locals s.mem ⟨lid, []⟩ (.ref .shared ty) = [])
    (hW : writePlaceDestV2 f.locals s.mem (.local lid) (.ref .shared ty) v =
      .ok (l2, s.mem))
    (hV : body.vtables = [] := by rfl)
    (hH : checkAssignCopyHazardV2 body.locals f.locals s.mem (.local lid) (.ref .shared ty)
      (.ref .shared pl) = .ok () := by rfl) :
    evalNonAtomicConcStepV2 P tid s th =
      .step (next s tid th ({ f with stmtIdx := f.stmtIdx + 1, locals := l2 } :: cs) .active) := by
  refine step_of hst hf hB' (accs := []) ?_ rfl hBB (by rw [hN]; rfl)
    (evalStepV2_assign_local_callers hB hBB hS hT (by rw [hV]; exact hR) hW hH)
  unfold stepAccessesV2
  rw [hBB]; dsimp only
  rw [hS]; dsimp only
  rw [hT]; dsimp only
  unfold rvalueReadAccesses
  dsimp only
  rw [hR]
  exact congrArg _ hA

theorem addr_field {k ty} (hA : p.allocId = some a) (hM : Live a p.offsetBytes.toNat s.mem)
    {bl : List MirTy} {l : List LocalSlot} {rest : List ProjectionElem}
    (hB : Trusted.MirSemantics.getElem? bl 1 = some (.ref .shared lockTy))
    (hL : Trusted.MirSemantics.getElem? l 1 = some (V (.ptr p)))
    (hP : projectMemoryLayoutV2 lockTy rest = .ok (ty, k)) :
    placeAddrV2 bl l s.mem true 1 (.deref :: rest) =
      .ok (ty, .shared, fld p a k, l, s.mem) := by
  let ⟨_, al, hF, hLi, hBd, hAl⟩ := hM
  unfold placeAddrV2
  rw [hB, hL]; dsimp only
  rw [show isUnsizedTy lockTy = false from rfl, ite_bool_false rfl,
    show layoutOfTyV2 lockTy = some ⟨16, 3⟩ from rfl, hP]
  dsimp only
  rw [hA]; dsimp only
  rw [hF]; dsimp only
  rw [hLi, show isInBounds al p.offsetBytes.toNat 16 = true from nat_ble_true hBd, hAl]
  rfl

theorem ref_field0 (hA : p.allocId = some a) (hM : Live a p.offsetBytes.toNat s.mem)
    {bl : List MirTy} {l : List LocalSlot}
    (hB : Trusted.MirSemantics.getElem? bl 1 = some (.ref .shared lockTy))
    (hL : Trusted.MirSemantics.getElem? l 1 = some (V (.ptr p))) :
    evalRefRvalueV2 bl l s.mem (.ref .shared flagTy) .shared
      ⟨1, [.deref, .field 1 Captured.ty_0, .field 0 flagTy]⟩ =
      .ok (.ptr (fld p a 0), l, s.mem) := by
  have h := addr_field (rest := [.field 1 Captured.ty_0, .field 0 flagTy]) hA hM hB hL rfl
  unfold evalRefRvalueV2
  change (if pathIsUnderAlignedV2 ((Trusted.MirSemantics.getElem? bl 1).getD .unsupported)
    [.deref, .field 1 Captured.ty_0, .field 0 flagTy] then _ else _) = _
  rw [hB]
  change (match placeAddrV2 bl l s.mem true 1 _ with
    | .error k => _
    | .ok (leafTy, srcMut, ptr, locals1, mem1) => _) = _
  rw [h]; dsimp only
  rw [ref_flag hM]; rfl

theorem ref_field8 (hA : p.allocId = some a) (hM : Live a p.offsetBytes.toNat s.mem)
    {bl : List MirTy} {l : List LocalSlot}
    (hB : Trusted.MirSemantics.getElem? bl 1 = some (.ref .shared lockTy))
    (hL : Trusted.MirSemantics.getElem? l 1 = some (V (.ptr p))) :
    evalRefRvalueV2 bl l s.mem (.ref .shared dataTy) .shared
      ⟨1, [.deref, .field 1 Captured.ty_0, .field 1 dataTy]⟩ =
      .ok (.ptr (fld p a 8), l, s.mem) := by
  have h := addr_field (rest := [.field 1 Captured.ty_0, .field 1 dataTy]) hA hM hB hL rfl
  unfold evalRefRvalueV2
  change (if pathIsUnderAlignedV2 ((Trusted.MirSemantics.getElem? bl 1).getD .unsupported)
    [.deref, .field 1 Captured.ty_0, .field 1 dataTy] then _ else _) = _
  rw [hB]
  change (match placeAddrV2 bl l s.mem true 1 _ with
    | .error k => _
    | .ok (leafTy, srcMut, ptr, locals1, mem1) => _) = _
  rw [h]; dsimp only
  rw [ref_data hM]; rfl

theorem fld_ok {ty} (h : checkValV2 (.ptr ⟨none, 0, .isize⟩) (.ref .shared ty) = true) {k} :
    checkValV2 (.ptr (fld p a k)) (.ref .shared ty) = true := h

/-- The three calls all pass a reborrow of the lock to a function without
other arguments. -/
theorem call_ok (hA : p.allocId = some a) (hM : Live a p.offsetBytes.toNat s.mem) :
    refsValidInMemList s.mem [.ref .shared lockTy] [.ptr p] = true := by
  change ((match refValidInMem s.mem .shared lockTy (.ptr p) with
    | .ok () => true | .error _ => false) && true) = true
  rw [ref_lock hA hM]; rfl

theorem args_ok (hW : PtrOk p) : checkArgsMatchV2 [.ptr p] [.ref .shared lockTy] = true := by
  change (checkValV2 (.ptr p) (.ref .shared lockTy) && true) = true
  rw [hW]; rfl
theorem spans_ok : spansPairwiseDisjoint (refAccessSpansList [.ref .shared lockTy] [.ptr p]) =
    true := by
  change spansPairwiseDisjoint (refAccessSpans (.ref .shared lockTy) (.ptr p) ++ []) = true
  rw [List.append_nil]; exact spansDisjoint_single

/-- A call `_dst = callee(move _arg)` whose argument is the lock. -/
theorem step_call {f cs body bb callee arg dst tgt l1} {b : Body} (hst : th.status = .active)
    (hf : th.frames = f :: cs) (hW : PtrOk p) (hA : p.allocId = some a)
    (hM : Live a p.offsetBytes.toNat s.mem)
    (hB : Trusted.MirSemantics.getElem? P.bodies f.defId = some body)
    (hX : stepAccessesV2 P body f cs s.mem = .ok [])
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hN : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .call callee [.move ⟨arg, []⟩] ⟨dst, []⟩ (some tgt) .continue_)
    (hS : evalConcDirectCallV2 P body bb f cs s.callerMem s.mem callee [.move ⟨arg, []⟩]
        ⟨dst, []⟩ (some tgt) .continue_ =
      if !true || !checkArgsMatchV2 [.ptr p] [.ref .shared lockTy] then
        .fault .unsupported
      else if !refsValidInMemList s.mem [.ref .shared lockTy] [.ptr p] ||
          !spansPairwiseDisjoint (refAccessSpansList [.ref .shared lockTy] [.ptr p]) then
        .fault .undefined
      else .step ⟨{ defId := callee, blockIdx := 0, stmtIdx := 0
                    locals := initLocalsLoop b [.ptr p] 0 b.locals
                    retDst? := some ⟨dst, []⟩, retTarget? := some tgt } ::
                  { f with locals := l1 } :: cs, s.callerMem, s.mem⟩) :
    evalNonAtomicConcStepV2 P tid s th = .step (next s tid th
      ({ defId := callee, blockIdx := 0, stmtIdx := 0
         locals := initLocalsLoop b [.ptr p] 0 b.locals
         retDst? := some ⟨dst, []⟩, retTarget? := some tgt } ::
        { f with locals := l1 } :: cs) .active) := by
  rw [args_ok hW, call_ok hA hM, spans_ok] at hS
  cases th
  cases hst; cases hf
  unfold evalNonAtomicConcStepV2
  dsimp only
  rw [hB]; dsimp only
  rw [hX]
  unfold applyMemAccesses
  dsimp only
  rw [hBB]; dsimp only
  rw [ite_bool_true hN, hT]; dsimp only
  rw [hS]; rfl

/-- `UnsafeCell::get`. -/
theorem x016 (hM : Live a p.offsetBytes.toNat s.mem) (hst : th.status = .active)
    (hf : th.frames = fB p 1 6 [U, V (.ptr p), D, D, U, N, F p a 8, D, D]) :
    evalNonAtomicConcStepV2 P tid s th = .step (next s tid th
      (fB p 2 0 [U, V (.ptr p), D, D, U, F p a 8, N, D, D]) .active) := by
  refine step_of hst hf rfl (accs := []) rfl rfl rfl rfl (evalStepV2_coreCall_ok
    (typedArgs := [(.ref .shared dataTy, .ptr (fld p a 8))]) (resVal := .ptr (fld p a 8))
    (m2 := s.mem) rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl)
  have h : execCoreContractOpInfallible s.mem (.unsafeCellGet u64)
      [(.ref .shared dataTy, .ptr (fld p a 8))] (.rawPtr .mut u64) =
      .ok (.ptr (fld p a 8), s.mem) := by
    change (match refValidInMem s.mem .shared dataTy (.ptr (fld p a 8)) with
      | .error k => Except.error k | .ok () => .ok (Val.ptr (fld p a 8), s.mem)) = _
    rw [ref_data hM]
  change (match execCoreContractOpInfallible s.mem (.unsafeCellGet u64)
      [(.ref .shared dataTy, .ptr (fld p a 8))] (.rawPtr .mut u64) with
    | .ok (v, m) => CoreCallOutcome.ok v m
    | .error k => .fault k) = _
  rw [h]
end

/-! The steps that change memory, end the thread, or are atomic. -/
inductive Special (p : PtrVal) (a : AllocId) : Ph → Option AllocId → List FrameState → Prop
  | fin : Special p a .post none (fB p 3 3 [U, V (.ptr p), D, D, D, D, D, D, D])
  | cas : Special p a .pre none (fT p 0 8 [N, V (.ptr p), N, N, F p a 0, O 2, O 0])
  | store : Special p a (.own true) none (fR p 0 5 [U, V (.ptr p), U, F p a 0, O 1])
  | incr : Special p a (.own false) none (fB p 2 1 [U, V (.ptr p), D, D, U, F p a 8, D, D, D])
  | borrow (r) : Special p a (W r) none (fT p 1 0 [N, V (.ptr p), N, V (R r), N, N, N])
  | test (r) (i) : Special p a (W r) (some i) (fT p 1 4 [N, V (.ptr p), Lp i, L i, D, D, D])
  | free (r) (i) : Special p a (W r) (some i) (fT p 2 0 [V (.bool r), V (.ptr p), N, L i, D, D, D])

section
variable {p : PtrVal} {a : AllocId} {s : ConcurrentState} {tid : ThreadId} {th : ConcThreadState}

/-- Every other step succeeds, changes only the frames, and stays in the same
phase. -/
theorem step_na {ph loc fs} (hW : PtrOk p) (hA : p.allocId = some a)
    (hM : Live a p.offsetBytes.toNat s.mem) (hst : th.status = .active)
    (hf : th.frames = fs) (hP : PC p a ph loc fs) :
    Special p a ph loc fs ∨ ∃ fs', PC p a ph loc fs' ∧
      evalNonAtomicConcStepV2 P tid s th = .step (next s tid th fs' .active) := by
  cases hP with
  | c000 => cases th; cases hst; cases hf; exact .inr ⟨_, .c001, rfl⟩
  | c001 => cases th; cases hst; cases hf; exact .inr ⟨_, .c002, rfl⟩
  | c002 => exact .inr ⟨_, .c003,
      step_ref hst hf rfl rfl rfl rfl rfl rfl (evalRefRvalueV2_deref_ok rfl rfl rfl (ref_lock hA hM)) rfl (write_local hW rfl rfl)⟩
  | c003 => exact .inr ⟨_, .c100,
      step_call (b := Captured.body_1) hst hf hW hA hM rfl rfl rfl rfl rfl rfl⟩
  | c010 => cases th; cases hst; cases hf; exact .inr ⟨_, .c011, rfl⟩
  | c011 => cases th; cases hst; cases hf; exact .inr ⟨_, .c012, rfl⟩
  | c012 => cases th; cases hst; cases hf; exact .inr ⟨_, .c013, rfl⟩
  | c013 => cases th; cases hst; cases hf; exact .inr ⟨_, .c014, rfl⟩
  | c014 => cases th; cases hst; cases hf; exact .inr ⟨_, .c015, rfl⟩
  | c015 => exact .inr ⟨_, .c016,
      step_ref hst hf rfl rfl rfl rfl rfl rfl (ref_field8 hA hM rfl rfl) rfl (write_local rfl rfl rfl)⟩
  | c016 => exact .inr ⟨_, .c020,
      x016 hM hst hf⟩
  | c020 => cases th; cases hst; cases hf; exact .inr ⟨_, .c021, rfl⟩
  | c021 => exact .inl .incr
  | c022 => cases th; cases hst; cases hf; exact .inr ⟨_, .c023, rfl⟩
  | c023 => cases th; cases hst; cases hf; exact .inr ⟨_, .c024, rfl⟩
  | c024 => cases th; cases hst; cases hf; exact .inr ⟨_, .c025, rfl⟩
  | c025 => cases th; cases hst; cases hf; exact .inr ⟨_, .c026, rfl⟩
  | c026 => cases th; cases hst; cases hf; exact .inr ⟨_, .c027, rfl⟩
  | c027 => exact .inr ⟨_, .c028,
      step_ref hst hf rfl rfl rfl rfl rfl rfl (evalRefRvalueV2_deref_ok rfl rfl rfl (ref_lock hA hM)) rfl (write_local hW rfl rfl)⟩
  | c028 => exact .inr ⟨_, .c200,
      step_call (b := Captured.body_2) hst hf hW hA hM rfl rfl rfl rfl rfl rfl⟩
  | c030 => cases th; cases hst; cases hf; exact .inr ⟨_, .c031, rfl⟩
  | c031 => cases th; cases hst; cases hf; exact .inr ⟨_, .c032, rfl⟩
  | c032 => cases th; cases hst; cases hf; exact .inr ⟨_, .c033, rfl⟩
  | c033 => exact .inl .fin
  | c100 => cases th; cases hst; cases hf; exact .inr ⟨_, .c110, rfl⟩
  | c110 => cases th; cases hst; cases hf; exact .inr ⟨_, .c111, rfl⟩
  | c111 => cases th; cases hst; cases hf; exact .inr ⟨_, .c112, rfl⟩
  | c112 => exact .inr ⟨_, .c113,
      step_ref hst hf rfl rfl rfl rfl rfl rfl (evalRefRvalueV2_deref_ok rfl rfl rfl (ref_lock hA hM)) rfl (write_local hW rfl rfl)⟩
  | c113 => exact .inr ⟨_, .c300,
      step_call (b := Captured.body_3) hst hf hW hA hM rfl rfl rfl rfl rfl rfl⟩
  | c120 r => cases th; cases hst; cases hf; cases r with
    | false => exact .inr ⟨_, .c140, rfl⟩
    | true => exact .inr ⟨_, .c130, rfl⟩
  | c130 => cases th; cases hst; cases hf; exact .inr ⟨_, .c131, rfl⟩
  | c131 => cases th; cases hst; cases hf; exact .inr ⟨_, .c132, rfl⟩
  | c132 => cases th; cases hst; cases hf; exact .inr ⟨_, .c133, rfl⟩
  | c133 => cases th; cases hst; cases hf; exact .inr ⟨_, .c134, rfl⟩
  | c134 => cases th; cases hst; cases hf; exact .inr ⟨_, .c135, rfl⟩
  | c135 => cases th; cases hst; cases hf; exact .inr ⟨_, .c010, rfl⟩
  | c140 => cases th; cases hst; cases hf; exact .inr ⟨_, .c141, rfl⟩
  | c141 => cases th; cases hst; cases hf; exact .inr ⟨_, .c142, rfl⟩
  | c142 => cases th; cases hst; cases hf; exact .inr ⟨_, .c150, rfl⟩
  | c150 => cases th; cases hst; cases hf; exact .inr ⟨_, .c151, rfl⟩
  | c151 => cases th; cases hst; cases hf; exact .inr ⟨_, .c152, rfl⟩
  | c152 => cases th; cases hst; cases hf; exact .inr ⟨_, .c153, rfl⟩
  | c153 => cases th; cases hst; cases hf; exact .inr ⟨_, .c110, rfl⟩
  | c200 => cases th; cases hst; cases hf; exact .inr ⟨_, .c201, rfl⟩
  | c201 => cases th; cases hst; cases hf; exact .inr ⟨_, .c202, rfl⟩
  | c202 => exact .inr ⟨_, .c203,
      step_ref hst hf rfl rfl rfl rfl rfl rfl (ref_field0 hA hM rfl rfl) rfl (write_local rfl rfl rfl)⟩
  | c203 => cases th; cases hst; cases hf; exact .inr ⟨_, .c204, rfl⟩
  | c204 => cases th; cases hst; cases hf; exact .inr ⟨_, .c205, rfl⟩
  | c205 => exact .inl .store
  | c210 => cases th; cases hst; cases hf; exact .inr ⟨_, .c211, rfl⟩
  | c211 => cases th; cases hst; cases hf; exact .inr ⟨_, .c212, rfl⟩
  | c212 => cases th; cases hst; cases hf; exact .inr ⟨_, .c213, rfl⟩
  | c213 => cases th; cases hst; cases hf; exact .inr ⟨_, .c214, rfl⟩
  | c214 => cases th; cases hst; cases hf; exact .inr ⟨_, .c030, rfl⟩
  | c300 => cases th; cases hst; cases hf; exact .inr ⟨_, .c301, rfl⟩
  | c301 => cases th; cases hst; cases hf; exact .inr ⟨_, .c302, rfl⟩
  | c302 => cases th; cases hst; cases hf; exact .inr ⟨_, .c303, rfl⟩
  | c303 => exact .inr ⟨_, .c304,
      step_ref hst hf rfl rfl rfl rfl rfl rfl (ref_field0 hA hM rfl rfl) rfl (write_local rfl rfl rfl)⟩
  | c304 => cases th; cases hst; cases hf; exact .inr ⟨_, .c305, rfl⟩
  | c305 => cases th; cases hst; cases hf; exact .inr ⟨_, .c306, rfl⟩
  | c306 => cases th; cases hst; cases hf; exact .inr ⟨_, .c307, rfl⟩
  | c307 => cases th; cases hst; cases hf; exact .inr ⟨_, .c308, rfl⟩
  | c308 => exact .inl .cas
  | c310 r => exact .inl (.borrow r)
  | c311 r i => cases th; cases hst; cases hf; cases r <;> exact .inr ⟨_, .c312 _ _, rfl⟩
  | c312 r i => cases th; cases hst; cases hf; cases r <;> exact .inr ⟨_, .c313 _ _, rfl⟩
  | c313 r i => cases th; cases hst; cases hf; cases r <;> exact .inr ⟨_, .c314 _ _, rfl⟩
  | c314 r i => exact .inl (.test r i)
  | c320 r i => exact .inl (.free r i)
  | c321 r => cases th; cases hst; cases hf; cases r <;> exact .inr ⟨_, .c322 _, rfl⟩
  | c322 r => cases th; cases hst; cases hf; cases r <;> exact .inr ⟨_, .c120 _, rfl⟩
end

/-! ## Happens-before clocks -/

/-- Pointwise order of vector clocks. -/
def HLe (c d : HbClock) : Prop := ∀ t, hbGet c t ≤ hbGet d t

theorem hget_nil : ∀ t, hbGet [] t = 0 := fun t => by cases t <;> rfl

theorem hle_of : ∀ {c d}, hbLe c d = true → HLe c d
  | [], _, _, t => by rw [hget_nil]; exact Nat.zero_le _
  | x :: xs, [], h, t => by
    have h1 := nat_eq_of_beq (Anneal.InitLemmas.bool_and_left h)
    have h2 := Anneal.InitLemmas.bool_and_right h
    cases t with
    | zero => exact Nat.le_of_eq h1
    | succ t => have h := hle_of (c := xs) (d := []) h2 t; rw [hget_nil] at h ⊢; exact h
  | x :: xs, y :: ys, h, t => by
    have h1 := Nat.le_of_ble_eq_true (Anneal.InitLemmas.bool_and_left h)
    have h2 := Anneal.InitLemmas.bool_and_right h
    cases t with
    | zero => exact h1
    | succ t => exact hle_of (c := xs) (d := ys) h2 t

theorem of_hle : ∀ {c d}, HLe c d → hbLe c d = true
  | [], _, _ => rfl
  | x :: xs, [], h => by
    have h1 : x = 0 := Nat.le_zero.mp (h 0)
    have h2 := of_hle (c := xs) (d := []) fun t => by
      have h := h (t + 1); rw [hget_nil] at h ⊢; exact h
    change (Nat.beq x 0 && hbLe xs []) = true
    rw [h1, h2]; rfl
  | x :: xs, y :: ys, h => by
    have h2 := of_hle (c := xs) (d := ys) fun t => h (t + 1)
    change (Nat.ble x y && hbLe xs ys) = true
    rw [show Nat.ble x y = true from nat_ble_true (h 0), h2]; rfl

theorem hget_set : ∀ c t v u, hbGet (hbSet c t v) u = if Nat.beq t u then v else hbGet c u
  | [], 0, v, 0 => rfl
  | [], 0, v, u + 1 => by change hbGet [] u = hbGet [] (u + 1); rw [hget_nil, hget_nil]
  | [], t + 1, v, 0 => rfl
  | [], t + 1, v, u + 1 => by
    change hbGet (hbSet [] t v) u = _
    rw [hget_set [] t v u, hget_nil, hget_nil]; rfl
  | _ :: _, 0, v, 0 => rfl
  | _ :: _, 0, v, u + 1 => rfl
  | _ :: _, t + 1, v, 0 => rfl
  | _ :: xs, t + 1, v, u + 1 => hget_set xs t v u

theorem hget_join : ∀ c d u, hbGet (hbJoin c d) u = Nat.max (hbGet c u) (hbGet d u)
  | [], d, u => by rw [hget_nil]; exact (Nat.zero_max _).symm
  | x :: xs, [], u => by rw [hget_nil]; exact (Nat.max_zero _).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: xs, _ :: ys, u + 1 => hget_join xs ys u

theorem hle_refl (c) : HLe c c := fun _ => Nat.le_refl _
theorem hle_trans {c d e} (h : HLe c d) (h' : HLe d e) : HLe c e :=
  fun t => Nat.le_trans (h t) (h' t)
theorem hle_join_left (c d) : HLe c (hbJoin c d) := fun t => by
  rw [hget_join]; exact Nat.le_max_left _ _
theorem hle_join_right (c d) : HLe d (hbJoin c d) := fun t => by
  rw [hget_join]; exact Nat.le_max_right _ _
theorem hle_tick (c t) : HLe c (hbTick c t) := fun u => by
  unfold hbTick
  rw [hget_set]
  cases e : Nat.beq t u with
  | true => rw [nat_eq_of_beq e]; exact Nat.le_succ _
  | false => exact Nat.le_refl _
theorem hle_set {c H t} (h : HLe c H) : HLe (hbSet c t (hbGet H t)) H := fun u => by
  rw [hget_set]
  cases e : Nat.beq t u with
  | true => rw [nat_eq_of_beq e]; exact Nat.le_refl _
  | false => exact h u

/-! ## Non-atomic accesses to bytes without atomic history -/

/-- Everything recorded on the byte happens before `H`, and no atomic access
is recorded. -/
def CellLe (H : HbClock) (c : MemoryCellClocks) : Prop :=
  c.naWrite.2 ≤ hbGet H c.naWrite.1 ∧ HLe c.naRead H ∧ c.atomicOps = none

def RangeLe (H : HbClock) (off sz : Nat) (E : AllocConcExtra) : Prop :=
  ∀ b, off ≤ b → b < off + sz → CellLe H (getCellClock E b)

theorem range_mono {H H' off sz E} (h : HLe H H') (hR : RangeLe H off sz E) :
    RangeLe H' off sz E := fun b h1 h2 =>
  let ⟨a, b, c⟩ := hR b h1 h2
  ⟨Nat.le_trans a (h _), hle_trans b h, c⟩

theorem cell_get_set (E : AllocConcExtra) (b b' : Nat) (c : MemoryCellClocks) :
    getCellClock (setCellClock E b c) b' = if Nat.beq b b' then c else getCellClock E b' := by
  unfold getCellClock setCellClock
  dsimp only [List.find?]
  cases e : Nat.beq b b' with
  | true => rfl
  | false =>
    dsimp only
    rw [List.find?_filter]
    rw [show (fun a : Nat × MemoryCellClocks => decide ((!Nat.beq a.1 b) = true ∧ Nat.beq a.1 b' = true)) =
      (fun a => Nat.beq a.1 b') from funext fun a => by
        cases h : Nat.beq a.1 b' with
        | false => cases Nat.beq a.1 b <;> rfl
        | true =>
          cases h2 : Nat.beq a.1 b with
          | false => rfl
          | true => rw [← nat_eq_of_beq h2, h] at e; cases e]
    rfl

/-- `E'` differs from `E` only in the cells of `[off, off + sz)`, which still
satisfy `RangeLe`. -/
structure Touch (H : HbClock) (off sz : Nat) (E E' : AllocConcExtra) : Prop where
  id : E'.allocId = E.allocId
  range : RangeLe H off sz E'
  other : ∀ b, b < off ∨ off + sz ≤ b → getCellClock E' b = getCellClock E b

theorem touch_trans {H off sz E E' E''} (h : Touch H off sz E E') (h' : Touch H off sz E' E'') :
    Touch H off sz E E'' :=
  ⟨h'.id.trans h.id, h'.range, fun b hb => (h'.other b hb).trans (h.other b hb)⟩

/-- A loop whose body replaces one cell at a time by a `CellLe` cell. -/
theorem loop_ok {H off sz} {f : Nat → AllocConcExtra → Except FaultKind AllocConcExtra}
    (hf : ∀ E b, off ≤ b → b < off + sz → RangeLe H off sz E →
      ∃ c, f b E = .ok (setCellClock E b c) ∧ CellLe H c) :
    ∀ n b E, off ≤ b → b + n ≤ off + sz → RangeLe H off sz E →
      ∃ E', natLoop f b n E = .ok E' ∧ Touch H off sz E E' ∧ E'.atomicPools = E.atomicPools
  | 0, _, E, _, _, hC => ⟨E, rfl, ⟨rfl, hC, fun _ _ => rfl⟩, rfl⟩
  | n + 1, b, E, h1, h2, hC => by
    have hb : b < off + sz := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos n)) h2
    let ⟨c, hF, hc⟩ := hf E b h1 hb hC
    have hT : Touch H off sz E (setCellClock E b c) := ⟨rfl, fun x hx hx' => by
      rw [cell_get_set]
      cases Nat.beq b x with
      | true => exact hc
      | false => exact hC x hx hx', fun x hx => by
      rw [cell_get_set]
      cases e : Nat.beq b x with
      | true =>
        rw [← nat_eq_of_beq e] at hx
        cases hx with
        | inl hx => exact absurd h1 (Nat.not_le_of_lt hx)
        | inr hx => exact absurd hb (Nat.not_lt_of_le hx)
      | false => rfl⟩
    let ⟨E', hL, hT', hP⟩ := loop_ok hf n (b + 1) _
      (Nat.le_trans h1 (Nat.le_succ b))
      (by rw [Nat.add_assoc, Nat.add_comm 1 n]; exact h2) hT.range
    refine ⟨E', ?_, touch_trans hT hT', hP⟩
    unfold natLoop
    rw [hF]; exact hL

theorem na_read {tid H off sz o' n E} (h : RangeLe H off sz E) (h1 : off ≤ o')
    (h2 : o' + n ≤ off + sz) : ∃ E', applyNaReadRange tid H o' n E = .ok E' ∧
      Touch H off sz E E' ∧ E'.atomicPools = E.atomicPools := by
  unfold applyNaReadRange
  refine loop_ok (fun E b hb hb' hC => ?_) n o' E h1 h2 h
  let ⟨c1, c2, c3⟩ := hC b hb hb'
  refine ⟨{ getCellClock E b with
    naRead := hbSet (getCellClock E b).naRead tid (hbGet H tid) }, ?_, c1, hle_set c2, c3⟩
  dsimp only
  rw [c3]
  unfold hbPairLe
  rw [nat_ble_true c1]; rfl

theorem na_write {tid H off sz E} (h : RangeLe H off sz E) :
    ∃ E', applyNaWriteRange tid H off sz E = .ok (removeOverlappingPools E' off sz) ∧
      Touch H off sz E E' ∧ E'.atomicPools = E.atomicPools := by
  let ⟨E', hL, hT, hP⟩ := loop_ok (H := H) (off := off) (sz := sz) (f := fun b ex =>
    let cell := getCellClock ex b
    let atomicOk := match cell.atomicOps with
      | none => true | some ao => hbLe ao.writeVec H && hbLe ao.readVec H
    if !hbPairLe cell.naWrite H || !hbLe cell.naRead H || !atomicOk then
      .error .undefined
    else .ok (setCellClock ex b
      { naWrite := (tid, hbGet H tid), naRead := [], atomicOps := none }))
    (fun E b hb hb' hC => by
      let ⟨c1, c2, c3⟩ := hC b hb hb'
      refine ⟨{ naWrite := (tid, hbGet H tid), naRead := [], atomicOps := none }, ?_,
        Nat.le_refl _, fun t => by rw [hget_nil]; exact Nat.zero_le _, rfl⟩
      dsimp only
      rw [c3, of_hle c2]
      unfold hbPairLe
      rw [nat_ble_true c1]; rfl) sz off E (Nat.le_refl _) (Nat.le_refl _) h
  refine ⟨E', ?_, hT, hP⟩
  exact congrArg (fun r : Except FaultKind AllocConcExtra => match r with
    | .error k => Except.error k
    | .ok ex' => .ok (removeOverlappingPools ex' off sz)) hL

/-- Pools away from the accessed bytes survive a non-atomic write. -/
theorem pool_remove {E : AllocConcExtra} {off sz o n : Nat}
    (h : rangeOverlaps o n off sz = false) :
    findPool (removeOverlappingPools E off sz) o n = findPool E o n := by
  unfold findPool removeOverlappingPools
  dsimp only
  rw [List.find?_filter]
  refine congrArg (fun f => E.atomicPools.find? f) (funext fun q => ?_)
  cases h1 : Nat.beq q.off o with
  | false => cases (!rangeOverlaps q.off q.size off sz) <;> rfl
  | true =>
    cases h2 : Nat.beq q.size n with
    | false => cases (!rangeOverlaps q.off q.size off sz) <;> rfl
    | true => rw [nat_eq_of_beq h1, nat_eq_of_beq h2, h]; rfl
/-! ## The non-atomic steps that change memory -/

/-- Bytes of the compare-exchange result `R ok`. -/
abbrev resB (ok : Bool) : List AllocByte :=
  cond ok [.init 0 none, .init 0 none] [.init 1 none, .init 1 none]

abbrev resTy : MirTy := Captured.ty_5

/-- The stack allocation `i` with bytes `bs`. -/
abbrev stk (i : AllocId) (bs : List AllocByte) : Allocation :=
  { allocId := i, alignLog2 := 0, mutability := .mut, bytes := bs, live := true }

/-- Memory with the next allocation added. -/
abbrev grow (m : MemoryState) (bs : List AllocByte) : MemoryState :=
  { m with nextAllocId := m.nextAllocId + 1
           allocations := m.allocations ++ [stk m.nextAllocId bs] }

theorem find_append : ∀ {xs : List Allocation} {i x}, findAllocation i xs = none →
    x.allocId = i → findAllocation i (xs ++ [x]) = some x
  | [], i, x, _, h => by
    change (if Nat.beq x.allocId i then some x else none) = _
    rw [h, nat_beq_refl]; rfl
  | y :: ys, i, x, h, hx => by
    unfold findAllocation at h
    change (if Nat.beq y.allocId i then some y else findAllocation i (ys ++ [x])) = _
    cases e : Nat.beq y.allocId i with
    | true => rw [e] at h; cases h
    | false => rw [e] at h; exact find_append h hx

theorem find_append_old : ∀ {xs : List Allocation} {i x a}, findAllocation i xs = some a →
    findAllocation i (xs ++ [x]) = some a
  | [], _, _, _, h => by cases h
  | y :: ys, i, x, a, h => by
    unfold findAllocation at h
    change (if Nat.beq y.allocId i then some y else findAllocation i (ys ++ [x])) = _
    cases e : Nat.beq y.allocId i with
    | true => rw [e] at h; exact h
    | false => rw [e] at h; exact find_append_old h

theorem replace_append : ∀ {xs : List Allocation} {x x' : Allocation},
    findAllocation x'.allocId xs = none → x.allocId = x'.allocId →
    replaceAllocation x' (xs ++ [x]) = xs ++ [x']
  | [], x, x', _, h => by
    change (if Nat.beq x.allocId x'.allocId then [x'] else [x]) = _
    rw [h, nat_beq_refl]; rfl
  | y :: ys, x, x', h, hx => by
    unfold findAllocation at h
    change (if Nat.beq y.allocId x'.allocId then x' :: (ys ++ [x])
      else y :: replaceAllocation x' (ys ++ [x])) = _
    cases e : Nat.beq y.allocId x'.allocId with
    | true => rw [e] at h; cases h
    | false => rw [e] at h; exact congrArg (y :: ·) (replace_append h hx)

section
variable {p : PtrVal} {a : AllocId} {s : ConcurrentState} {tid : ThreadId} {th : ConcThreadState}

/-- The state after a step of thread `tid` with new memory and race metadata. -/
noncomputable def upd (s : ConcurrentState) (tid : Nat) (th : ConcThreadState)
    (m : MemoryState) (ex : List AllocConcExtra) (fs : List FrameState) : ConcurrentState :=
  { s with
    mem := m
    concExtras := syncExtrasWithMem m ex
    threads := Trusted.Concurrency.listSet s.threads tid
      (tickThreadHb (settleWaitEpisode { th with frames := fs, status := .active })) }

theorem promote {r} (hN : findAllocation s.mem.nextAllocId s.mem.allocations = none) :
    promoteLocalToMemory Captured.body_3.locals [N, V (.ptr p), N, V (R r), N, N, N] s.mem 3 =
      .ok (resTy, ⟨s.mem.nextAllocId, 0⟩,
        [N, V (.ptr p), N, L s.mem.nextAllocId, N, N, N], grow s.mem (resB r)) := by
  have hF := find_append (x := stk s.mem.nextAllocId [.uninit, .uninit]) hN rfl
  have hW : storeIndirectV2 (grow s.mem [.uninit, .uninit]) resTy ⟨s.mem.nextAllocId, 0⟩ (R r) =
      .ok (grow s.mem (resB r)) := by
    have h : writeBytes (grow s.mem [.uninit, .uninit]) ⟨s.mem.nextAllocId, 0⟩ 0 (resB r) =
        .ok (grow s.mem (resB r)) := by
      rw [writeBytes_nonempty_ok_of_alloc (by cases r <;> rfl) hF rfl rfl
        (by cases r <;> rfl) rfl]
      have h := replace_append (x := stk s.mem.nextAllocId [.uninit, .uninit])
        (x' := stk s.mem.nextAllocId (resB r)) hN rfl
      cases r <;> exact congrArg (fun as => Except.ok
        { s.mem with nextAllocId := s.mem.nextAllocId + 1, allocations := as }) h
    cases r <;> exact h
  change (match storeIndirectV2 (grow s.mem [.uninit, .uninit]) resTy
    ⟨s.mem.nextAllocId, 0⟩ (R r) with
    | .error k => Except.error k
    | .ok mem2 => .ok (resTy, (⟨s.mem.nextAllocId, 0⟩ : MemPlace),
        [N, V (.ptr p), N, L s.mem.nextAllocId, N, N, N], mem2)) = _
  rw [hW]

/-- A reference to the live stack allocation is valid. -/
theorem ref_loc {m : MemoryState} {i r} (hF : findAllocation i m.allocations = some (stk i (resB r))) :
    refValidInMem m .shared resTy (.ptr ⟨some i, UInt64.ofNat 0, .isize⟩) = .ok () := by
  rw [refValidInMem_ptr_eq m .shared resTy _ rfl]
  unfold refPtrBody
  dsimp only
  rw [show layoutOfTyV2 resTy = some ⟨2, 0⟩ from rfl]
  dsimp only
  rw [hF]
  cases r <;> rfl
end

/-- The `u64` value `k mod 2^64`. -/
abbrev u (k : Nat) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 (k % 2 ^ 64)⟩

theorem u_toNat (k : Nat) : (BitVec.ofNat 128 (k % 2 ^ 64)).toNat = k % 2 ^ 64 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

theorem u_lt (k : Nat) : (BitVec.ofNat 128 (k % 2 ^ 64)).toNat < 2 ^ 64 := by
  rw [u_toNat]; exact Nat.mod_lt _ (by decide)

theorem u_check (k : Nat) : checkValV2 (u k) u64 = true := by
  have h := checkVal_scalar_truncateBits .i64 false (BitVec.ofNat 128 (k % 2 ^ 64))
  rw [truncateBits_i64_ofNat_lt (Nat.mod_lt _ (by decide))] at h
  exact h

theorem u_succ (k : Nat) : evalBinOp .add (u k) (.scalar ⟨.i64, false, BitVec.ofNat 128 1⟩) =
    .ok (u (k + 1)) := by
  rw [evalBinOp_add_unsigned_eq .i64 (u_lt k) (by decide), u_toNat]
  exact congrArg (fun n => Except.ok (Val.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩))
    (Nat.mod_add_mod k (2 ^ 64) 1)

/-- The protected integer has value `k mod 2^64`. -/
def Data (al : Allocation) (o k : Nat) : Prop :=
  decodeValV2 profileV2TargetEndian u64 ((al.bytes.drop (o + 8)).take 8) = .ok (some (u k))

section
variable {p : PtrVal} {a : AllocId} {s : ConcurrentState} {tid : ThreadId} {th : ConcThreadState}

theorem step_borrow {r ex} (hN : findAllocation s.mem.nextAllocId s.mem.allocations = none)
    (hst : th.status = .active) (hf : th.frames = fT p 1 0 [N, V (.ptr p), N, V (R r), N, N, N])
    (hX : applyMemAccesses tid th.hbClocks.hbCur [⟨.read, s.mem.nextAllocId, 0, 2⟩]
      s.concExtras = .ok ex) :
    evalNonAtomicConcStepV2 P tid s th = .step (upd s tid th (grow s.mem (resB r)) ex
      (fT p 1 1 [N, V (.ptr p), Lp s.mem.nextAllocId, L s.mem.nextAllocId, N, N, N])) := by
  have hF := find_append (x := stk s.mem.nextAllocId (resB r)) hN rfl
  have hR : evalRefRvalueV2 Captured.body_3.locals [N, V (.ptr p), N, V (R r), N, N, N] s.mem
      (.ref .shared resTy) .shared ⟨3, []⟩ =
      .ok (.ptr ⟨some s.mem.nextAllocId, UInt64.ofNat 0, .isize⟩,
        [N, V (.ptr p), N, L s.mem.nextAllocId, N, N, N], grow s.mem (resB r)) := by
    unfold evalRefRvalueV2
    dsimp only
    rw [promote hN]
    change (match refValidInMem (grow s.mem (resB r)) .shared resTy
      (.ptr ⟨some s.mem.nextAllocId, UInt64.ofNat 0, .isize⟩) with
      | .error k => _
      | .ok () => _) = _
    rw [ref_loc hF]
  refine step_of hst hf rfl (accs := [⟨.read, s.mem.nextAllocId, 0, 2⟩]) ?_ hX rfl rfl
    (evalStepV2_assign_local_callers (body := Captured.body_3) (ty := .ref .shared resTy)
      rfl rfl rfl rfl hR (write_local rfl rfl rfl) rfl)
  change Except.ok (([] ++ (match evalRefRvalueV2 Captured.body_3.locals
    [N, V (.ptr p), N, V (R r), N, N, N] s.mem (.ref .shared resTy) .shared ⟨3, []⟩ with
    | .ok (v, _, mem1) => refValAccesses mem1 (.ref .shared resTy) v
    | .error _ => [])) ++ []) = _
  rw [hR]; rfl

theorem step_test {r i ex} (hF : findAllocation i s.mem.allocations = some (stk i (resB r)))
    (hst : th.status = .active) (hf : th.frames = fT p 1 4 [N, V (.ptr p), Lp i, L i, D, D, D])
    (hX : applyMemAccesses tid th.hbClocks.hbCur [⟨.read, i, 0, 2⟩] s.concExtras = .ok ex) :
    evalNonAtomicConcStepV2 P tid s th = .step (upd s tid th s.mem ex
      (fT p 2 0 [V (.bool r), V (.ptr p), N, L i, D, D, D])) := by
  refine step_of hst hf rfl (accs := [⟨.read, i, 0, 2⟩]) rfl hX rfl rfl (evalStepV2_coreCall_ok
    (typedArgs := [(.ref .shared resTy, .ptr ⟨some i, UInt64.ofNat 0, .isize⟩)])
    (resVal := .bool r) (m2 := s.mem) rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl)
  have hL : loadAdtRefVariantV2 s.mem .shared resTy ⟨some i, UInt64.ofNat 0, .isize⟩ =
      .ok (cond r 0 1) := by
    unfold loadAdtRefVariantV2
    rw [ref_loc hF]
    dsimp only
    unfold loadIndirectV2
    rw [show layoutOfTyV2 resTy = some ⟨2, 0⟩ from rfl]
    dsimp only
    rw [readBytes_ok_of_alloc (a := stk i (resB r)) hF rfl (by cases r <;> rfl) rfl]
    cases r <;> rfl
  have h : execCoreContractOpInfallible s.mem (.resultIsOk .bool .bool)
      [(.ref .shared resTy, .ptr ⟨some i, UInt64.ofNat 0, .isize⟩)] .bool =
      .ok (.bool r, s.mem) := by
    change (match loadAdtRefVariantV2 s.mem .shared resTy ⟨some i, UInt64.ofNat 0, .isize⟩ with
      | .error k => Except.error k | .ok i => .ok (Val.bool (Nat.beq i 0), s.mem)) = _
    rw [hL]; cases r <;> rfl
  change (match execCoreContractOpInfallible s.mem (.resultIsOk .bool .bool)
      [(.ref .shared resTy, .ptr ⟨some i, UInt64.ofNat 0, .isize⟩)] .bool with
    | .ok (v, m) => CoreCallOutcome.ok v m
    | .error k => .fault k) = _
  rw [h]

/-- Memory after the stack allocation `i` is freed. -/
noncomputable abbrev freed (m : MemoryState) (i : AllocId) (bs : List AllocByte) : MemoryState :=
  { m with allocations := replaceAllocation { stk i bs with live := false } m.allocations }

theorem step_free {r i ex} (hF : findAllocation i s.mem.allocations = some (stk i (resB r)))
    (hst : th.status = .active)
    (hf : th.frames = fT p 2 0 [V (.bool r), V (.ptr p), N, L i, D, D, D])
    (hX : applyMemAccesses tid th.hbClocks.hbCur [⟨.dealloc, i, 0, 2⟩] s.concExtras = .ok ex) :
    evalNonAtomicConcStepV2 P tid s th = .step (upd s tid th (freed s.mem i (resB r)) ex
      (fT p 2 1 [V (.bool r), V (.ptr p), N, D, D, D, D])) := by
  refine step_of hst hf rfl (accs := [⟨.dealloc, i, 0, 2⟩]) ?_ hX rfl rfl
    (evalStepV2_stmt_callers (body := Captured.body_3) (f' :=
      { defId := 3, blockIdx := 2, stmtIdx := 1
        locals := [V (.bool r), V (.ptr p), N, D, D, D, D]
        retDst? := some ⟨3, []⟩, retTarget? := some 2 }) rfl rfl rfl ?_)
  · change Except.ok (match findAllocation i s.mem.allocations with
      | some a => [(⟨.dealloc, i, 0, a.bytes.length⟩ : MemAccess)]
      | none => []) = _
    rw [hF]; cases r <;> rfl
  · have h : deallocateStack s.mem ⟨i, 0⟩ = .ok (freed s.mem i (resB r)) := by
      unfold deallocateStack
      dsimp only
      rw [hF]; rfl
    change (match deallocateStack s.mem ⟨i, 0⟩ with
      | .error k => _
      | .ok mem1 => _) = _
    rw [h]

theorem step_fin (hst : th.status = .active)
    (hf : th.frames = fB p 3 3 [U, V (.ptr p), D, D, D, D, D, D, D]) :
    ∃ o, evalNonAtomicConcStepV2 P tid s th = .step (next s tid th [] (.finished o)) := by
  cases th; cases hst; cases hf; exact ⟨_, rfl⟩

/-- Memory after `bs` is written to the protected integer. -/
noncomputable abbrev wrote (m : MemoryState) (al : Allocation) (o : Nat) (bs : List AllocByte) : MemoryState :=
  let al' := { al with bytes := al.bytes.take (o + 8) ++ bs ++ al.bytes.drop (o + 8 + bs.length) }
  { m with allocations := replaceAllocation al' m.allocations }

theorem step_incr {ex al k bs} (hO : p.offsetBytes.toNat + 16 < 2 ^ 64)
    (hF : findAllocation a s.mem.allocations = some al) (hL : al.live = true)
    (hM : al.mutability = .mut) (hB : p.offsetBytes.toNat + 16 ≤ al.bytes.length)
    (hAl : isAligned al p.offsetBytes.toNat 3 = true) (hD : Data al p.offsetBytes.toNat k)
    (hE : encodeValV2 profileV2TargetEndian u64 (u (k + 1)) = .ok bs) (hbs : bs.length = 8)
    (hst : th.status = .active)
    (hf : th.frames = fB p 2 1 [U, V (.ptr p), D, D, U, F p a 8, D, D, D])
    (hX : applyMemAccesses tid th.hbClocks.hbCur [⟨.read, a, p.offsetBytes.toNat + 8, 8⟩,
      ⟨.write, a, p.offsetBytes.toNat + 8, 8⟩] s.concExtras = .ok ex) :
    evalNonAtomicConcStepV2 P tid s th = .step (upd s tid th
      (wrote s.mem al p.offsetBytes.toNat bs) ex
      (fB p 2 2 [U, V (.ptr p), D, D, U, F p a 8, D, D, D])) := by
  have h8 := fld_toNat (p := p) (a := a) (k := 8) hO (by decide)
  have hLoad : loadIndirectV2 s.mem u64 ⟨a, (fld p a 8).offsetBytes.toNat⟩ = .ok (some (u k)) := by
    unfold loadIndirectV2
    rw [show layoutOfTyV2 u64 = some ⟨8, 3⟩ from rfl]
    dsimp only
    rw [h8, readBytes_ok_of_alloc (a := al) hF hL (nat_ble_true hB) (aligned_add hAl)]
    exact hD
  have hStore : storeIndirectV2 s.mem u64 ⟨a, (fld p a 8).offsetBytes.toNat⟩ (u (k + 1)) =
      .ok (wrote s.mem al p.offsetBytes.toNat bs) := by
    unfold storeIndirectV2
    rw [show layoutOfTyV2 u64 = some ⟨8, 3⟩ from rfl]
    dsimp only
    rw [hE]
    dsimp only
    rw [h8, writeBytes_nonempty_ok_of_alloc (a := al) (by rw [hbs]; rfl) hF hL hM
      (by rw [hbs]; exact nat_ble_true hB) (aligned_add hAl)]
  have hRd : evalRvalueV2 Captured.body_0.locals [U, V (.ptr p), D, D, U, F p a 8, D, D, D] s.mem
      u64 (.binaryOp .add (.copy ⟨5, [.deref]⟩)
        (.constant ⟨u64, .scalar (BitVec.ofNat 128 1)⟩)) [] =
      .ok (u (k + 1), [U, V (.ptr p), D, D, U, F p a 8, D, D, D], s.mem) := by
    have h : evalPrimitiveOperandV2 Captured.body_0.locals
        [U, V (.ptr p), D, D, U, F p a 8, D, D, D] s.mem (.copy ⟨5, [.deref]⟩) =
        .ok (u k, [U, V (.ptr p), D, D, U, F p a 8, D, D, D], s.mem) := by
      unfold evalPrimitiveOperandV2 evalOperandToSlotV2
      dsimp only
      rw [show readPlaceV2 Captured.body_0.locals [U, V (.ptr p), D, D, U, F p a 8, D, D, D]
        s.mem false ⟨5, [.deref]⟩ = .ok (u64, some (u k), _, s.mem) from by
          change (match loadIndirectV2 s.mem u64 ⟨a, (fld p a 8).offsetBytes.toNat⟩ with
            | .error k => Except.error k
            | .ok optVal => _) = _
          rw [hLoad]]
      rfl
    unfold evalRvalueV2
    dsimp only
    rw [h]
    change (match evalBinOp .add (u k) (.scalar ⟨.i64, false, BitVec.ofNat 128 1⟩) with
      | .error k => _
      | .ok res => _) = _
    rw [u_succ]
  refine step_of hst hf rfl (accs := [⟨.read, a, p.offsetBytes.toNat + 8, 8⟩,
      ⟨.write, a, p.offsetBytes.toNat + 8, 8⟩]) ?_ hX rfl rfl
    (evalStepV2_stmt_callers (body := Captured.body_0) (f' :=
      { defId := 0, blockIdx := 2, stmtIdx := 2
        locals := [U, V (.ptr p), D, D, U, F p a 8, D, D, D] }) rfl rfl rfl ?_)
  · rw [← h8]; rfl
  · unfold evalStatementV2
    dsimp only
    rw [show placeStaticTyV2 Captured.body_0.locals ⟨5, [.deref]⟩ = some u64 from rfl]
    dsimp only
    rw [show resolvePlaceDestV2 Captured.body_0.locals [U, V (.ptr p), D, D, U, F p a 8, D, D, D]
      s.mem ⟨5, [.deref]⟩ u64 = .ok (.deref u64 ⟨8, 3⟩ (fld p a 8)) from rfl]
    dsimp only
    rw [show Captured.body_0.vtables = [] from rfl, hRd]
    dsimp only
    rw [writePlaceDestV2_deref_ok (u_check _) rfl hF hL hM hStore]
    dsimp only
    rw [show checkAssignCopyHazardV2 Captured.body_0.locals
      [U, V (.ptr p), D, D, U, F p a 8, D, D, D] s.mem (.deref u64 ⟨8, 3⟩ (fld p a 8)) u64
      (.binaryOp .add (.copy ⟨5, [.deref]⟩) (.constant ⟨u64, .scalar (BitVec.ofNat 128 1)⟩)) =
      .ok () from rfl]
end

/-! ## Timestamps: `¬ b < a` is a total preorder -/

abbrev Le (a b : DenseTime) : Prop := DenseTime.lt b a = false

theorem ff {P : Prop} {b : Bool} (h : b = false) (e : b = true) : P := by
  rw [e] at h; cases h

theorem pos_irrefl : ∀ a, PosDyadic.lt a a = false
  | .mid => rfl
  | .left a => pos_irrefl a
  | .right a => pos_irrefl a

theorem pos_trans : ∀ a b c, PosDyadic.lt b a = false → PosDyadic.lt c b = false →
    PosDyadic.lt c a = false := by
  intro a
  induction a with
  | mid => intro b c h1 h2; cases b <;> cases c <;> first | rfl | exact ff h1 rfl | exact ff h2 rfl
  | left a ih =>
    intro b c h1 h2
    cases b <;> cases c <;> first | rfl | exact ih _ _ h1 h2 | exact ff h1 rfl | exact ff h2 rfl
  | right a ih =>
    intro b c h1 h2
    cases b <;> cases c <;> first | rfl | exact ih _ _ h1 h2 | exact ff h1 rfl | exact ff h2 rfl

theorem pos_asymm : ∀ a b, PosDyadic.lt a b = true → PosDyadic.lt b a = false := by
  intro a
  induction a with
  | mid => intro b h; cases b <;> first | rfl | cases h
  | left a ih => intro b h; cases b <;> first | rfl | exact ih _ h | cases h
  | right a ih => intro b h; cases b <;> first | rfl | exact ih _ h | cases h

theorem pos_total : ∀ a b, PosDyadic.lt b a = false →
    (PosDyadic.lt a b || PosDyadic.beq a b) = true := by
  intro a
  induction a with
  | mid => intro b h; cases b <;> first | rfl | cases h
  | left a ih => intro b h; cases b <;> first | rfl | exact ih _ h | cases h
  | right a ih => intro b h; cases b <;> first | rfl | exact ih _ h | cases h

theorem pos_step : ∀ a, PosDyadic.lt a (.right a) = true
  | .mid => rfl
  | .left _ => rfl
  | .right a => pos_step a

theorem le_refl : ∀ a, Le a a
  | .bot => rfl
  | .pos a => pos_irrefl a

theorem le_trans {a b c : DenseTime} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact pos_trans _ _ _ h1 h2 | cases h1 | cases h2

theorem le_of_lt {a b : DenseTime} (h : DenseTime.lt a b = true) : Le a b := by
  cases a <;> cases b <;> first | rfl | exact pos_asymm _ _ h | cases h

theorem bot_le : ∀ a, Le .bot a
  | .bot => rfl
  | .pos _ => rfl

theorem le_total {a b : DenseTime} (h : Le a b) : DenseTime.le a b = true := by
  cases a <;> cases b <;> first | rfl | exact pos_total _ _ h | cases h

theorem lt_step : ∀ a, DenseTime.lt a (DenseTime.stepRight a) = true
  | .bot => rfl
  | .pos a => pos_step a

theorem le_max_left (a b : DenseTime) : Le a (DenseTime.max a b) := by
  unfold DenseTime.max
  cases h : DenseTime.lt a b with
  | true => exact le_of_lt h
  | false => exact le_refl a

theorem le_max_right (a b : DenseTime) : Le b (DenseTime.max a b) := by
  unfold DenseTime.max
  cases h : DenseTime.lt a b with
  | true => exact le_refl b
  | false => exact h

theorem max_le {a b c : DenseTime} (ha : Le a c) (hb : Le b c) :
    Le (DenseTime.max a b) c := by
  unfold DenseTime.max
  cases DenseTime.lt a b with
  | true => exact hb
  | false => exact ha

theorem addr_eq {a b : AllocAddr} (h : allocAddrBeq a b = true) : a = b := by
  cases a; cases b
  have h1 := nat_eq_of_beq (Anneal.InitLemmas.bool_and_left h)
  have h2 := nat_eq_of_beq (Anneal.InitLemmas.bool_and_right h)
  dsimp only at h1 h2
  rw [h1, h2]

theorem view_set {addr k : AllocAddr} {t M : DenseTime} (ht : k = addr → Le t M) :
    ∀ v : MoView, Le (moViewGet v addr) M → Le (moViewGet (moViewSet v k t) addr) M
  | [], _ => by
    unfold moViewSet moViewGet moViewGet
    cases e : allocAddrBeq k addr with
    | true => exact max_le (ht (addr_eq e)) (bot_le _)
    | false => exact bot_le _
  | (k', old) :: rest, h => by
    unfold moViewGet at h
    unfold moViewSet
    cases e' : allocAddrBeq k' k with
    | true =>
      change Le (moViewGet ((k', DenseTime.max old t) :: moViewSet rest k t) addr) M
      unfold moViewGet
      cases e : allocAddrBeq k' addr with
      | true =>
        rw [e] at h
        change Le (DenseTime.max old (moViewGet rest addr)) M at h
        exact max_le (max_le (le_trans (le_max_left _ _) h)
          (ht ((addr_eq e').symm.trans (addr_eq e))))
          (view_set ht rest (le_trans (le_max_right _ _) h))
      | false => rw [e] at h; exact view_set ht rest h
    | false =>
      change Le (moViewGet ((k', old) :: moViewSet rest k t) addr) M
      unfold moViewGet
      cases e : allocAddrBeq k' addr with
      | true =>
        rw [e] at h
        change Le (DenseTime.max old (moViewGet rest addr)) M at h
        exact max_le (le_trans (le_max_left _ _) h)
          (view_set ht rest (le_trans (le_max_right _ _) h))
      | false => rw [e] at h; exact view_set ht rest h

theorem view_join {addr : AllocAddr} {M : DenseTime} : ∀ v w : MoView,
    Le (moViewGet v addr) M → Le (moViewGet w addr) M → Le (moViewGet (moViewJoin v w) addr) M
  | [], _, _, h => h
  | (k, t) :: rest, w, h, h' => by
    unfold moViewGet at h
    refine view_join rest (moViewSet w k t) ?_ (view_set (fun e => ?_) w h')
    · cases e : allocAddrBeq k addr with
      | true =>
        rw [e] at h
        exact le_trans (le_max_right _ _) (show Le (DenseTime.max t (moViewGet rest addr)) M from h)
      | false => rw [e] at h; exact h
    · rw [show allocAddrBeq k addr = true from by
        subst e; change (Nat.beq _ _ && Nat.beq _ _) = true; rw [nat_beq_refl, nat_beq_refl]; rfl] at h
      exact le_trans (le_max_left _ _) (show Le (DenseTime.max t (moViewGet rest addr)) M from h)

/-! ## The message pool -/

theorem le_pool : ∀ {ms : List AtomicMsgInterval} {m}, m ∈ ms → Le m.toTs (maxPoolToTs ms)
  | _ :: _, _, .head _ => le_max_left _ _
  | _ :: _, _, .tail _ h => le_trans (le_pool h) (le_max_right _ _)

theorem pool_le_append (n : AtomicMsgInterval) : ∀ ms,
    Le (maxPoolToTs ms) (maxPoolToTs (ms ++ [n]))
  | [] => bot_le _
  | _ :: ms => max_le (le_max_left _ _)
      (le_trans (pool_le_append n ms) (le_max_right _ _))

/-- Some message carries the largest timestamp of a nonempty pool. -/
theorem pool_top : ∀ ms : List AtomicMsgInterval, ms ≠ [] →
    ∃ i m, listGet? ms i = some m ∧ m.toTs = maxPoolToTs ms
  | [], h => absurd rfl h
  | m :: ms, _ => by
    cases e : DenseTime.lt m.toTs (maxPoolToTs ms) with
    | false =>
      refine ⟨0, m, rfl, ?_⟩
      change _ = if DenseTime.lt m.toTs (maxPoolToTs ms) then _ else _
      rw [e]; rfl
    | true =>
      have hne : ms ≠ [] := fun h => by
        rw [h] at e; cases h' : m.toTs <;> rw [h'] at e <;> cases e
      let ⟨i, m', h1, h2⟩ := pool_top ms hne
      refine ⟨i + 1, m', h1, ?_⟩
      change _ = if DenseTime.lt m.toTs (maxPoolToTs ms) then _ else _
      rw [e]; exact h2

theorem disjoint_top {ms : List AtomicMsgInterval} {t : DenseTime} :
    disjointFromPool (maxPoolToTs ms) t ms = true := by
  unfold disjointFromPool
  refine List.all_eq_true.mpr fun m hm => ?_
  unfold intervalsOverlap
  rw [show DenseTime.lt (maxPoolToTs ms) m.toTs = false from le_pool hm]; rfl

theorem get_mem : ∀ {α} {xs : List α} {i x}, listGet? xs i = some x → x ∈ xs
  | _, [], _, _, h => by cases h
  | _, _ :: _, 0, _, h => by cases h; exact .head _
  | _, _ :: _, _ + 1, _, h => .tail _ (get_mem h)

theorem get_set : ∀ {α} {xs : List α} {i j v x}, listGet? (Trusted.Concurrency.listSet xs i v) j = some x →
    x = v ∨ listGet? xs j = some x
  | _, [], _, _, _, _, h => by cases h
  | _, _ :: _, 0, 0, _, _, h => by cases h; exact .inl rfl
  | _, _ :: _, 0, _ + 1, _, _, h => .inr h
  | _, _ :: _, _ + 1, 0, _, _, h => .inr h
  | _, _ :: xs, i + 1, j + 1, _, _, h => get_set (xs := xs) h

theorem find_map {aid} {f : Allocation → Allocation} (hf : ∀ a, (f a).allocId = a.allocId) :
    ∀ {xs a}, findAllocation aid xs = some a → findAllocation aid (xs.map f) = some (f a)
  | [], _, h => by cases h
  | x :: xs, a, h => by
    unfold findAllocation at h
    change (if Nat.beq (f x).allocId aid then some (f x) else findAllocation aid (xs.map f)) = _
    rw [hf]
    cases e : Nat.beq x.allocId aid with
    | true => rw [e] at h; cases h; rfl
    | false => rw [e] at h; exact find_map hf h

theorem find_id : ∀ {xs : List Allocation} {i : AllocId} {a : Allocation},
    findAllocation i xs = some a → a.allocId = i
  | [], _, _, h => by cases h
  | x :: xs, i, a, h => by
    unfold findAllocation at h
    cases e : Nat.beq x.allocId i with
    | true => rw [e] at h; cases h; exact nat_eq_of_beq e
    | false => rw [e] at h; exact find_id h
theorem extra_id (xs : List AllocConcExtra) (i : AllocId) : (getExtra xs i).allocId = i := by
  unfold getExtra
  cases e : xs.find? (fun e => Nat.beq e.allocId i) with
  | none => rfl
  | some x => have h := List.find?_some e; exact nat_eq_of_beq h

theorem extra_sync {m : MemoryState} {aid a} (xs : List AllocConcExtra)
    (hF : findAllocation aid m.allocations = some a) :
    getExtra (syncExtrasWithMem m xs) aid = getExtra xs aid := by
  suffices h : ∀ {as : List Allocation}, findAllocation aid as = some a →
      (as.map fun a => getExtra xs a.allocId).find? (fun e => Nat.beq e.allocId aid) =
        some (getExtra xs aid) by
    change (match List.find? (fun e => Nat.beq e.allocId aid) (syncExtrasWithMem m xs) with
      | some (e : AllocConcExtra) => e
      | none => AllocConcExtra.emptyFor aid) = _
    unfold syncExtrasWithMem
    rw [h hF]
  intro as
  induction as with
  | nil => intro h; cases h
  | cons x as ih =>
    intro h
    unfold findAllocation at h
    dsimp only [List.map, List.find?]
    rw [extra_id]
    cases e : Nat.beq x.allocId aid with
    | true => rw [nat_eq_of_beq e]
    | false => rw [e] at h; exact ih h

theorem extra_set (xs : List AllocConcExtra) (E : AllocConcExtra) :
    getExtra (setExtra xs E) E.allocId = E := by
  unfold getExtra setExtra
  dsimp only [List.find?]
  rw [nat_beq_refl]
/-! ## The lock word -/

/-- The byte that encodes a flag. -/
abbrev bb (b : Bool) : List AllocByte := [.init (cond b 1 0) none]

/-- The flag byte has no non-atomic history, and every atomic access to it used
the same one-byte frame. -/
def FlagCell (o : Nat) (c : MemoryCellClocks) : Prop :=
  c.naWrite.2 = 0 ∧ c.naRead = [] ∧
    ∀ ao, c.atomicOps = some ao → sameAtomicFrame ao o 1 = true

/-- Some message directly follows `m`, so no compare-exchange can read `m` and
succeed. -/
def Taken (ms : List AtomicMsgInterval) (m : AtomicMsgInterval) : Prop :=
  ∃ m', m' ∈ ms ∧ m'.fromTs = m.toTs ∧ DenseTime.lt m'.fromTs m'.toTs = true

/-- Messages of the lock word. An "unlocked" message that is not taken
publishes every access to the protected bytes, and exists only while no thread
holds the lock. -/
structure PoolOk (a o : Nat) (free : Prop) (E : AllocConcExtra) (pl : AtomicPoolEntry) :
    Prop where
  off : pl.off = o
  size : pl.size = 1
  ne : pl.msgs ≠ []
  msg : ∀ m, m ∈ pl.msgs → (∃ b, m.bytes = bb b) ∧
    Le (moViewGet m.relMoView (a, o)) (maxPoolToTs pl.msgs)
  opened : ∃ T, ∀ m, m ∈ pl.msgs → m.bytes = bb false → Taken pl.msgs m ∨
    (m.toTs = T ∧ RangeLe m.relHbClock (o + 8) 8 E ∧ free)

/-- Race metadata of the lock's allocation; `bs` is the flag byte in memory. -/
structure LockOk (a o : Nat) (bs : List AllocByte) (free : Prop) (E : AllocConcExtra) :
    Prop where
  id : E.allocId = a
  flag : FlagCell o (getCellClock E o)
  none : findPool E o 1 = none → free ∧ RangeLe [] (o + 8) 8 E ∧ bs = bb false
  some : ∀ pl, findPool E o 1 = some pl → PoolOk a o free E pl

/-- Largest timestamp written to the flag so far. -/
noncomputable def top (o : Nat) (E : AllocConcExtra) : DenseTime :=
  match findPool E o 1 with
  | none => .bot
  | some pl => maxPoolToTs pl.msgs

/-- The cells of the protected bytes are the same. -/
def Same (o : Nat) (E E' : AllocConcExtra) : Prop :=
  ∀ b, o + 8 ≤ b → getCellClock E' b = getCellClock E b

theorem range_same {H o E E'} (h : Same o E E') (hR : RangeLe H (o + 8) 8 E) :
    RangeLe H (o + 8) 8 E' := fun b h1 h2 => by rw [h b h1]; exact hR b h1 h2

theorem same_set {o c E} : Same o E (setCellClock E o c) := fun b hb => by
  rw [cell_get_set]
  cases e : Nat.beq o b with
  | true => rw [← nat_eq_of_beq e] at hb; exact absurd hb (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (by decide)))
  | false => rfl

theorem bump1 (E : AllocConcExtra) (o : Nat) (t : DenseTime) :
    (bumpHighWaterRange E o 1 t).atomicPools = E.atomicPools := rfl

theorem find_setPool {o t} {E : AllocConcExtra} {pl : AtomicPoolEntry}
    (h1 : pl.off = o) (h2 : pl.size = 1) :
    findPool (bumpHighWaterRange (setPool E pl) o 1 t) o 1 = some pl := by
  change (match (Nat.beq pl.off o && Nat.beq pl.size 1) with
    | true => some pl
    | false => List.find? _ _) = _
  rw [h1, h2, nat_beq_refl]; rfl

section
variable {a o : Nat} {bs : List AllocByte} {free : Prop} {E : AllocConcExtra}
  {tid : ThreadId} {H : HbClock}

theorem lock_cell (h : LockOk a o bs free E) {c} (hc : FlagCell o c) :
    LockOk a o bs free (setCellClock E o c) where
  id := h.id
  flag := by rw [cell_get_set, nat_beq_refl]; exact hc
  none := fun e => let ⟨x, y, z⟩ := h.none e; ⟨x, range_same same_set y, z⟩
  some := fun pl e =>
    let P := h.some pl e
    let ⟨T, hT⟩ := P.opened
    ⟨P.off, P.size, P.ne, P.msg, T, fun m hm hb => (hT m hm hb).imp id
      fun ⟨x, y, z⟩ => ⟨x, range_same same_set y, z⟩⟩

theorem frame_self (o n : Nat) (r w : HbClock) :
    sameAtomicFrame { readVec := r, writeVec := w, byteSize := some n, wordBase := o } o n = true := by
  change (Nat.beq n n && Nat.beq o o) = true
  rw [nat_beq_refl, nat_beq_refl]; rfl

theorem at_read (h : LockOk a o bs free E) :
    ∃ c, applyAtomicReadRange tid H o 1 E = .ok (setCellClock E o c, false) ∧ FlagCell o c := by
  unfold applyAtomicReadRange natLoop natLoop
  dsimp only
  cases e : getCellClock E o with
  | mk nw nr ao =>
    have h := h.flag
    rw [e] at h
    let ⟨h1, h2, h3⟩ := h
    cases nw with
    | mk t k =>
      dsimp only at h1 h2 h3
      subst h1; subst h2
      cases ao with
      | none =>
        refine ⟨_, rfl, rfl, rfl, fun ao h => ?_⟩
        cases h; exact frame_self _ _ _ _
      | some ao =>
        have hF := h3 ao rfl
        refine ⟨_, by dsimp only; rw [hF]; rfl, rfl, rfl, fun ao h => ?_⟩
        cases h; exact hF

theorem at_write {rmw} (h : LockOk a o bs free E) :
    ∃ c, applyAtomicWriteRange tid rmw H o 1 E = .ok (setCellClock E o c, false) ∧
      FlagCell o c := by
  unfold applyAtomicWriteRange natLoop natLoop
  dsimp only
  cases e : getCellClock E o with
  | mk nw nr ao =>
    have h := h.flag
    rw [e] at h
    let ⟨h1, h2, h3⟩ := h
    cases nw with
    | mk t k =>
      dsimp only at h1 h2 h3
      subst h1; subst h2
      cases ao with
      | none =>
        refine ⟨_, rfl, rfl, rfl, fun ao h => ?_⟩
        cases h; exact frame_self _ _ _ _
      | some ao =>
        have hF := h3 ao rfl
        refine ⟨_, by dsimp only; rw [hF]; rfl, rfl, rfl, fun ao h => ?_⟩
        cases h; exact hF

/-- The pool that an atomic access works on, seeded from memory if it is the
first one. -/
theorem prepare {al : Allocation} (h : LockOk a o bs free E)
    (hb : bs = (al.bytes.drop o).take 1) :
    ∃ E' pl, prepareAtomicPool al E false o 1 = (E', pl) ∧ findPool E' o 1 = some pl ∧
      LockOk a o bs free E' ∧ Same o E E' ∧ Le (top o E) (top o E') := by
  cases e : findPool E o 1 with
  | some pl =>
    refine ⟨E, pl, ?_, e, h, fun _ _ => rfl, le_refl _⟩
    change ensureSeededPool al E o 1 = _
    unfold ensureSeededPool
    rw [e]
  | none =>
    let ⟨hf, hR, hb'⟩ := h.none e
    let hw := maxHighWaterRange E o 1
    let m : AtomicMsgInterval :=
      { fromTs := hw, toTs := DenseTime.stepRight hw, bytes := (al.bytes.drop o).take 1
        relMoView := [], relHbClock := [], sRel := [] }
    let pl : AtomicPoolEntry := { off := o, size := 1, msgs := [m] }
    let E' := bumpHighWaterRange (setPool E pl) o 1 (DenseTime.stepRight hw)
    have hF : findPool E' o 1 = some pl := find_setPool rfl rfl
    refine ⟨E', pl, ?_, hF, ⟨h.id, h.flag, fun e => ?_, fun pl' e => ?_⟩, fun _ _ => rfl, ?_⟩
    · change ensureSeededPool al E o 1 = _
      unfold ensureSeededPool
      rw [e]
    · rw [hF] at e; cases e
    · rw [hF] at e; cases e
      refine ⟨rfl, rfl, fun h => (by cases h), fun m' hm => ?_, m.toTs, fun m' hm _ => ?_⟩
      · cases hm with
        | head => exact ⟨⟨false, hb.symm.trans hb'⟩, bot_le _⟩
        | tail _ h => cases h
      · cases hm with
        | head => exact .inr ⟨rfl, hR, hf⟩
        | tail _ h => cases h
    · unfold top; rw [e]; exact bot_le _

/-- Appending a message to the pool. -/
theorem append_ok {free' : Prop} {pl : AtomicPoolEntry} {n : AtomicMsgInterval} (h : LockOk a o bs free E)
    (hF : findPool E o 1 = some pl) (hb : ∃ b, n.bytes = bb b)
    (hv : Le (moViewGet n.relMoView (a, o)) (maxPoolToTs (pl.msgs ++ [n])))
    (hO : ∃ T, ∀ m, m ∈ pl.msgs ++ [n] → m.bytes = bb false → Taken (pl.msgs ++ [n]) m ∨
      (m.toTs = T ∧ RangeLe m.relHbClock (o + 8) 8 E ∧ free')) (bs' : List AllocByte) :
    let E' := bumpHighWaterRange (setPool E { pl with msgs := pl.msgs ++ [n] }) o 1 n.toTs
    LockOk a o bs' free' E' ∧ Same o E E' ∧ Le (top o E) (top o E') ∧ Le n.toTs (top o E') := by
  have P := h.some pl hF
  have hF' := find_setPool (o := o) (t := n.toTs) (E := E)
    (pl := { pl with msgs := pl.msgs ++ [n] }) P.off P.size
  have hle := pool_le_append n pl.msgs
  have hT : top o (bumpHighWaterRange (setPool E { pl with msgs := pl.msgs ++ [n] }) o 1 n.toTs) =
      maxPoolToTs (pl.msgs ++ [n]) := by unfold top; rw [hF']
  refine ⟨⟨h.id, h.flag, fun e => ?_, fun pl' e => ?_⟩, fun _ _ => rfl, ?_, ?_⟩
  · rw [hF'] at e; cases e
  · rw [hF'] at e; cases e
    refine ⟨P.off, P.size, fun h => ?_, fun m hm => ?_, hO⟩
    · cases (List.append_eq_nil_iff.mp h).2
    · cases List.mem_append.mp hm with
      | inl hm => exact ⟨(P.msg m hm).1, le_trans (P.msg m hm).2 hle⟩
      | inr hm =>
        cases hm with
        | head => exact ⟨hb, hv⟩
        | tail _ h => cases h
  · rw [hT]; unfold top; rw [hF]; exact hle
  · rw [hT]; exact le_pool (List.mem_append.mpr (.inr (.head _)))

theorem taken_append {ms : List AtomicMsgInterval} {m n} (h : Taken ms m) : Taken (ms ++ [n]) m :=
  let ⟨m', h1, h2⟩ := h; ⟨m', List.mem_append.mpr (.inl h1), h2⟩

/-- A compare-exchange cannot extend a taken message. -/
theorem taken_overlap {ms : List AtomicMsgInterval} {m t} (h : Taken ms m)
    (hlt : DenseTime.lt m.toTs t = true) : disjointFromPool m.toTs t ms = false := by
  let ⟨m', h1, h2, h3⟩ := h
  cases e : disjointFromPool m.toTs t ms with
  | false => rfl
  | true =>
    unfold disjointFromPool at e
    have h := List.all_eq_true.mp e m' h1
    unfold intervalsOverlap at h
    rw [← h2, h3] at h
    rw [h2, hlt] at h
    cases h
end

/-! ## Compare-exchange and store on the lock word -/

/-- The comparison that `evalAtomicConcCallV2` builds for expected value `false`. -/
noncomputable def isF (bs : List AllocByte) : Except FaultKind Bool :=
  match decodeValV2 profileV2TargetEndian .bool bs with
  | .error k => .error k
  | .ok none => .error .undefined
  | .ok (some curVal) =>
    match atomicValsEqual curVal (.bool false) with
    | none => .error .unsupported
    | some matched => .ok matched

theorem isF_bb (b : Bool) : isF (bb b) = .ok (!b) := by cases b <;> rfl

section
variable {a o : Nat} {bs : List AllocByte} {free : Prop} {tid : ThreadId}
  {s : ConcurrentState} {th : ConcThreadState} {al : Allocation}

theorem prepare_some {E pl} (e : findPool E o 1 = some pl) :
    prepareAtomicPool al E false o 1 = (E, pl) := by
  change ensureSeededPool al E o 1 = _
  unfold ensureSeededPool
  rw [e]

/-- What a compare-exchange that returns `Ok` (`r`) or `Err` does to everything
the invariant mentions. -/
structure CasPost (a o : Nat) (free : Prop) (s : ConcurrentState)
    (th : ConcThreadState) (r : Bool) (m : MemoryState) (E : AllocConcExtra)
    (th' : ConcThreadState) : Prop where
  lock : ∀ bs' free', (r = false → free → free') → LockOk a o bs' free' E
  same : Same o (getExtra s.concExtras a) E
  top : Le (top o (getExtra s.concExtras a)) (top o E)
  cur : Le (moViewGet th'.moCur (a, o)) (Proof.top o E)
  fenced : th'.scFenced = th.scFenced
  rel : th'.moRel = th.moRel
  status : th'.status = th.status
  hb : HLe th.hbClocks.hbCur th'.hbClocks.hbCur
  mem : m = s.mem ∨ m = updateAllocBytes s.mem a o (bb true)
  won : r = true → free ∧ RangeLe th'.hbClocks.hbCur (o + 8) 8 E

theorem cas (idx : Nat) (t : DenseTime) (sp : Bool)
    (hL : lookupLiveAllocRange s.mem a o 1 = some al) (hbs : bs = (al.bytes.drop o).take 1)
    (h : LockOk a o bs free (getExtra s.concExtras a)) (hrel : th.moRel = [])
    (hcur : Le (moViewGet th.moCur (a, o)) (top o (getExtra s.concExtras a))) :
    applyAtomicCasOrc11 false tid .acquire .relaxed a o 1 idx t sp isF (bb true) s th = none ∨
    ∃ r m E th' g, applyAtomicCasOrc11 false tid .acquire .relaxed a o 1 idx t sp isF (bb true)
        s th = some (.ok (r, bb (!r), m, setExtra s.concExtras E, th', g)) ∧
      CasPost a o free s th r m E th' := by
  let ⟨c, hR, hc⟩ := at_read (tid := tid) (H := th.hbClocks.hbCur) h
  have h1 := lock_cell h hc
  let ⟨E2, pl, hP, hF, h2, hS2, hT2⟩ := prepare h1 hbs
  have hS2 : Same o (getExtra s.concExtras a) E2 := fun b hb =>
    (hS2 b hb).trans (same_set b hb)
  have hT2 : Le (top o (getExtra s.concExtras a)) (top o E2) := hT2
  have P := h2.some pl hF
  have hTop : top o E2 = maxPoolToTs pl.msgs := by unfold top; rw [hF]
  cases sp with
  | true => exact .inl rfl
  | false =>
  unfold applyAtomicCasOrc11
  dsimp only
  rw [show (!Nat.beq (bb true).length 1) = false from rfl, ite_bool_false rfl,
    show (!false && false) = false from rfl, ite_bool_false rfl, hL]
  dsimp only
  rw [hR]; dsimp only
  rw [hP]; dsimp only
  cases hi : listGet? pl.msgs idx with
  | none => exact .inl rfl
  | some msg =>
    dsimp only
    have hm := get_mem hi
    let ⟨⟨b, hb⟩, hv⟩ := P.msg msg hm
    cases DenseTime.le (moViewGet th.moCur (a, o)) msg.toTs with
    | false => exact .inl rfl
    | true =>
    rw [hb, isF_bb]
    cases b with
    | true =>
      refine .inr ⟨false, s.mem, bumpHighWaterRange E2 o 1 msg.toTs, _, _, rfl, ?_⟩
      refine ⟨fun _ free' hf => ⟨h2.id, h2.flag, fun e => ?_, fun pl' e => ?_⟩, hS2, hT2, ?_,
        rfl, rfl, rfl, hle_refl _, .inl rfl, fun h => by cases h⟩
      · have e : findPool E2 o 1 = none := e
        rw [hF] at e; cases e
      · have e : findPool E2 o 1 = some pl' := e
        have P' := h2.some pl' e
        let ⟨T, hT⟩ := P'.opened
        exact ⟨P'.off, P'.size, P'.ne, P'.msg, T, fun m hm hb => (hT m hm hb).imp id
          fun ⟨x, y, z⟩ => ⟨x, y, hf rfl z⟩⟩
      · change Le (moViewGet (moViewSet th.moCur (a, o) msg.toTs) (a, o)) (top o E2)
        exact view_set (fun _ => by rw [hTop]; exact le_pool hm) _ (le_trans hcur hT2)
    | false =>
      let ⟨c', hW, hc'⟩ := at_write (tid := tid) (rmw := true) (H := th.hbClocks.hbCur) h2
      have h3 := lock_cell h2 hc'
      have hF3 : findPool (setCellClock E2 o c') o 1 = some pl := hF
      have hP3 : prepareAtomicPool al (setCellClock E2 o c') false o 1 =
          (setCellClock E2 o c', pl) := prepare_some hF3
      dsimp only
      rw [show (!false && !false) = true from rfl, ite_bool_true rfl,
        show AtomicOrdering.beq .acquire .seqCst = false from rfl]
      rw [ite_bool_false (b := false) rfl, show (!true) = false from rfl, ite_bool_false (b := false) rfl,
        hW]
      dsimp only
      rw [hP3]; dsimp only
      cases hlt : DenseTime.lt msg.toTs t with
      | false => exact .inl rfl
      | true =>
      cases hd : disjointFromPool msg.toTs t pl.msgs with
      | false => exact .inl rfl
      | true =>
      let ⟨T, hO⟩ := P.opened
      cases hO msg hm hb with
      | inl hk => rw [taken_overlap hk hlt] at hd; cases hd
      | inr hk =>
      let ⟨hT, hRg, hf⟩ := hk
      let n : AtomicMsgInterval :=
        { fromTs := msg.toTs, toTs := t, bytes := bb true
          relMoView := moViewJoin msg.relMoView th.moRel
          relHbClock := hbJoin msg.relHbClock th.hbClocks.hbFenceRel
          sRel := moViewJoin msg.sRel th.sHbRel }
      have hn : n ∈ pl.msgs ++ [n] := List.mem_append.mpr (.inr (.head _))
      have hle := pool_le_append n pl.msgs
      have hv' : Le (moViewGet n.relMoView (a, o)) (maxPoolToTs (pl.msgs ++ [n])) :=
        view_join _ _ (le_trans hv hle) (by rw [hrel]; exact bot_le _)
      have hA := fun bs' free' => append_ok (free' := free') h3 hF3 (n := n) ⟨true, rfl⟩ hv'
        ⟨T, fun m hm hmb => .inl (by
          cases List.mem_append.mp hm with
          | inl hm =>
            cases hO m hm hmb with
            | inl h => exact taken_append h
            | inr h => exact ⟨n, hn, hT.trans h.1.symm, hlt⟩
          | inr hm =>
            cases hm with
            | head => cases hmb
            | tail _ h => cases h)⟩ bs'
      have hA0 := hA bs True
      have hS3 := fun b hb => (hA0.2.1 b hb).trans ((same_set (c := c') b hb).trans (hS2 b hb))
      refine .inr ⟨true, _, _, _, _, rfl, fun bs' free' _ => (hA bs' free').1, hS3,
        le_trans hT2 hA0.2.2.1, ?_, rfl, rfl, rfl, hle_join_left _ _, ?_, fun _ => ⟨hf, ?_⟩⟩
      · exact view_set (fun _ => hA0.2.2.2) _ (view_join _ _ (le_trans (le_trans hcur hT2) hA0.2.2.1)
          (le_trans (by rw [← hTop] at hv; exact hv) hA0.2.2.1))
      · change (if DenseTime.lt (maxPoolToTs pl.msgs) t = true then _ else _) = _ ∨
          (if DenseTime.lt (maxPoolToTs pl.msgs) t = true then _ else _) = _
        cases DenseTime.lt (maxPoolToTs pl.msgs) t with
        | true => exact .inr rfl
        | false => exact .inl rfl
      · exact range_mono (hle_join_right _ _) (range_same hA0.2.1 (range_same same_set hRg))

/-- An active thread can always read the newest message. -/
theorem cas_enabled (hL : lookupLiveAllocRange s.mem a o 1 = some al)
    (hbs : bs = (al.bytes.drop o).take 1)
    (h : LockOk a o bs free (getExtra s.concExtras a))
    (hcur : Le (moViewGet th.moCur (a, o)) (top o (getExtra s.concExtras a))) :
    ∃ i t, applyAtomicCasOrc11 false tid .acquire .relaxed a o 1 i t false isF (bb true) s th ≠
      none := by
  let ⟨c, hR, hc⟩ := at_read (tid := tid) (H := th.hbClocks.hbCur) h
  have h1 := lock_cell h hc
  let ⟨E2, pl, hP, hF, h2, _, hT2⟩ := prepare h1 hbs
  have hT2 : Le (top o (getExtra s.concExtras a)) (top o E2) := hT2
  have P := h2.some pl hF
  have hTop : top o E2 = maxPoolToTs pl.msgs := by unfold top; rw [hF]
  let ⟨i, msg, hi, hm⟩ := pool_top pl.msgs P.ne
  let ⟨⟨b, hb⟩, _⟩ := P.msg msg (get_mem hi)
  refine ⟨i, DenseTime.stepRight msg.toTs, ?_⟩
  unfold applyAtomicCasOrc11
  dsimp only
  rw [show (!Nat.beq (bb true).length 1) = false from rfl, ite_bool_false rfl,
    show (!false && false) = false from rfl, ite_bool_false rfl, hL]
  dsimp only
  rw [hR]; dsimp only
  rw [hP]; dsimp only
  rw [hi]; dsimp only
  rw [hm, le_total (le_trans hcur (by rw [← hTop]; exact hT2)), hb, isF_bb]
  cases b with
  | true => intro h; cases h
  | false =>
    let ⟨c', hW, hc'⟩ := at_write (tid := tid) (rmw := true) (H := th.hbClocks.hbCur) h2
    have hF3 : findPool (setCellClock E2 o c') o 1 = some pl := hF
    have hP3 : prepareAtomicPool al (setCellClock E2 o c') false o 1 =
        (setCellClock E2 o c', pl) := prepare_some hF3
    dsimp only
    rw [show (!false && !false) = true from rfl, ite_bool_true rfl,
      show AtomicOrdering.beq .acquire .seqCst = false from rfl]
    rw [ite_bool_false (b := false) rfl, show (!true) = false from rfl,
      ite_bool_false (b := false) rfl, hW]
    dsimp only
    rw [hP3]; dsimp only
    rw [lt_step, disjoint_top]
    intro h; cases h

structure StorePost (a o : Nat) (s : ConcurrentState)
    (th : ConcThreadState) (m : MemoryState) (E : AllocConcExtra)
    (th' : ConcThreadState) : Prop where
  lock : ∀ bs' (free' : Prop), free' → LockOk a o bs' free' E
  same : Same o (getExtra s.concExtras a) E
  top : Le (top o (getExtra s.concExtras a)) (top o E)
  cur : Le (moViewGet th'.moCur (a, o)) (Proof.top o E)
  fenced : th'.scFenced = th.scFenced
  rel : th'.moRel = th.moRel
  status : th'.status = th.status
  hb : th'.hbClocks.hbCur = th.hbClocks.hbCur
  mem : m = s.mem ∨ m = updateAllocBytes s.mem a o (bb false)

/-- The holder's release store publishes its accesses to the protected bytes. -/
theorem store (f t : DenseTime)
    (hL : lookupLiveAllocRange s.mem a o 1 = some al) (hbs : bs = (al.bytes.drop o).take 1)
    (h : LockOk a o bs free (getExtra s.concExtras a)) (hheld : ¬free)
    (hH : RangeLe th.hbClocks.hbCur (o + 8) 8 (getExtra s.concExtras a))
    (hcur : Le (moViewGet th.moCur (a, o)) (top o (getExtra s.concExtras a))) :
    applyAtomicStoreOrc11 tid .release a o 1 f t (bb false) s th = none ∨
    ∃ m E th' g, applyAtomicStoreOrc11 tid .release a o 1 f t (bb false) s th =
        some (.ok (m, setExtra s.concExtras E, th', g)) ∧ StorePost a o s th m E th' := by
  let ⟨c, hR, hc⟩ := at_write (tid := tid) (rmw := false) (H := th.hbClocks.hbCur) h
  have h1 := lock_cell h hc
  let ⟨E2, pl, hP, hF, h2, hS2, hT2⟩ := prepare h1 hbs
  have hS2 : Same o (getExtra s.concExtras a) E2 := fun b hb =>
    (hS2 b hb).trans (same_set b hb)
  have hT2 : Le (top o (getExtra s.concExtras a)) (top o E2) := hT2
  have P := h2.some pl hF
  unfold applyAtomicStoreOrc11
  dsimp only
  rw [show (!Nat.beq (bb false).length 1) = false from rfl, ite_bool_false rfl, hL]
  dsimp only
  rw [hR]; dsimp only
  rw [hP]; dsimp only
  cases hlt : DenseTime.lt f t with
  | false => exact .inl rfl
  | true =>
  cases DenseTime.lt (moViewGet th.moCur (a, o)) t with
  | false => exact .inl rfl
  | true =>
  cases hd : disjointFromPool f t pl.msgs with
  | false => exact .inl rfl
  | true =>
  let n : AtomicMsgInterval :=
    { fromTs := f, toTs := t, bytes := bb false
      relMoView := moViewSet th.moCur (a, o) t
      relHbClock := th.hbClocks.hbCur
      sRel := th.sHbCur }
  have hn : n ∈ pl.msgs ++ [n] := List.mem_append.mpr (.inr (.head _))
  have hTop : top o E2 = maxPoolToTs pl.msgs := by unfold top; rw [hF]
  have hcur' : Le (moViewGet (moViewSet th.moCur (a, o) t) (a, o))
      (maxPoolToTs (pl.msgs ++ [n])) :=
    view_set (fun _ => le_pool hn) _ (le_trans (le_trans hcur hT2)
      (by rw [hTop]; exact pool_le_append n pl.msgs))
  let ⟨T, hO⟩ := P.opened
  have hA := fun bs' free' (hf : free') => append_ok (free' := free') h2 hF (n := n) ⟨false, rfl⟩ hcur'
    ⟨t, fun m hm hmb => by
      cases List.mem_append.mp hm with
      | inl hm =>
        cases hO m hm hmb with
        | inl h => exact .inl (taken_append h)
        | inr h => exact absurd h.2.2 hheld
      | inr hm =>
        cases hm with
        | head => exact .inr ⟨rfl, range_same hS2 hH, hf⟩
        | tail _ h => cases h⟩ bs'
  have hA0 := hA bs True trivial
  have hT' : top o (bumpHighWaterRange (setPool E2 { pl with msgs := pl.msgs ++ [n] }) o 1 t) =
      maxPoolToTs (pl.msgs ++ [n]) := by
    unfold top; rw [find_setPool (pl := { pl with msgs := pl.msgs ++ [n] }) P.off P.size]
  refine .inr ⟨_, _, _, _, rfl, fun bs' free' hf => (hA bs' free' hf).1,
    fun b hb => (hA0.2.1 b hb).trans (hS2 b hb), le_trans hT2 hA0.2.2.1, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · exact (congrArg (Le (moViewGet (moViewSet th.moCur (a, o) t) (a, o))) hT').mpr hcur'
  · change (if DenseTime.lt (maxPoolToTs pl.msgs) t = true then _ else _) = _ ∨
      (if DenseTime.lt (maxPoolToTs pl.msgs) t = true then _ else _) = _
    cases DenseTime.lt (maxPoolToTs pl.msgs) t with
    | true => exact .inr rfl
    | false => exact .inl rfl

theorem lt_of_le_lt {a b c : DenseTime} (h : Le a b) (h' : DenseTime.lt b c = true) :
    DenseTime.lt a c = true := by
  cases e : DenseTime.lt a c with
  | true => rfl
  | false => exact ff (le_trans (b := a) e h) h'

theorem store_enabled (hL : lookupLiveAllocRange s.mem a o 1 = some al)
    (hbs : bs = (al.bytes.drop o).take 1)
    (h : LockOk a o bs free (getExtra s.concExtras a))
    (hcur : Le (moViewGet th.moCur (a, o)) (top o (getExtra s.concExtras a))) :
    ∃ f t, applyAtomicStoreOrc11 tid .release a o 1 f t (bb false) s th ≠ none := by
  let ⟨c, hR, hc⟩ := at_write (tid := tid) (rmw := false) (H := th.hbClocks.hbCur) h
  have h1 := lock_cell h hc
  let ⟨E2, pl, hP, hF, h2, _, hT2⟩ := prepare h1 hbs
  have hT2 : Le (top o (getExtra s.concExtras a)) (top o E2) := hT2
  have hTop : top o E2 = maxPoolToTs pl.msgs := by unfold top; rw [hF]
  refine ⟨maxPoolToTs pl.msgs, DenseTime.stepRight (maxPoolToTs pl.msgs), ?_⟩
  unfold applyAtomicStoreOrc11
  dsimp only
  rw [show (!Nat.beq (bb false).length 1) = false from rfl, ite_bool_false rfl, hL]
  dsimp only
  rw [hR]; dsimp only
  rw [hP]; dsimp only
  rw [lt_step, lt_of_le_lt (le_trans hcur (by rw [← hTop]; exact hT2)) (lt_step _), disjoint_top]
  intro h; cases h
end

/-! ## Scheduler attempts at the two atomic steps -/

section
variable {p : PtrVal} {a : AllocId} {s : ConcurrentState} {tid : ThreadId} {th : ConcThreadState}

/-- The state after an atomic step. -/
noncomputable def atom (s : ConcurrentState) (tid : Nat) (fs : List FrameState)
    (m : MemoryState) (ex : List AllocConcExtra) (th' : ConcThreadState) (g : MoView) :
    ConcurrentState :=
  { s with
    mem := m
    concExtras := syncExtrasWithMem m ex
    threads := Trusted.Concurrency.listSet s.threads tid (tickThreadHb { th' with frames := fs })
    sGlobalSc := g }

theorem gate {α : Type} (mixed : Bool) (c : Option (Except FaultKind α)) :
    scGate mixed false c c = c := by
  unfold scGate
  rw [Bool.and_false]
  cases c <;> cases mixed <;> rfl

theorem try_cas {act} (hM : Live a p.offsetBytes.toNat s.mem)
    (hth : listGet? s.threads tid = some th) (hst : th.status = .active)
    (hf : th.frames = fT p 0 8 [N, V (.ptr p), N, N, F p a 0, O 2, O 0])
    (hF : (scAnyFenced s.threads || th.scFenced) = false) :
    tryConcStepV2 P s ⟨tid, act⟩ = match act with
      | .stepNormal => none
      | .atomicSelect i _ t sp =>
        match applyAtomicCasOrc11 false tid .acquire .relaxed a p.offsetBytes.toNat 1 i t sp
            isF (bb true) s th with
        | none => none
        | some (.error k) => some (.fault k)
        | some (.ok (r, old, m, ex, th', g)) =>
          match decodeValV2 profileV2TargetEndian .bool old with
          | .error k => some (.fault k)
          | .ok none => some (.fault .undefined)
          | .ok (some v) =>
            some (finishAtomicConcStepV2 tid Captured.body_3
              { defId := 3, blockIdx := 0, stmtIdx := 8
                locals := [N, V (.ptr p), N, N, F p a 0, O 2, O 0]
                retDst? := some ⟨3, []⟩, retTarget? := some 2 } s th
              [N, V (.ptr p), N, N, N, N, N] [] ⟨3, []⟩ (some 1)
              (if r then .adtVal 0 (.tuple [v]) else .adtVal 1 (.tuple [v])) m ex th' g) := by
  have h0 := fld_toNat (p := p) (a := a) (k := 0) hM.1 (Nat.zero_le _)
  unfold tryConcStepV2
  rw [hth]; dsimp only
  rw [hst]; dsimp only
  rw [hf]
  cases act with
  | stepNormal =>
    change (match refValidInMem s.mem .shared flagTy (.ptr (fld p a 0)), some a,
        some (⟨1, 0⟩ : LayoutData), (.ok (bb true) : Except FaultKind (List AllocByte)) with
      | .error k, _, _, _ => _
      | .ok (), none, _, _ => _
      | .ok (), _, none, _ => _
      | _, _, _, .error k => _
      | .ok (), some aid, some lay, .ok newBytes => _) = _
    rw [ref_flag hM]
  | atomicSelect i f t sp =>
    change (match refValidInMem s.mem .shared flagTy (.ptr (fld p a 0)), some a,
        some (⟨1, 0⟩ : LayoutData), (.ok (bb true) : Except FaultKind (List AllocByte)) with
      | .error k, _, _, _ => _
      | .ok (), none, _, _ => _
      | .ok (), _, none, _ => _
      | _, _, _, .error k => _
      | .ok (), some aid, some lay, .ok newBytes => _) = _
    rw [ref_flag hM]
    change (match applyAtomicCasGated false tid .acquire .relaxed a
      (fld p a 0).offsetBytes.toNat 1 i t sp isF (bb true) s th with
      | none => _
      | some (.error k) => _
      | some (.ok (succeeded, oldBs, mem2, ex2, th', sGlobalSc')) => _) = _
    rw [h0]
    unfold applyAtomicCasGated
    rw [hF]
    rw [show applyAtomicCasOrc11 false tid (scDemoteRmwOrd .acquire) (scDemoteLoadOrd .relaxed) a
      (p.offsetBytes.toNat + 0) 1 i t sp isF (bb true) s th =
      applyAtomicCasOrc11 false tid .acquire .relaxed a
      p.offsetBytes.toNat 1 i t sp isF (bb true) s th from rfl]
    rw [show p.offsetBytes.toNat + 0 = p.offsetBytes.toNat from rfl, gate]
    dsimp only
    cases applyAtomicCasOrc11 false tid .acquire .relaxed a p.offsetBytes.toNat 1 i t sp isF
      (bb true) s th with
    | none => rfl
    | some x => cases x <;> rfl

theorem finish_cas {r m ex th' g} (hf : th.frames = fT p 0 8 [N, V (.ptr p), N, N, F p a 0, O 2, O 0]) :
    finishAtomicConcStepV2 tid Captured.body_3
      { defId := 3, blockIdx := 0, stmtIdx := 8
        locals := [N, V (.ptr p), N, N, F p a 0, O 2, O 0]
        retDst? := some ⟨3, []⟩, retTarget? := some 2 } s th
      [N, V (.ptr p), N, N, N, N, N] [] ⟨3, []⟩ (some 1)
      (if r then .adtVal 0 (.tuple [.bool (!r)]) else .adtVal 1 (.tuple [.bool (!r)])) m ex th' g =
    .step (atom s tid (fT p 1 0 [N, V (.ptr p), N, V (R r), N, N, N]) m ex th' g) := by
  unfold finishAtomicConcStepV2
  rw [hf]
  cases r <;> rfl

theorem try_store {act} (hM : Live a p.offsetBytes.toNat s.mem)
    (hth : listGet? s.threads tid = some th) (hst : th.status = .active)
    (hf : th.frames = fR p 0 5 [U, V (.ptr p), U, F p a 0, O 1])
    (hF : (scAnyFenced s.threads || th.scFenced) = false) :
    tryConcStepV2 P s ⟨tid, act⟩ = match act with
      | .stepNormal => none
      | .atomicSelect _ f t _ =>
        match applyAtomicStoreOrc11 tid .release a p.offsetBytes.toNat 1 f t (bb false) s th with
        | none => none
        | some (.error k) => some (.fault k)
        | some (.ok (m, ex, th', g)) =>
          some (.step (atom s tid (fR p 1 0 [U, V (.ptr p), U, N, N]) m ex th' g)) := by
  have h0 := fld_toNat (p := p) (a := a) (k := 0) hM.1 (Nat.zero_le _)
  unfold tryConcStepV2
  rw [hth]; dsimp only
  rw [hst]; dsimp only
  rw [hf]
  cases act with
  | stepNormal =>
    change (match refValidInMem s.mem .shared flagTy (.ptr (fld p a 0)), some a,
        some (⟨1, 0⟩ : LayoutData), (.ok (bb false) : Except FaultKind (List AllocByte)) with
      | .error k, _, _, _ => _
      | .ok (), none, _, _ => _
      | .ok (), _, none, _ => _
      | _, _, _, .error k => _
      | .ok (), some aid, some lay, .ok newBytes => _) = _
    rw [ref_flag hM]
  | atomicSelect i f t sp =>
    change (match refValidInMem s.mem .shared flagTy (.ptr (fld p a 0)), some a,
        some (⟨1, 0⟩ : LayoutData), (.ok (bb false) : Except FaultKind (List AllocByte)) with
      | .error k, _, _, _ => _
      | .ok (), none, _, _ => _
      | .ok (), _, none, _ => _
      | _, _, _, .error k => _
      | .ok (), some aid, some lay, .ok newBytes => _) = _
    rw [ref_flag hM]
    change (match applyAtomicStoreGated tid .release a
      (fld p a 0).offsetBytes.toNat 1 f t (bb false) s th with
      | none => _
      | some (.error k) => _
      | some (.ok (mem2, ex2, th', sGlobalSc')) => _) = _
    rw [h0]
    unfold applyAtomicStoreGated
    rw [hF]
    rw [show applyAtomicStoreOrc11 tid (scDemoteStoreOrd .release) a
      (p.offsetBytes.toNat + 0) 1 f t (bb false) s th =
      applyAtomicStoreOrc11 tid .release a p.offsetBytes.toNat 1 f t (bb false) s th from rfl]
    rw [show p.offsetBytes.toNat + 0 = p.offsetBytes.toNat from rfl, gate]
    dsimp only
    cases applyAtomicStoreOrc11 tid .release a p.offsetBytes.toNat 1 f t (bb false) s th with
    | none => rfl
    | some x =>
      cases x with
      | error _ => rfl
      | ok x =>
        let (m, ex, th', g) := x
        dsimp only
        unfold finishAtomicConcStepV2
        rw [hf]; rfl
end

/-! ## The invariant, for any number of threads -/

/-- Whether a phase comes after the increment. -/
def added : Ph → Nat
  | .own true | .post => 1
  | _ => 0

/-- Number of the first `n` threads whose increment is done. -/
def count (f : Nat → Ph) : Nat → Nat
  | 0 => 0
  | n + 1 => count f n + added (f n)

/-- `f` with its value at `j` replaced. -/
def set {α : Type} (f : Nat → α) (j : Nat) (x : α) : Nat → α :=
  fun k => if Nat.beq j k then x else f k

theorem set_eq {α} (f : Nat → α) (j x) : set f j x j = x := by
  unfold set; rw [nat_beq_refl]; rfl

theorem set_ne {α} {f : Nat → α} {j k x} (h : k ≠ j) : set f j x k = f k := by
  unfold set
  cases e : Nat.beq j k with
  | true => exact absurd (nat_eq_of_beq e).symm h
  | false => rfl

theorem set_same {α} (f : Nat → α) (j) : set f j (f j) = f := funext fun k => by
  unfold set
  cases e : Nat.beq j k with
  | true => rw [nat_eq_of_beq e]; rfl
  | false => rfl

theorem count_out {f : Nat → Ph} {j x} : ∀ {n}, n ≤ j → count (set f j x) n = count f n
  | 0, _ => rfl
  | n + 1, h => by
    change count (set f j x) n + added (set f j x n) = count f n + added (f n)
    rw [count_out (Nat.le_of_succ_le h), set_ne (Nat.ne_of_lt h)]

theorem count_set {f : Nat → Ph} {j x} : ∀ {n}, j < n →
    count (set f j x) n + added (f j) = count f n + added x
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    change count (set f j x) n + added (set f j x n) + added (f j) = count f n + added (f n) + added x
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl h =>
      rw [set_ne (Nat.ne_of_gt h), Nat.add_right_comm, count_set h, Nat.add_right_comm]
    | inr h =>
      subst h
      rw [count_out (Nat.le_refl _), set_eq, Nat.add_right_comm]

theorem count_post {f : Nat → Ph} : ∀ {n}, (∀ j, j < n → f j = .post) → count f n = n
  | 0, _ => rfl
  | n + 1, h => by
    change count f n + added (f n) = n + 1
    rw [count_post fun j hj => h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)]; rfl

/-- No thread holds the lock. -/
def Free (f : Nat → Ph) : Prop := ∀ j b, f j ≠ .own b

/-- One thread. `ph` is its phase and `loc` its stack allocation, if any. -/
structure ThreadOk (p : PtrVal) (a o : Nat) (m : MemoryState) (ex : List AllocConcExtra)
    (ph : Ph) (loc : Option AllocId) (t : ConcThreadState) : Prop where
  fenced : t.scFenced = false
  rel : t.moRel = []
  cur : Le (moViewGet t.moCur (a, o)) (top o (getExtra ex a))
  pc : (t.status = .active ∧ PC p a ph loc t.frames) ∨
    ((∃ out, t.status = .finished out) ∧ t.frames = [] ∧ ph = .post ∧ loc = none)
  held : ∀ b, ph = .own b → RangeLe t.hbClocks.hbCur (o + 8) 8 (getExtra ex a)
  loc : ∀ i, loc = some i → ∃ r, ph = W r ∧
    findAllocation i m.allocations = some (stk i (resB r)) ∧
    RangeLe t.hbClocks.hbCur 0 2 (getExtra ex i)

/-- The lock's allocation, with protected integer `k`. -/
structure AllocOk (o : Nat) (k : Nat) (al : Allocation) : Prop where
  live : al.live = true
  mu : al.mutability = .mut
  bound : o + 16 ≤ al.bytes.length
  align : isAligned al o 3 = true
  data : Data al o k

abbrev flagOf (al : Allocation) (o : Nat) : List AllocByte := (al.bytes.drop o).take 1

structure Inv (p : PtrVal) (a o v n : Nat) (ph : Nat → Ph) (loc : Nat → Option AllocId)
    (m : MemoryState) (ex : List AllocConcExtra) (ts : List ConcThreadState) : Prop where
  small : o + 16 < 2 ^ 64
  mem : ∃ al, findAllocation a m.allocations = some al ∧ AllocOk o (v + count ph n) al ∧
    LockOk a o (flagOf al o) (Free ph) (getExtra ex a)
  fresh : ∀ i, m.nextAllocId ≤ i → findAllocation i m.allocations = none
  clean : ∀ i, findAllocation i m.allocations = none → getExtra ex i = AllocConcExtra.emptyFor i
  num : ∀ j, j < n ↔ ∃ t, listGet? ts j = some t
  threads : ∀ j t, listGet? ts j = some t → ThreadOk p a o m ex (ph j) (loc j) t
  one : ∀ i j b c, ph i = .own b → ph j = .own c → i = j
  local_ne : ∀ j i, loc j = some i → i ≠ a
  local_inj : ∀ i j x, loc i = some x → loc j = some x → i = j
  local_dom : ∀ j x, loc j = some x → j < n

theorem extra_none {m : MemoryState} {i} (xs : List AllocConcExtra)
    (hF : findAllocation i m.allocations = none) :
    getExtra (syncExtrasWithMem m xs) i = AllocConcExtra.emptyFor i := by
  suffices h : ∀ {as : List Allocation}, findAllocation i as = none →
      (as.map fun a => getExtra xs a.allocId).find? (fun e => Nat.beq e.allocId i) = none by
    change (match List.find? (fun e => Nat.beq e.allocId i) (syncExtrasWithMem m xs) with
      | some (e : AllocConcExtra) => e
      | none => AllocConcExtra.emptyFor i) = _
    unfold syncExtrasWithMem
    rw [h hF]
  intro as
  induction as with
  | nil => intro _; rfl
  | cons x as ih =>
    intro h
    unfold findAllocation at h
    dsimp only [List.map, List.find?]
    rw [extra_id]
    cases e : Nat.beq x.allocId i with
    | true => rw [e] at h; cases h
    | false => rw [e] at h; exact ih h

theorem extra_set_ne (xs : List AllocConcExtra) {E : AllocConcExtra} {i} (h : i ≠ E.allocId) :
    getExtra (setExtra xs E) i = getExtra xs i := by
  have h' : Nat.beq E.allocId i = false := by
    cases e : Nat.beq E.allocId i with
    | true => exact absurd (nat_eq_of_beq e).symm h
    | false => rfl
  unfold getExtra setExtra
  dsimp only [List.find?]
  rw [h']
  dsimp only
  rw [List.find?_filter]
  rw [show (fun a : AllocConcExtra => decide ((!Nat.beq a.allocId E.allocId) = true ∧
      Nat.beq a.allocId i = true)) = (fun a => Nat.beq a.allocId i) from funext fun a => by
    cases h1 : Nat.beq a.allocId i with
    | false => cases Nat.beq a.allocId E.allocId <;> rfl
    | true =>
      cases h2 : Nat.beq a.allocId E.allocId with
      | false => rfl
      | true => rw [← nat_eq_of_beq h2, h1] at h'; cases h']

theorem get_set_ne : ∀ {α} {xs : List α} {i j v}, j ≠ i →
    listGet? (Trusted.Concurrency.listSet xs i v) j = listGet? xs j
  | _, [], _, _, _, _ => rfl
  | _, _ :: _, 0, 0, _, h => absurd rfl h
  | _, _ :: _, 0, _ + 1, _, _ => rfl
  | _, _ :: _, _ + 1, 0, _, _ => rfl
  | _, _ :: xs, i + 1, j + 1, _, h => get_set_ne (xs := xs) fun e => h (congrArg Nat.succ e)

theorem get_set_eq : ∀ {α} {xs : List α} {i v x}, listGet? xs i = some x →
    listGet? (Trusted.Concurrency.listSet xs i v) i = some v
  | _, [], _, _, _, h => by cases h
  | _, _ :: _, 0, _, _, _ => rfl
  | _, _ :: xs, i + 1, _, _, h => get_set_eq (xs := xs) h

theorem ThreadOk.sync {p a o m ex ph loc t} (h : ThreadOk p a o m ex ph loc t)
    {al} (hF : findAllocation a m.allocations = some al) :
    ThreadOk p a o m (syncExtrasWithMem m ex) ph loc t where
  fenced := h.fenced
  rel := h.rel
  cur := by rw [extra_sync _ hF]; exact h.cur
  pc := h.pc
  held := fun b e => by rw [extra_sync _ hF]; exact h.held b e
  loc := fun i e => by
    let ⟨r, h1, h2, h3⟩ := h.loc i e
    exact ⟨r, h1, h2, by rw [extra_sync _ h2]; exact h3⟩

/-- A step of thread `tid` preserves the invariant if it leaves the
allocations of the other threads alone and keeps what they know. -/
theorem Inv.step {p a o v n ph loc m ex ts} (I : Inv p a o v n ph loc m ex ts)
    {tid t t' ph' loc' m' ex'} (ht : listGet? ts tid = some t)
    (hal : ∃ al, findAllocation a m'.allocations = some al ∧
      AllocOk o (v + count (set ph tid ph') n) al ∧
      LockOk a o (flagOf al o) (Free (set ph tid ph')) (getExtra ex' a))
    (htop : Le (top o (getExtra ex a)) (top o (getExtra ex' a)))
    (hoth : ∀ i x, i ≠ a → loc tid ≠ some i → findAllocation i m.allocations = some x →
      findAllocation i m'.allocations = some x ∧ getExtra ex' i = getExtra ex i)
    (hheld : ∀ j b, j ≠ tid → ph j = .own b → Same o (getExtra ex a) (getExtra ex' a))
    (hfresh : ∀ i, m'.nextAllocId ≤ i → findAllocation i m'.allocations = none)
    (hone : ∀ b, ph' = .own b → (∃ c, ph tid = .own c) ∨ Free ph)
    (hloc : ∀ i, loc' = some i → i ≠ a ∧ ∀ j, j ≠ tid → loc j ≠ some i)
    (ht' : ThreadOk p a o m' ex' ph' loc' t') :
    Inv p a o v n (set ph tid ph') (set loc tid loc') m' (syncExtrasWithMem m' ex')
      (Trusted.Concurrency.listSet ts tid t') := by
  let ⟨al, hF, hA, hK⟩ := hal
  have dom : tid < n := (I.num tid).mpr ⟨t, ht⟩
  refine ⟨I.small, ⟨al, hF, hA, by rw [extra_sync _ hF]; exact hK⟩, hfresh,
    fun i hi => extra_none _ hi, fun j => ?_, fun j u hu => ?_, fun i j b c hi hj => ?_,
    fun j i hi => ?_, fun i j x hi hj => ?_, fun j x hx => ?_⟩
  · by_cases e : j = tid
    · subst e; exact ⟨fun _ => ⟨t', get_set_eq ht⟩, fun _ => dom⟩
    · rw [get_set_ne e]; exact I.num j
  · by_cases e : j = tid
    · subst e
      rw [get_set_eq ht] at hu; cases hu
      rw [set_eq, set_eq]; exact ht'.sync hF
    · rw [get_set_ne e] at hu
      rw [set_ne e, set_ne e]
      have h := I.threads j u hu
      refine ThreadOk.sync ⟨h.fenced, h.rel, le_trans h.cur htop, h.pc, fun b hb =>
        range_same (hheld j b e hb) (h.held b hb), fun i hi => ?_⟩ hF
      let ⟨r, h1, h2, h3⟩ := h.loc i hi
      let ⟨k1, k2⟩ := hoth i _ (I.local_ne j i hi) (fun h' => e (I.local_inj j tid i hi h')) h2
      exact ⟨r, h1, k1, by rw [k2]; exact h3⟩
  · by_cases ei : i = tid
    · by_cases ej : j = tid
      · rw [ei, ej]
      · rw [ei, set_eq] at hi
        rw [set_ne ej] at hj
        cases hone b hi with
        | inl h => let ⟨c', h⟩ := h; exact absurd (I.one j tid _ _ hj h) ej
        | inr h => exact absurd hj (h j c)
    · by_cases ej : j = tid
      · rw [ej, set_eq] at hj
        rw [set_ne ei] at hi
        cases hone c hj with
        | inl h => let ⟨c', h⟩ := h; exact absurd (I.one i tid _ _ hi h) ei
        | inr h => exact absurd hi (h i b)
      · rw [set_ne ei] at hi; rw [set_ne ej] at hj
        exact I.one i j b c hi hj
  · by_cases e : j = tid
    · rw [e, set_eq] at hi; exact (hloc i hi).1
    · rw [set_ne e] at hi; exact I.local_ne j i hi
  · by_cases ei : i = tid
    · by_cases ej : j = tid
      · rw [ei, ej]
      · rw [ei, set_eq] at hi; rw [set_ne ej] at hj
        exact absurd hj ((hloc x hi).2 j ej)
    · by_cases ej : j = tid
      · rw [ej, set_eq] at hj; rw [set_ne ei] at hi
        exact absurd hi ((hloc x hj).2 i ei)
      · rw [set_ne ei] at hi; rw [set_ne ej] at hj
        exact I.local_inj i j x hi hj
  · by_cases e : j = tid
    · rw [e]; exact dom
    · rw [set_ne e] at hx; exact I.local_dom j x hx
/-! ## Allocations after a write -/

theorem find_replace_none {xs : List Allocation} {x x' : Allocation} {i : AllocId}
    (hx : findAllocation x'.allocId xs = some x) (h : findAllocation i xs = none) :
    findAllocation i (replaceAllocation x' xs) = none := by
  rw [Anneal.MirSymExec.V2.findAllocation_replaceAllocation_ne i x' (fun e => by rw [e, h] at hx; cases hx)]
  exact h

theorem find_append_none : ∀ {xs : List Allocation} {i : AllocId} {x : Allocation},
    findAllocation i xs = none → x.allocId ≠ i → findAllocation i (xs ++ [x]) = none
  | [], i, x, _, h => by
    change (if Nat.beq x.allocId i then some x else none) = _
    cases e : Nat.beq x.allocId i with
    | true => exact absurd (nat_eq_of_beq e) h
    | false => rfl
  | y :: ys, i, x, h, hx => by
    unfold findAllocation at h
    change (if Nat.beq y.allocId i then some y else findAllocation i (ys ++ [x])) = _
    cases e : Nat.beq y.allocId i with
    | true => rw [e] at h; cases h
    | false => rw [e] at h; exact find_append_none h hx

theorem find_map_none {i} {f : Allocation → Allocation} (hf : ∀ a, (f a).allocId = a.allocId) :
    ∀ {xs : List Allocation}, findAllocation i xs = none → findAllocation i (xs.map f) = none
  | [], _ => rfl
  | x :: xs, h => by
    unfold findAllocation at h
    change (if Nat.beq (f x).allocId i then some (f x) else findAllocation i (xs.map f)) = _
    rw [hf]
    cases e : Nat.beq x.allocId i with
    | true => rw [e] at h; cases h
    | false => rw [e] at h; exact find_map_none hf h

theorem splice_length {l x : List AllocByte} {o : Nat} (h : o + x.length ≤ l.length) :
    (l.take o ++ x ++ l.drop (o + x.length)).length = l.length := by
  rw [List.length_append, List.length_append, List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) h)]
  exact Nat.add_sub_cancel' h

theorem splice_after {l x : List AllocByte} {o d : Nat} (h : o + x.length ≤ l.length) :
    (l.take o ++ x ++ l.drop (o + x.length)).drop (o + x.length + d) =
      l.drop (o + x.length + d) := by
  have hL : (l.take o ++ x).length = o + x.length := by
    rw [List.length_append, List.length_take,
      Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) h)]
  rw [← List.drop_drop, List.drop_left' hL, List.drop_drop]

theorem splice_at {l x : List AllocByte} {o : Nat} (h : o + x.length ≤ l.length) :
    ((l.take o ++ x ++ l.drop (o + x.length)).drop o).take x.length = x := by
  have hT : (l.take o).length = o := by
    rw [List.length_take]; exact Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) h)
  rw [List.append_assoc, List.drop_left' hT, List.take_left' rfl]

/-- Writing the flag byte keeps the protected integer. -/
theorem flag_write {a o k b} {m : MemoryState} {al : Allocation}
    (hF : findAllocation a m.allocations = some al) (hA : AllocOk o k al) :
    ∃ al', findAllocation a (updateAllocBytes m a o (bb b)).allocations = some al' ∧
      AllocOk o k al' := by
  have hF' := find_map (f := fun x => if Nat.beq x.allocId a then
    { x with bytes := spliceBytes x.bytes o (bb b) } else x)
    (fun x => by cases Nat.beq x.allocId a <;> rfl) hF
  rw [find_id hF, nat_beq_refl] at hF'
  have h1 : o + (bb b).length ≤ al.bytes.length :=
    Nat.le_trans (Nat.add_le_add_left (by cases b <;> decide) _) hA.bound
  refine ⟨_, hF', hA.live, hA.mu, ?_, hA.align, ?_⟩
  · exact Nat.le_trans hA.bound (Nat.le_of_eq (splice_length h1).symm)
  · have h := congrArg (fun l => decodeValV2 profileV2TargetEndian u64 (List.take 8 l))
      (splice_after (d := 7) h1)
    exact h.trans hA.data

theorem flag_other {a o i bs} {m : MemoryState} {x : Allocation} (h : i ≠ a)
    (hF : findAllocation i m.allocations = some x) :
    findAllocation i (updateAllocBytes m a o bs).allocations = some x := by
  have hF' := find_map (f := fun x => if Nat.beq x.allocId a then
    { x with bytes := spliceBytes x.bytes o bs } else x)
    (fun x => by cases Nat.beq x.allocId a <;> rfl) hF
  rw [find_id hF] at hF'
  rw [show Nat.beq i a = false from by
    cases e : Nat.beq i a with
    | true => exact absurd (nat_eq_of_beq e) h
    | false => rfl] at hF'
  exact hF'

theorem flag_none {a o i bs} {m : MemoryState} (hF : findAllocation i m.allocations = none) :
    findAllocation i (updateAllocBytes m a o bs).allocations = none :=
  find_map_none (f := fun x => if Nat.beq x.allocId a then
    { x with bytes := spliceBytes x.bytes o bs } else x)
    (fun x => by cases Nat.beq x.allocId a <;> rfl) hF

theorem AllocOk.lookup {a o k} {m : MemoryState} {al : Allocation}
    (hF : findAllocation a m.allocations = some al) (hA : AllocOk o k al) :
    lookupLiveAllocRange m a o 1 = some al := by
  unfold lookupLiveAllocRange
  rw [hF]
  change (if (al.live && Nat.ble (o + 1) al.bytes.length) = true then some al else none) = _
  rw [hA.live, nat_ble_true (Nat.le_trans (Nat.add_le_add_left (by decide) _) hA.bound)]; rfl

/-! ## The steps preserve the invariant -/

theorem ThreadOk.settle {p a o m ex ph loc t} (h : ThreadOk p a o m ex ph loc t) :
    ThreadOk p a o m ex ph loc (settleWaitEpisode t) := by
  unfold settleWaitEpisode
  cases t.waitEpisodeDepth with
  | none => exact h
  | some d =>
    dsimp only
    cases Nat.blt t.frames.length d with
    | false => exact h
    | true => exact ⟨h.fenced, h.rel, h.cur, h.pc, h.held, h.loc⟩

theorem ThreadOk.tick {p a o m ex ph loc t} (h : ThreadOk p a o m ex ph loc t) :
    ThreadOk p a o m ex ph loc (tickThreadHb t) :=
  ⟨h.fenced, h.rel, h.cur, h.pc, fun b e => range_mono (hle_tick _ _) (h.held b e), fun i e =>
    let ⟨r, h1, h2, h3⟩ := h.loc i e
    ⟨r, h1, h2, range_mono (hle_tick _ _) h3⟩⟩

section
variable {p : PtrVal} {a : AllocId} {v n : Nat} {ph : Nat → Ph} {loc : Nat → Option AllocId}
  {s : ConcurrentState} {tid : ThreadId} {th : ConcThreadState}

abbrev off (p : PtrVal) : Nat := p.offsetBytes.toNat

/-- The invariant of a machine state. -/
abbrev Ok (p : PtrVal) (a : AllocId) (v n : Nat) (ph : Nat → Ph) (loc : Nat → Option AllocId)
    (s : ConcurrentState) : Prop :=
  Inv p a (off p) v n ph loc s.mem s.concExtras s.threads

theorem Inv.liveMem (I : Ok p a v n ph loc s) : Live a (off p) s.mem :=
  let ⟨al, hF, hA, _⟩ := I.mem
  ⟨I.small, al, hF, hA.live, hA.bound, hA.align⟩

/-- Changing only the frames or the status. -/
theorem Inv.frame (I : Ok p a v n ph loc s) (hth : listGet? s.threads tid = some th) {fs st}
    (hpc : (st = .active ∧ PC p a (ph tid) (loc tid) fs) ∨
      ((∃ out, st = .finished out) ∧ fs = [] ∧ ph tid = .post ∧ loc tid = none)) :
    Ok p a v n ph loc (next s tid th fs st) := by
  have T := I.threads tid th hth
  have h := I.step (ph' := ph tid) (loc' := loc tid) (m' := s.mem) (ex' := s.concExtras)
    (t' := tickThreadHb (settleWaitEpisode { th with frames := fs, status := st })) hth
    (by rw [set_same]; exact I.mem) (le_refl _) (fun _ _ _ _ h => ⟨h, rfl⟩)
    (fun _ _ _ _ _ _ => rfl) I.fresh (fun b e => .inl ⟨b, e⟩)
    (fun i e => ⟨I.local_ne tid i e, fun j hj h => hj (I.local_inj j tid i h e)⟩)
    (ThreadOk.tick (ThreadOk.settle ⟨T.fenced, T.rel, T.cur, hpc, T.held, T.loc⟩))
  rw [set_same, set_same] at h
  exact h

/-- One access to the memory of an allocation, as `applyMemAccesses` runs it. -/
theorem acc_read {tid H i o sz rest} {ex : List AllocConcExtra} {E'}
    (h : applyNaReadRange tid H o sz (getExtra ex i) = .ok E') :
    applyMemAccesses tid H (⟨.read, i, o, sz⟩ :: rest) ex =
      applyMemAccesses tid H rest (setExtra ex E') := by
  rw [show applyMemAccesses tid H (⟨.read, i, o, sz⟩ :: rest) ex =
    (match applyNaReadRange tid H o sz (getExtra ex i) with
      | .error k => .error k
      | .ok ex' => applyMemAccesses tid H rest (setExtra ex ex')) from rfl, h]

theorem extra_set' {xs : List AllocConcExtra} {E : AllocConcExtra} {i} (h : E.allocId = i) :
    getExtra (setExtra xs E) i = E := by rw [← h]; exact extra_set xs E

theorem Inv.incr (I : Ok p a v n ph loc s) (hth : listGet? s.threads tid = some th)
    (hp : ph tid = .own false) (hl : loc tid = none) (hst : th.status = .active)
    (hf : th.frames = fB p 2 1 [U, V (.ptr p), D, D, U, F p a 8, D, D, D]) :
    ∃ s', evalNonAtomicConcStepV2 P tid s th = .step s' ∧
      Ok p a v n (set ph tid (.own true)) (set loc tid none) s' := by
  let ⟨al, hF, hA, hK⟩ := I.mem
  have T := I.threads tid th hth
  have hH := T.held false hp
  have hE : (getExtra s.concExtras a).allocId = a := extra_id _ _
  let ⟨E1, h1, t1, q1⟩ := na_read (tid := tid) (o' := off p + 8) (n := 8) hH (Nat.le_refl _) (Nat.le_refl _)
  have hG1 := extra_set' (xs := s.concExtras) (t1.id.trans hE)
  let ⟨E2, h2, t2, q2⟩ := na_write (tid := tid) t1.range
  let E3 := removeOverlappingPools E2 (off p + 8) 8
  have hG3 : getExtra (setExtra (setExtra s.concExtras E1) E3) a = E3 :=
    extra_set' (xs := setExtra s.concExtras E1) (show E2.allocId = a from t2.id.trans (t1.id.trans hE))
  have t := touch_trans t1 t2
  have hX : applyMemAccesses tid th.hbClocks.hbCur [⟨.read, a, off p + 8, 8⟩,
      ⟨.write, a, off p + 8, 8⟩] s.concExtras = .ok (setExtra (setExtra s.concExtras E1) E3) := by
    rw [acc_read h1]
    rw [show applyMemAccesses tid th.hbClocks.hbCur [⟨.write, a, off p + 8, 8⟩]
        (setExtra s.concExtras E1) =
      (match applyNaWriteRange tid th.hbClocks.hbCur (off p + 8) 8
          (getExtra (setExtra s.concExtras E1) a) with
        | .error k => .error k
        | .ok ex' => .ok (setExtra (setExtra s.concExtras E1) ex')) from rfl, hG1, h2]
  let ⟨bs, hEn, hbs, hDe⟩ := Anneal.MirSymExec.V2.decodeValV2_encodeValV2_int
    (w := .i64) (s := false) (u_check (v + count ph n + 1))
  have hbs : bs.length = 8 := hbs
  have hstep := step_incr (tid := tid) I.small hF hA.live hA.mu hA.bound hA.align hA.data hEn hbs hst hf hX
  refine ⟨_, hstep, ?_⟩
  have hB : off p + 8 + bs.length ≤ al.bytes.length := by rw [hbs]; exact hA.bound
  let al' : Allocation :=
    { al with bytes := al.bytes.take (off p + 8) ++ bs ++ al.bytes.drop (off p + 8 + bs.length) }
  have hid : al'.allocId = a := show al.allocId = a from find_id hF
  have hF' : findAllocation a (wrote s.mem al (off p) bs).allocations = some al' := by
    have h := Anneal.MirSymExec.V2.findAllocation_replaceAllocation_same s.mem.allocations al al' (by rw [hid]; exact hF)
    rw [hid] at h; exact h
  have hc : count (set ph tid (.own true)) n = count ph n + 1 := by
    have h := count_set (f := ph) (x := .own true) ((I.num tid).mpr ⟨th, hth⟩)
    rw [hp] at h; exact h
  have hnf : ¬Free ph := fun h => h tid false hp
  have hP : findPool E3 (off p) 1 = findPool (getExtra s.concExtras a) (off p) 1 := by
    refine (pool_remove ?_).trans ?_
    · unfold rangeOverlaps
      rw [show Nat.blt (off p + 8) (off p + 1) = false from by
        cases e : Nat.blt (off p + 8) (off p + 1) with
        | false => rfl
        | true => exact absurd (Nat.lt_of_add_lt_add_left (Nat.le_of_ble_eq_true e)) (by decide)]
      exact Bool.and_false _
    · unfold findPool; rw [q2, q1]
  have hO : ∀ j b, j ≠ tid → ph j ≠ .own b := fun j b hj h => hj (I.one j tid _ _ h hp)
  have h := I.step (ph' := .own true) (loc' := none) (m' := wrote s.mem al (off p) bs)
    (ex' := setExtra (setExtra s.concExtras E1) E3)
    (t' := tickThreadHb (settleWaitEpisode { th with
      frames := fB p 2 2 [U, V (.ptr p), D, D, U, F p a 8, D, D, D], status := .active })) hth
    ⟨al', hF', ⟨hA.live, hA.mu, Nat.le_trans hA.bound (Nat.le_of_eq (splice_length hB).symm), hA.align, ?_⟩,
      ?_⟩ ?_ (fun i x hi _ hx => ⟨?_, ?_⟩)
    (fun j b hj h => absurd h (hO j b hj))
    (fun i hi => find_replace_none (x := al) (x' := al') (by rw [hid]; exact hF) (I.fresh i hi))
    (fun _ _ => .inl ⟨false, hp⟩) (fun _ h => by cases h)
    (ThreadOk.tick (ThreadOk.settle ⟨T.fenced, T.rel, ?_, .inl ⟨rfl, .c022⟩, fun _ _ => ?_,
      fun _ h => by cases h⟩))
  · exact h
  · rw [hc]
    unfold Data
    have h := splice_at hB
    rw [hbs] at h
    have h' : (al'.bytes.drop (off p + 8)).take 8 = bs := by
      change ((al.bytes.take (off p + 8) ++ bs ++ al.bytes.drop (off p + 8 + bs.length)).drop _).take 8 = _
      rw [hbs]; exact h
    rw [h']; exact hDe
  · rw [hG3]
    refine ⟨t2.id.trans (t1.id.trans hE), ?_, fun e => ?_, fun pl e => ?_⟩
    · have h := t.other (off p) (.inl (Nat.lt_add_of_pos_right (by decide)))
      change FlagCell _ (getCellClock E2 (off p))
      rw [h]; exact hK.flag
    · rw [hP] at e; exact absurd (hK.none e).1 hnf
    · rw [hP] at e
      have Q := hK.some pl e
      let ⟨T, hT⟩ := Q.opened
      exact ⟨Q.off, Q.size, Q.ne, Q.msg, T, fun m hm hb =>
        (hT m hm hb).imp id fun h => absurd h.2.2 hnf⟩
  · rw [hG3]; unfold top; rw [hP]; exact le_refl _
  · change findAllocation i (replaceAllocation al' s.mem.allocations) = _
    rw [Anneal.MirSymExec.V2.findAllocation_replaceAllocation_ne i al' (fun e => hi (e.symm.trans hid))]
    exact hx
  · rw [extra_set_ne _ (show i ≠ E3.allocId from fun e => hi (e.trans (t2.id.trans (t1.id.trans hE)))),
      extra_set_ne _ (fun e => hi (e.trans (t1.id.trans hE)))]
  · rw [hG3]; unfold top; rw [hP]; exact T.cur
  · rw [hG3]; exact t.range
end

section
variable {p : PtrVal} {a : AllocId} {v n : Nat} {ph : Nat → Ph} {loc : Nat → Option AllocId}
  {s : ConcurrentState} {tid : ThreadId} {th : ConcThreadState}

theorem W_inj {r r' : Bool} (h : W r = W r') : r = r' := by
  cases r <;> cases r' <;> first | rfl | cases h

theorem Inv.borrow {r} (I : Ok p a v n ph loc s) (hth : listGet? s.threads tid = some th)
    (hp : ph tid = W r) (hst : th.status = .active)
    (hf : th.frames = fT p 1 0 [N, V (.ptr p), N, V (R r), N, N, N]) :
    ∃ s', evalNonAtomicConcStepV2 P tid s th = .step s' ∧
      Ok p a v n (set ph tid (W r)) (set loc tid (some s.mem.nextAllocId)) s' := by
  let ⟨al, hF, hA, hK⟩ := I.mem
  have T := I.threads tid th hth
  let i := s.mem.nextAllocId
  have hN : findAllocation i s.mem.allocations = none := I.fresh i (Nat.le_refl _)
  have hia : i ≠ a := fun e => by rw [e, hF] at hN; cases hN
  have hR : RangeLe th.hbClocks.hbCur 0 2 (getExtra s.concExtras i) := by
    rw [I.clean i hN]
    exact fun b _ _ => ⟨Nat.zero_le _, fun t => by
      change hbGet [] t ≤ _; rw [hget_nil]; exact Nat.zero_le _, rfl⟩
  let ⟨E1, h1, t1, _⟩ := na_read (tid := tid) (o' := 0) (n := 2) hR (Nat.le_refl _) (Nat.le_refl _)
  have hE : E1.allocId = i := t1.id.trans (extra_id _ _)
  have hX := acc_read (rest := []) h1
  have hstep := step_borrow (tid := tid) hN hst hf hX
  refine ⟨_, hstep, ?_⟩
  have hGa : getExtra (setExtra s.concExtras E1) a = getExtra s.concExtras a :=
    extra_set_ne _ (fun e => hia (hE.symm.trans e.symm))
  have h := I.step (ph' := W r) (loc' := some i) (m' := grow s.mem (resB r))
    (ex' := setExtra s.concExtras E1)
    (t' := tickThreadHb (settleWaitEpisode { th with
      frames := fT p 1 1 [N, V (.ptr p), Lp i, L i, N, N, N], status := .active })) hth
    ⟨al, find_append_old hF, by rw [← hp, set_same]; exact hA, by
      rw [← hp, set_same, hGa]; exact hK⟩
    (by rw [hGa]; exact le_refl _)
    (fun j x _ _ hx => ⟨find_append_old hx, extra_set_ne _ (fun e => by
      rw [e.trans hE, hN] at hx; cases hx)⟩)
    (fun _ _ _ _ _ _ => by rw [hGa])
    (fun j hj => find_append_none (I.fresh j (Nat.le_of_succ_le hj)) (fun e =>
      absurd (show j ≤ i from Nat.le_of_eq e.symm) (Nat.not_le_of_lt hj)))
    (fun b e => .inl ⟨b, hp.trans e⟩)
    (fun j e => by
      cases e
      refine ⟨hia, fun j hj h => ?_⟩
      let ⟨t, ht⟩ := (I.num j).mp (I.local_dom j i h)
      let ⟨_, _, h2, _⟩ := (I.threads j t ht).loc i h
      rw [hN] at h2; cases h2)
    (ThreadOk.tick (ThreadOk.settle ⟨T.fenced, T.rel, by rw [hGa]; exact T.cur,
      .inl ⟨rfl, .c311 r i⟩, fun b e => by rw [hGa]; exact T.held b (hp.trans e), fun j e => by
        cases e
        exact ⟨r, rfl, find_append hN rfl, by rw [extra_set' hE]; exact t1.range⟩⟩))
  exact h

theorem Inv.test {r i} (I : Ok p a v n ph loc s) (hth : listGet? s.threads tid = some th)
    (hp : ph tid = W r) (hl : loc tid = some i) (hst : th.status = .active)
    (hf : th.frames = fT p 1 4 [N, V (.ptr p), Lp i, L i, D, D, D]) :
    ∃ s', evalNonAtomicConcStepV2 P tid s th = .step s' ∧
      Ok p a v n (set ph tid (W r)) (set loc tid (some i)) s' := by
  let ⟨al, hF, hA, hK⟩ := I.mem
  have T := I.threads tid th hth
  have hia : i ≠ a := I.local_ne tid i hl
  let ⟨r', hr, hLoc, hR⟩ := T.loc i hl
  have hr : r' = r := W_inj (hr.symm.trans hp)
  subst hr
  let ⟨E1, h1, t1, _⟩ := na_read (tid := tid) (o' := 0) (n := 2) hR (Nat.le_refl _) (Nat.le_refl _)
  have hE : E1.allocId = i := t1.id.trans (extra_id _ _)
  have hX := acc_read (rest := []) h1
  have hstep := step_test (tid := tid) hLoc hst hf hX
  refine ⟨_, hstep, ?_⟩
  have hGa : getExtra (setExtra s.concExtras E1) a = getExtra s.concExtras a :=
    extra_set_ne _ (fun e => hia (hE.symm.trans e.symm))
  have h := I.step (ph' := W r') (loc' := some i) (m' := s.mem)
    (ex' := setExtra s.concExtras E1)
    (t' := tickThreadHb (settleWaitEpisode { th with
      frames := fT p 2 0 [V (.bool r'), V (.ptr p), N, L i, D, D, D], status := .active })) hth
    ⟨al, hF, by rw [← hp, set_same]; exact hA, by rw [← hp, set_same, hGa]; exact hK⟩
    (by rw [hGa]; exact le_refl _)
    (fun j x _ hj hx => ⟨hx, extra_set_ne _ (fun e => hj (by rw [hl, e, hE]))⟩)
    (fun _ _ _ _ _ _ => by rw [hGa]) I.fresh (fun b e => .inl ⟨b, hp.trans e⟩)
    (fun j e => by
      cases e
      exact ⟨hia, fun j hj h => hj (I.local_inj j tid i h hl)⟩)
    (ThreadOk.tick (ThreadOk.settle ⟨T.fenced, T.rel, by rw [hGa]; exact T.cur,
      .inl ⟨rfl, .c320 r' i⟩, fun b e => by rw [hGa]; exact T.held b (hp.trans e), fun j e => by
        cases e
        exact ⟨r', rfl, hLoc, by rw [extra_set' hE]; exact t1.range⟩⟩))
  exact h

theorem Inv.free {r i} (I : Ok p a v n ph loc s) (hth : listGet? s.threads tid = some th)
    (hp : ph tid = W r) (hl : loc tid = some i) (hst : th.status = .active)
    (hf : th.frames = fT p 2 0 [V (.bool r), V (.ptr p), N, L i, D, D, D]) :
    ∃ s', evalNonAtomicConcStepV2 P tid s th = .step s' ∧
      Ok p a v n (set ph tid (W r)) (set loc tid none) s' := by
  let ⟨al, hF, hA, hK⟩ := I.mem
  have T := I.threads tid th hth
  have hia : i ≠ a := I.local_ne tid i hl
  let ⟨r', hr, hLoc, hR⟩ := T.loc i hl
  have hr : r' = r := W_inj (hr.symm.trans hp)
  subst hr
  let ⟨E1, h1, t1, _⟩ := na_write (tid := tid) hR
  let E2 := removeOverlappingPools E1 0 2
  have hE : E2.allocId = i := t1.id.trans (extra_id _ _)
  have hX : applyMemAccesses tid th.hbClocks.hbCur [⟨.dealloc, i, 0, 2⟩] s.concExtras =
      .ok (setExtra s.concExtras E2) := by
    rw [show applyMemAccesses tid th.hbClocks.hbCur [⟨.dealloc, i, 0, 2⟩] s.concExtras =
      (match applyNaWriteRange tid th.hbClocks.hbCur 0 2 (getExtra s.concExtras i) with
        | .error k => .error k
        | .ok ex' => .ok (setExtra s.concExtras ex')) from rfl, h1]
  have hstep := step_free (tid := tid) hLoc hst hf hX
  refine ⟨_, hstep, ?_⟩
  have hGa : getExtra (setExtra s.concExtras E2) a = getExtra s.concExtras a :=
    extra_set_ne _ (fun e => hia (hE.symm.trans e.symm))
  let x' : Allocation := { stk i (resB r') with live := false }
  have hne : ∀ {j x}, j ≠ i → findAllocation j s.mem.allocations = some x →
      findAllocation j (replaceAllocation x' s.mem.allocations) = some x := fun hj hx => by
    rw [Anneal.MirSymExec.V2.findAllocation_replaceAllocation_ne _ x' (fun e => hj e.symm)]; exact hx
  have h := I.step (ph' := W r') (loc' := none) (m' := freed s.mem i (resB r'))
    (ex' := setExtra s.concExtras E2)
    (t' := tickThreadHb (settleWaitEpisode { th with
      frames := fT p 2 1 [V (.bool r'), V (.ptr p), N, D, D, D, D], status := .active })) hth
    ⟨al, hne (fun e => hia e.symm) hF, by rw [← hp, set_same]; exact hA, by
      rw [← hp, set_same, hGa]; exact hK⟩
    (by rw [hGa]; exact le_refl _)
    (fun j x _ hj hx => ⟨hne (fun e => hj (by rw [hl, e])) hx,
      extra_set_ne _ (fun e => hj (by rw [hl, e, hE]))⟩)
    (fun _ _ _ _ _ _ => by rw [hGa])
    (fun j hj => find_replace_none (x := stk i (resB r')) (x' := x') hLoc (I.fresh j hj))
    (fun b e => .inl ⟨b, hp.trans e⟩) (fun _ e => by cases e)
    (ThreadOk.tick (ThreadOk.settle ⟨T.fenced, T.rel, by rw [hGa]; exact T.cur,
      .inl ⟨rfl, .c321 r'⟩, fun b e => by rw [hGa]; exact T.held b (hp.trans e), fun j e => by
        cases e⟩))
  exact h

/-- A compare-exchange keeps the invariant; if it succeeds, the thread becomes
the holder. -/
theorem Inv.cas {r m E th' g} (I : Ok p a v n ph loc s) (hth : listGet? s.threads tid = some th)
    (hp : ph tid = .pre) (hst : th.status = .active)
    (C : CasPost a (off p) (Free ph) s th r m E th') :
    Ok p a v n (set ph tid (W r)) (set loc tid none)
      (atom s tid (fT p 1 0 [N, V (.ptr p), N, V (R r), N, N, N]) m (setExtra s.concExtras E) th' g) := by
  let ⟨al, hF, hA, hK⟩ := I.mem
  have T := I.threads tid th hth
  have hE : E.allocId = a := (C.lock [] True (fun _ _ => trivial)).id
  have hG : getExtra (setExtra s.concExtras E) a = E := extra_set' hE
  have hc : count (set ph tid (W r)) n = count ph n := by
    have h := count_set (f := ph) (x := W r) ((I.num tid).mpr ⟨th, hth⟩)
    rw [hp] at h; cases r <;> exact h
  have hfree : r = false → Free ph → Free (set ph tid (W r)) := fun e h => by
    rw [e, show W false = ph tid from hp.symm, set_same]; exact h
  have hal : ∃ al', findAllocation a m.allocations = some al' ∧
      AllocOk (off p) (v + count ph n) al' := by
    cases C.mem with
    | inl e => rw [e]; exact ⟨al, hF, hA⟩
    | inr e => rw [e]; exact flag_write hF hA
  let ⟨al', hF', hA'⟩ := hal
  have h := I.step (ph' := W r) (loc' := none) (m' := m) (ex' := setExtra s.concExtras E)
    (t' := tickThreadHb { th' with frames := fT p 1 0 [N, V (.ptr p), N, V (R r), N, N, N] }) hth
    ⟨al', hF', by rw [hc]; exact hA', by rw [hG]; exact C.lock _ _ hfree⟩
    (by rw [hG]; exact C.top)
    (fun i x hi _ hx => ⟨by
      cases C.mem with
      | inl e => rw [e]; exact hx
      | inr e => rw [e]; exact flag_other hi hx, extra_set_ne _ (fun e => hi (e.trans hE))⟩)
    (fun _ _ _ _ => by rw [hG]; exact C.same)
    (fun i hi => by
      cases C.mem with
      | inl e => rw [e] at hi ⊢; exact I.fresh i hi
      | inr e => rw [e] at hi ⊢; exact flag_none (I.fresh i hi))
    (fun b e => .inr (C.won (by cases r with | true => rfl | false => cases e)).1)
    (fun _ e => by cases e)
    (ThreadOk.tick ⟨C.fenced.trans T.fenced, C.rel.trans T.rel, by rw [hG]; exact C.cur,
      .inl ⟨C.status.trans hst, .c310 r⟩, fun b e => by
        rw [hG]; exact (C.won (by cases r with | true => rfl | false => cases e)).2, fun _ e => by
        cases e⟩)
  exact h

/-- Releasing the lock keeps the invariant and leaves the lock free. -/
theorem Inv.store {m E th' g} (I : Ok p a v n ph loc s) (hth : listGet? s.threads tid = some th)
    (hp : ph tid = .own true) (hst : th.status = .active)
    (C : StorePost a (off p) s th m E th') :
    Ok p a v n (set ph tid .post) (set loc tid none)
      (atom s tid (fR p 1 0 [U, V (.ptr p), U, N, N]) m (setExtra s.concExtras E) th' g) := by
  let ⟨al, hF, hA, hK⟩ := I.mem
  have T := I.threads tid th hth
  have hE : E.allocId = a := (C.lock [] True trivial).id
  have hG : getExtra (setExtra s.concExtras E) a = E := extra_set' hE
  have hc : count (set ph tid .post) n = count ph n := by
    have h := count_set (f := ph) (x := .post) ((I.num tid).mpr ⟨th, hth⟩)
    rw [hp] at h; exact Nat.add_right_cancel h
  have hfree : Free (set ph tid .post) := fun j b h => by
    by_cases e : j = tid
    · rw [e, set_eq] at h; cases h
    · rw [set_ne e] at h; exact e (I.one j tid _ _ h hp)
  have hal : ∃ al', findAllocation a m.allocations = some al' ∧
      AllocOk (off p) (v + count ph n) al' := by
    cases C.mem with
    | inl e => rw [e]; exact ⟨al, hF, hA⟩
    | inr e => rw [e]; exact flag_write hF hA
  let ⟨al', hF', hA'⟩ := hal
  have h := I.step (ph' := .post) (loc' := none) (m' := m) (ex' := setExtra s.concExtras E)
    (t' := tickThreadHb { th' with frames := fR p 1 0 [U, V (.ptr p), U, N, N] }) hth
    ⟨al', hF', by rw [hc]; exact hA', by rw [hG]; exact C.lock _ _ hfree⟩
    (by rw [hG]; exact C.top)
    (fun i x hi _ hx => ⟨by
      cases C.mem with
      | inl e => rw [e]; exact hx
      | inr e => rw [e]; exact flag_other hi hx, extra_set_ne _ (fun e => hi (e.trans hE))⟩)
    (fun _ _ _ _ => by rw [hG]; exact C.same)
    (fun i hi => by
      cases C.mem with
      | inl e => rw [e] at hi ⊢; exact I.fresh i hi
      | inr e => rw [e] at hi ⊢; exact flag_none (I.fresh i hi))
    (fun b e => by cases e) (fun _ e => by cases e)
    (ThreadOk.tick ⟨C.fenced.trans T.fenced, C.rel.trans T.rel, by rw [hG]; exact C.cur,
      .inl ⟨C.status.trans hst, .c210⟩, fun _ e => (by cases e), fun _ e => by cases e⟩)
  exact h
end

/-! ## Every scheduler choice preserves the invariant -/

section
variable {p : PtrVal} {a : AllocId} {v n : Nat} {ph : Nat → Ph} {loc : Nat → Option AllocId}
  {s : ConcurrentState} {tid : ThreadId} {th : ConcThreadState}

/-- The invariant for some ghost state. -/
def Good (p : PtrVal) (a : AllocId) (v n : Nat) (s : ConcurrentState) : Prop :=
  ∃ ph loc, Ok p a v n ph loc s

theorem mem_get : ∀ {α} {xs : List α} {x}, x ∈ xs → ∃ i, listGet? xs i = some x
  | _, _ :: _, _, .head _ => ⟨0, rfl⟩
  | _, _ :: _, _, .tail _ h => let ⟨i, hi⟩ := mem_get h; ⟨i + 1, hi⟩

theorem Inv.unfenced (I : Ok p a v n ph loc s) (hth : listGet? s.threads tid = some th) :
    (scAnyFenced s.threads || th.scFenced) = false := by
  rw [(I.threads tid th hth).fenced, Bool.or_false]
  exact List.any_eq_false.mpr fun x hx h => by
    let ⟨i, hi⟩ := mem_get hx
    rw [(I.threads i x hi).fenced] at h; cases h

abbrev casAt (p : PtrVal) (a : AllocId) : List FrameState :=
  fT p 0 8 [N, V (.ptr p), N, N, F p a 0, O 2, O 0]
abbrev storeAt (p : PtrVal) (a : AllocId) : List FrameState :=
  fR p 0 5 [U, V (.ptr p), U, F p a 0, O 1]

theorem pc_cas {q l} (h : PC p a q l (casAt p a)) : q = .pre ∧ l = none := by
  cases h; exact ⟨rfl, rfl⟩
theorem pc_store {q l} (h : PC p a q l (storeAt p a)) : q = .own true ∧ l = none := by
  cases h; exact ⟨rfl, rfl⟩

/-- Away from the two atomic operations, exactly `stepNormal` is enabled. -/
theorem try_na {q l fs} (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active) (hf : th.frames = fs) (hP : PC p a q l fs)
    (h1 : fs ≠ casAt p a) (h2 : fs ≠ storeAt p a) (act : ConcThreadAction) :
    tryConcStepV2 P s ⟨tid, act⟩ = match act with
      | .stepNormal => some (evalNonAtomicConcStepV2 P tid s th)
      | .atomicSelect _ _ _ _ => none := by
  unfold tryConcStepV2
  rw [hth]; dsimp only
  rw [hst]; dsimp only
  rw [hf]
  cases hP <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | (cases act <;> rfl)

/-- Every non-atomic step succeeds. -/
theorem na_sound (I : Ok p a v n ph loc s) (hW : PtrOk p) (hA : p.allocId = some a)
    (hth : listGet? s.threads tid = some th) (hst : th.status = .active)
    (hP : PC p a (ph tid) (loc tid) th.frames)
    (h1 : th.frames ≠ casAt p a) (h2 : th.frames ≠ storeAt p a) :
    ∃ s', evalNonAtomicConcStepV2 P tid s th = .step s' ∧ Good p a v n s' := by
  cases step_na (tid := tid) hW hA I.liveMem hst rfl hP with
  | inr h =>
    let ⟨fs, hP', e⟩ := h
    exact ⟨_, e, ph, loc, I.frame hth (.inl ⟨rfl, hP'⟩)⟩
  | inl h =>
    generalize hq : ph tid = q at h
    generalize hl : loc tid = l at h
    generalize hf : th.frames = fs at h
    cases h with
    | fin =>
      let ⟨o, e⟩ := step_fin (s := s) (tid := tid) hst hf
      exact ⟨_, e, ph, loc, I.frame hth (.inr ⟨⟨o, rfl⟩, rfl, hq, hl⟩)⟩
    | cas => exact absurd hf h1
    | store => exact absurd hf h2
    | incr => let ⟨s', e, I'⟩ := I.incr hth hq hl hst hf; exact ⟨s', e, _, _, I'⟩
    | borrow r => let ⟨s', e, I'⟩ := I.borrow hth hq hst hf; exact ⟨s', e, _, _, I'⟩
    | test r i => let ⟨s', e, I'⟩ := I.test hth hq hl hst hf; exact ⟨s', e, _, _, I'⟩
    | free r i => let ⟨s', e, I'⟩ := I.free hth hq hl hst hf; exact ⟨s', e, _, _, I'⟩

theorem cas_sound (I : Ok p a v n ph loc s)
    (hth : listGet? s.threads tid = some th) (hst : th.status = .active)
    (hP : PC p a (ph tid) (loc tid) th.frames) (hf : th.frames = casAt p a) (i f t sp) :
    (applyAtomicCasOrc11 false tid .acquire .relaxed a (off p) 1 i t sp isF (bb true) s th = none ∧
      tryConcStepV2 P s ⟨tid, .atomicSelect i f t sp⟩ = none) ∨
    ∃ s', tryConcStepV2 P s ⟨tid, .atomicSelect i f t sp⟩ = some (.step s') ∧ Good p a v n s' := by
  let ⟨al, hF, hA, hK⟩ := I.mem
  have T := I.threads tid th hth
  rw [hf] at hP
  rw [try_cas I.liveMem hth hst hf (I.unfenced hth)]
  dsimp only
  cases cas (tid := tid) (th := th) i t sp (hA.lookup hF) rfl hK T.rel T.cur with
  | inl e => exact .inl ⟨e, by rw [e]⟩
  | inr h =>
    let ⟨r, m, E, th', g, e, C⟩ := h
    refine .inr ⟨_, ?_, _, _, I.cas (g := g) hth (pc_cas hP).1 hst C⟩
    rw [e]
    dsimp only
    rw [show decodeValV2 profileV2TargetEndian .bool (bb (!r)) = .ok (some (.bool (!r))) from by
      cases r <;> rfl]
    dsimp only
    rw [finish_cas hf]

theorem store_sound (I : Ok p a v n ph loc s)
    (hth : listGet? s.threads tid = some th) (hst : th.status = .active)
    (hP : PC p a (ph tid) (loc tid) th.frames) (hf : th.frames = storeAt p a) (i f t sp) :
    (applyAtomicStoreOrc11 tid .release a (off p) 1 f t (bb false) s th = none ∧
      tryConcStepV2 P s ⟨tid, .atomicSelect i f t sp⟩ = none) ∨
    ∃ s', tryConcStepV2 P s ⟨tid, .atomicSelect i f t sp⟩ = some (.step s') ∧ Good p a v n s' := by
  let ⟨al, hF, hA, hK⟩ := I.mem
  have T := I.threads tid th hth
  rw [hf] at hP
  have hp := (pc_store hP).1
  rw [try_store I.liveMem hth hst hf (I.unfenced hth)]
  dsimp only
  cases store (tid := tid) (th := th) f t (hA.lookup hF) rfl hK (fun h => h tid true hp)
    (T.held true hp) T.cur with
  | inl e => exact .inl ⟨e, by rw [e]⟩
  | inr h =>
    let ⟨m, E, th', g, e, C⟩ := h
    exact .inr ⟨_, by rw [e], _, _, I.store (g := g) hth hp hst C⟩

/-- No scheduler choice faults. -/
theorem try_sound (G : Good p a v n s) (hW : PtrOk p) (hA : p.allocId = some a)
    {act r} (h : tryConcStepV2 P s ⟨tid, act⟩ = some r) :
    ∃ s', r = .step s' ∧ Good p a v n s' := by
  let ⟨ph, loc, I⟩ := G
  cases hth : listGet? s.threads tid with
  | none => unfold tryConcStepV2 at h; rw [hth] at h; cases h
  | some th =>
    cases (I.threads tid th hth).pc with
    | inr h3 =>
      let ⟨⟨o, ho⟩, _⟩ := h3
      unfold tryConcStepV2 at h; rw [hth] at h; dsimp only at h; rw [ho] at h; cases h
    | inl h3 =>
    let ⟨hst, hP⟩ := h3
    by_cases h1 : th.frames = casAt p a
    · cases act with
      | stepNormal => rw [try_cas I.liveMem hth hst h1 (I.unfenced hth)] at h; cases h
      | atomicSelect i f t sp =>
        cases cas_sound I hth hst hP h1 i f t sp with
        | inl e => rw [e.2] at h; cases h
        | inr e => let ⟨s', e, G'⟩ := e; rw [e] at h; cases h; exact ⟨s', rfl, G'⟩
    · by_cases h2 : th.frames = storeAt p a
      · cases act with
        | stepNormal => rw [try_store I.liveMem hth hst h2 (I.unfenced hth)] at h; cases h
        | atomicSelect i f t sp =>
          cases store_sound I hth hst hP h2 i f t sp with
          | inl e => rw [e.2] at h; cases h
          | inr e => let ⟨s', e, G'⟩ := e; rw [e] at h; cases h; exact ⟨s', rfl, G'⟩
      · rw [try_na hth hst rfl hP h1 h2] at h
        cases act with
        | atomicSelect _ _ _ _ => cases h
        | stepNormal =>
          let ⟨s', e, G'⟩ := na_sound I hW hA hth hst hP h1 h2
          cases h; exact ⟨s', e, G'⟩

/-- No active thread is ever stuck. -/
theorem enabled (G : Good p a v n s)
    (hth : listGet? s.threads tid = some th) (hst : th.status = .active) :
    HasEnabledConcAction (tryConcStepV2 P) s tid := by
  let ⟨ph, loc, I⟩ := G
  let ⟨al, hF, hAl, hK⟩ := I.mem
  have T := I.threads tid th hth
  cases T.pc with
  | inr h3 => let ⟨⟨o, ho⟩, _⟩ := h3; rw [hst] at ho; cases ho
  | inl h3 =>
  let ⟨_, hP⟩ := h3
  by_cases h1 : th.frames = casAt p a
  · let ⟨i, t, hn⟩ := cas_enabled (tid := tid) (th := th) (hAl.lookup hF) rfl hK T.cur
    cases cas_sound I hth hst hP h1 i .bot t false with
    | inl e => exact absurd e.1 hn
    | inr e => let ⟨_, e, _⟩ := e; exact ⟨_, by rw [e]; rfl⟩
  · by_cases h2 : th.frames = storeAt p a
    · let ⟨f, t, hn⟩ := store_enabled (tid := tid) (th := th) (hAl.lookup hF) rfl hK T.cur
      cases store_sound I hth hst hP h2 0 f t false with
      | inl e => exact absurd e.1 hn
      | inr e => let ⟨_, e, _⟩ := e; exact ⟨_, by rw [e]; rfl⟩
    · exact ⟨.stepNormal, by rw [try_na hth hst rfl hP h1 h2]; rfl⟩

theorem step_good (hW : PtrOk p) (hA : p.allocId = some a) {s r} (G : Good p a v n s)
    (h : ConcStepV2 P s r) : ∃ s', r = .step s' ∧ Good p a v n s' := by
  let ⟨⟨tid, act⟩, hV, hE⟩ := h
  cases hV with
  | inr hV =>
    let ⟨th, hth, hst, hn, _⟩ := hV
    exact absurd (enabled G hth hst) hn
  | inl hV =>
    cases e : tryConcStepV2 P s ⟨tid, act⟩ with
    | none => rw [e] at hV; cases hV
    | some r' =>
      unfold evalConcChoiceCore at hE
      rw [e] at hE; cases hE
      exact try_sound G hW hA e

theorem reach_good (hW : PtrOk p) (hA : p.allocId = some a) (G : Good p a v n s) {s'}
    (hR : ConcReachesV2 P s s') : Good p a v n s' := by
  induction hR with
  | refl => exact G
  | tail _ h ih => let ⟨_, e, G'⟩ := step_good hW hA ih h; cases e; exact G'
end

/-! ## The initial state -/

noncomputable abbrev ent (p : PtrVal) : ConcThreadEntry := ⟨0, Captured.body_0, [.ptr p]⟩

theorem resolve (p : PtrVal) : ∀ n tid,
    resolveConcEntries P (fun _ => 0) tid (List.replicate n [.ptr p]) =
      some (List.replicate n (ent p))
  | 0, _ => rfl
  | n + 1, tid => by
    change (match resolveConcEntries P (fun _ => 0) (tid + 1) (List.replicate n [.ptr p]) with
      | none => none
      | some tl => some (ent p :: tl)) = _
    rw [resolve p n]; rfl

theorem admitted (p : PtrVal) : ∀ n, concEntriesAdmittedV2 P (List.replicate n (ent p)) = true
  | 0 => rfl
  | n + 1 => by
    change (concEntryBodyAdmittedV2 P Captured.body_0 && concEntriesAdmittedV2 P _) = true
    rw [admitted p n]; rfl

abbrev startAt (p : PtrVal) : List FrameState := fB p 0 0 [U, V (.ptr p), D, D, D, D, D, D, D]

theorem init_thread (p : PtrVal) : ∀ n tid j t,
    listGet? (initConcThreadsAux tid (concEntryFrames (List.replicate n (ent p)))) j = some t →
    ∃ i, t = initConcThreadState i (startAt p)
  | 0, _, _, _, h => by cases h
  | _ + 1, tid, 0, _, h => by cases h; exact ⟨tid, rfl⟩
  | n + 1, tid, j + 1, t, h => init_thread p n (tid + 1) j t h

theorem init_num (p : PtrVal) : ∀ n tid j, j < n ↔
    ∃ t, listGet? (initConcThreadsAux tid (concEntryFrames (List.replicate n (ent p)))) j = some t
  | 0, _, j => ⟨fun h => absurd h (Nat.not_lt_zero j), fun ⟨_, h⟩ => by cases h⟩
  | n + 1, tid, 0 => ⟨fun _ => ⟨_, rfl⟩, fun _ => Nat.succ_pos n⟩
  | n + 1, tid, j + 1 =>
    ⟨fun h => (init_num p n (tid + 1) j).mp (Nat.lt_of_succ_lt_succ h),
      fun h => Nat.succ_lt_succ ((init_num p n (tid + 1) j).mpr h)⟩

theorem find_le_max : ∀ {xs : List Allocation} {i x}, findAllocation i xs = some x →
    i ≤ maxAllocId xs
  | [], _, _, h => by cases h
  | y :: ys, i, x, h => by
    unfold findAllocation at h
    change i ≤ Nat.max y.allocId (maxAllocId ys)
    cases e : Nat.beq y.allocId i with
    | true => rw [← nat_eq_of_beq e]; exact Nat.le_max_left _ _
    | false => rw [e] at h; exact Nat.le_trans (find_le_max h) (Nat.le_max_right _ _)

theorem count_pre : ∀ n, count (fun _ => .pre) n = 0
  | 0 => rfl
  | n + 1 => count_pre n

/-- Initialized bytes decode to the integer that they encode. -/
theorem decode_init {bs raw} (hL : bs.length = 8) (hI : initBytes? bs = some raw) :
    decodeValV2 profileV2TargetEndian u64 bs = .ok (some (u (natOfLeBytes raw))) := by
  have hR : ∀ {bs raw}, initBytes? bs = some raw → raw.length = bs.length := by
    intro bs
    induction bs with
    | nil => intro raw h; cases h; rfl
    | cons b bs ih =>
      intro raw h
      cases b with
      | uninit => cases h
      | init b pr =>
        unfold initBytes? at h
        cases e : initBytes? bs with
        | none => rw [e] at h; cases h
        | some r => rw [e] at h; cases h; exact congrArg Nat.succ (ih e)
  have hLt : natOfLeBytes raw < 2 ^ 64 := by
    have h := natOfLeBytes_lt raw
    rw [hR hI, hL] at h; exact h
  have hT : truncateBits .i64 (BitVec.ofNat 128 (natOfLeBytes raw)) =
      BitVec.ofNat 128 (natOfLeBytes raw) :=
    truncateBits_i64_ofNat_lt hLt
  unfold u
  rw [Nat.mod_eq_of_lt hLt]
  change decodeVal profileV2TargetEndian u64 bs = _
  unfold decodeVal
  dsimp only [layoutOfTy]
  rw [hL, hI]
  change (match (if (truncateBits .i64 (BitVec.ofNat 128 (natOfLeBytes raw)) !=
        BitVec.ofNat 128 (natOfLeBytes raw)) then
        Except.error FaultKind.unsupported
      else Except.ok (Val.scalar ⟨.i64, false, truncateBits .i64
        (BitVec.ofNat 128 (natOfLeBytes raw))⟩)) with
    | Except.ok v => Except.ok (some v)
    | Except.error k => Except.error k) = _
  rw [hT, ite_bool_false (bne_self_eq_false _)]

/-- The 8 bytes of the protected integer. -/
abbrev bytesOf (al : Allocation) (p : PtrVal) : List AllocByte := (al.bytes.drop (off p + 8)).take 8

/-- The state that `n` calls of `bump` on the lock at `p` start from. -/
noncomputable abbrev start (cm : CallerMemory) (p : PtrVal) (n : Nat) : ConcurrentState :=
  { mem := entryMemoryWithCaller cm, callerMem := cm
    concExtras := syncExtrasWithMem (entryMemoryWithCaller cm) []
    threads := initConcThreadsAux 0 (concEntryFrames (List.replicate n (ent p)))
    sGlobalSc := [], futexTable := [] }

/-- Valid arguments that satisfy `Spec.Unlocked` establish the invariant. -/
theorem init_good {cm : CallerMemory} {p : PtrVal} {n : Nat} (hn : 1 ≤ n) (hU : Spec.Unlocked cm p)
    (hv : ValidConcurrentEntryArgsV2 P (Spec.specs.harness n hn) cm (List.replicate n [.ptr p])) :
    ∃ a al raw, p.allocId = some a ∧ findAllocation a cm.allocations = some al ∧
      initBytes? (bytesOf al p) = some raw ∧ PtrOk p ∧ validCallerMemory cm = true ∧
      Good p a (natOfLeBytes raw) n (start cm p n) := by
  have hv := hv.2
  dsimp only [Spec.specs] at hv
  rw [resolve p n 0] at hv
  let ⟨hCM, hMatch, _, _, hRefs, _⟩ := hv
  cases n with
  | zero => cases hn
  | succ n =>
  have hW : PtrOk p := Anneal.InitLemmas.bool_and_left (Anneal.InitLemmas.bool_and_left hMatch)
  let ⟨a, al, raw, hA, hF, hmut, hflag, hraw⟩ := hU
  have hR : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared lockTy) (.ptr p) = true :=
    Anneal.InitLemmas.bool_and_left hRefs
  change (match refValidInMem (entryMemoryWithCaller cm) .shared lockTy (.ptr p) with
    | .ok () => true | .error _ => false) = true at hR
  rw [refValidInMem_ptr_eq _ .shared lockTy p rfl] at hR
  unfold refPtrBody at hR
  dsimp only at hR
  rw [show layoutOfTyV2 lockTy = some ⟨16, 3⟩ from rfl, hA] at hR
  dsimp only at hR
  have hF' : findAllocation a (entryMemoryWithCaller cm).allocations = some al := hF
  rw [hF'] at hR
  dsimp only at hR
  cases hL : al.live with
  | false => rw [hL] at hR; cases hR
  | true =>
  cases hB : isInBounds al p.offsetBytes.toNat 16 with
  | false => rw [hL, hB] at hR; cases hR
  | true =>
  cases hAl : isAligned al p.offsetBytes.toNat 3 with
  | false => rw [hL, hB, hAl] at hR; cases hR
  | true =>
  have hB' : off p + 16 ≤ al.bytes.length := Nat.le_of_ble_eq_true hB
  have hSmall : off p + 16 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hB' (entryMemoryWithCaller_bytes_lt cm hCM hF')
  have hX : ∀ i, getExtra (syncExtrasWithMem (entryMemoryWithCaller cm) []) i =
      AllocConcExtra.emptyFor i := fun i => by
    cases e : findAllocation i (entryMemoryWithCaller cm).allocations with
    | none => exact extra_none _ e
    | some x => rw [extra_sync _ e]; rfl
  refine ⟨a, al, raw, hA, hF, hraw, hW, hCM, fun _ => .pre, fun _ => none, hSmall,
    ⟨al, hF', ⟨hL, hmut, hB', hAl, ?_⟩, ?_⟩, fun i hi => ?_, fun i _ => hX i,
    init_num p _ 0, fun j t ht => ?_, fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ _ h => (by cases h), fun _ _ h => by cases h⟩
  · rw [count_pre]
    refine decode_init ?_ hraw
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hB'))
  · rw [hX]
    exact ⟨rfl, ⟨rfl, rfl, fun _ h => by cases h⟩, fun _ => ⟨fun _ _ h => (by cases h),
      fun _ _ _ => ⟨Nat.zero_le _, hle_refl _, rfl⟩, hflag⟩, fun _ h => by cases h⟩
  · cases e : findAllocation i (entryMemoryWithCaller cm).allocations with
    | none => rfl
    | some x =>
      have h1 : i ≤ maxAllocId cm.allocations := find_le_max e
      have h2 : maxAllocAndProvId cm.allocations + 1 ≤ i := Nat.le_trans (Nat.le_max_right _ _) hi
      exact absurd (Nat.le_trans h1 (Nat.le_max_left _ _)) (Nat.not_le_of_lt h2)
  · let ⟨i, hi⟩ := init_thread p _ _ _ _ ht
    subst hi
    exact ⟨rfl, rfl, bot_le _, .inl ⟨rfl, .c000⟩, fun _ h => (by cases h), fun _ h => by cases h⟩

/-! ## The claim -/

theorem verify : Expected.claim := by
  refine ⟨⟨rfl, .head _⟩, rfl, fun n hn cm argss _ hpre => ?_, ?_⟩
  · let ⟨p, hargs, hU⟩ := hpre
    subst hargs
    refine ⟨List.replicate n (ent p), resolve p n 0, admitted p n, fun hv => ?_⟩
    let ⟨a, al, raw, hA, _, _, hW, hCM, G⟩ := init_good hn hU hv
    refine ⟨start cm p n, ?_, fun s' hR k hk => ?_⟩
    · unfold initConcStateV2 initConcStateCore
      rw [hCM]
      cases n with
      | zero => cases hn
      | succ n => rfl
    · let ⟨_, e, _⟩ := step_good hW hA (reach_good hW hA G hR) hk
      cases e
  · let cm : CallerMemory := ⟨[{ allocId := 2, alignLog2 := 3, mutability := .mut
                                 bytes := List.replicate 16 (.init 0) }]⟩
    let p : PtrVal := ⟨some 2, 0, .isize⟩
    exact ⟨1, Nat.le_refl 1, cm, [[.ptr p]], ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      p, rfl, 2, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-! ## What the claim has no place for -/

/-- The thread is in `bump`, past `acquire_lock` and before `release_lock`. -/
def Critical (t : ConcThreadState) : Prop :=
  ∃ b i l, t.frames = [{ defId := 0, blockIdx := b, stmtIdx := i, locals := l }] ∧ (b = 1 ∨ b = 2)

theorem critical_own {p : PtrVal} {a q l fs} (h : PC p a q l fs) {b i ls}
    (hf : fs = [{ defId := 0, blockIdx := b, stmtIdx := i, locals := ls }]) (hb : b = 1 ∨ b = 2) :
    ∃ c, q = .own c := by
  cases h <;> cases hf <;> first
    | exact ⟨_, rfl⟩
    | (cases hb <;> rename_i h <;> cases h)

section
variable {cm : CallerMemory} {p : PtrVal} {n : Nat} {s : ConcurrentState}

/-- Mutual exclusion: in every reachable state, at most one thread is between
`acquire_lock` and `release_lock`. -/
theorem mutual_exclusion (hn : 1 ≤ n) (hU : Spec.Unlocked cm p)
    (hv : ValidConcurrentEntryArgsV2 P (Spec.specs.harness n hn) cm (List.replicate n [.ptr p]))
    (hR : ConcReachesV2 P (start cm p n) s) {i j t t'}
    (hi : listGet? s.threads i = some t) (hj : listGet? s.threads j = some t')
    (hc : Critical t) (hc' : Critical t') : i = j := by
  let ⟨a, _, _, hA, _, _, hW, _, G⟩ := init_good hn hU hv
  let ⟨ph, loc, I⟩ := reach_good hW hA G hR
  have own : ∀ {j t}, listGet? s.threads j = some t → Critical t → ∃ c, ph j = .own c := by
    intro j t ht hc
    let ⟨b, i, l, hf, hb⟩ := hc
    cases (I.threads j t ht).pc with
    | inl h => exact critical_own h.2 hf hb
    | inr h => rw [h.2.1] at hf; cases hf
  let ⟨b, h1⟩ := own hi hc
  let ⟨c, h2⟩ := own hj hc'
  exact I.one i j b c h1 h2

theorem all_finished : ∀ {ts : List ConcThreadState} {outs : List TerminalOut},
    ts.map (fun th => match th.status with
      | .finished o => some o
      | .active | .waiting _ => none) = outs.map some →
    ∀ {j t}, listGet? ts j = some t → ∃ o, t.status = .finished o
  | [], _, _, _, _, h => by cases h
  | _ :: _, [], h, _, _, _ => by cases h
  | t :: ts, o :: outs, h, j, t', ht => by
    dsimp only [List.map] at h
    injection h with h1 h2
    cases j with
    | succ j => exact all_finished h2 ht
    | zero =>
      cases ht
      cases e : t.status with
      | finished o => exact ⟨o, rfl⟩
      | active => rw [e] at h1; cases h1
      | waiting _ => rw [e] at h1; cases h1

/-- No update is lost: when all `n` threads have finished, the protected
integer is its initial value plus `n`, modulo `2^64`. -/
theorem no_lost_update (hn : 1 ≤ n) (hU : Spec.Unlocked cm p)
    (hv : ValidConcurrentEntryArgsV2 P (Spec.specs.harness n hn) cm (List.replicate n [.ptr p]))
    (hR : ConcReachesV2 P (start cm p n) s) {outs} (hfin : ConcAllFinished s outs) :
    ∃ a al raw al', p.allocId = some a ∧ findAllocation a cm.allocations = some al ∧
      initBytes? (bytesOf al p) = some raw ∧
      findAllocation a s.mem.allocations = some al' ∧
      decodeValV2 profileV2TargetEndian u64 (bytesOf al' p) =
        .ok (some (.scalar ⟨.i64, false,
          BitVec.ofNat 128 ((natOfLeBytes raw + n) % 2 ^ 64)⟩)) := by
  let ⟨a, al, raw, hA, hF, hraw, hW, _, G⟩ := init_good hn hU hv
  let ⟨ph, loc, I⟩ := reach_good hW hA G hR
  let ⟨al', hF', hA', _⟩ := I.mem
  have hc : count ph n = n := count_post fun j hj => by
    let ⟨t, ht⟩ := (I.num j).mp hj
    let ⟨o, ho⟩ := all_finished hfin ht
    cases (I.threads j t ht).pc with
    | inl h => rw [ho] at h; cases h.1
    | inr h => exact h.2.2.1
  have hD := hA'.data
  rw [hc] at hD
  exact ⟨a, al, raw, al', hA, hF, hraw, hF', hD⟩
end

end Proof
