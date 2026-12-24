module
prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
public import Expected
import Anneal.Framework.StepWp
import Anneal.MirWp
import Anneal.MirWp.Scalars

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

abbrev isz : MirTy := .int .isize false
abbrev v (b : BitVec 128) : Val := .scalar ⟨.isize, false, b⟩
abbrev baseBits : BitVec 128 := BitVec.ofNat 128 18446603336221196288
noncomputable def sumBits (b : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (Nat.mod (b.toNat + baseBits.toNat) (intWidthModulus .isize))
noncomputable abbrev P : Program := entryProgForBody Captured.program 0

noncomputable abbrev st (i : Nat) (l0 : Option Val) (b : BitVec 128) (l2 : LocalSlot) : State :=
  { frames := [{ defId := 0, blockIdx := 0, stmtIdx := i,
                 locals := [.immediate l0, .immediate (some (v b)), l2] }]
    callerMem := ⟨[]⟩
    mem := entryMemory }

theorem checkV {b : BitVec 128} (h : (truncateBits .isize b == b) = true) :
    checkVal (v b) isz = true := by
  have e : checkVal (v b) isz =
      (match (if (truncateBits .isize b == b) = true then some isz else none) with
       | some t => MirTy.beq t isz
       | none => false) := rfl
  rw [e, h]; rfl

theorem init_ok {b : BitVec 128} (h : checkVal (v b) isz = true) :
    initState P { args := [v b] } = .ok (st 0 none b .dead) := by
  have e : initState P { args := [v b] } =
      (if (!(checkVal (v b) isz && true)) = true then .error .unsupported
       else .ok (st 0 none b .dead)) := rfl
  rw [e, h]; rfl

theorem write_ok {l l' : List LocalSlot} {m : MemoryState} {i : LocalId}
    {b : BitVec 128} {o : Option Val} (h : checkVal (v b) isz = true)
    (hg : Trusted.MirSemantics.getElem? l i = some (.immediate o))
    (hs : Trusted.MirSemantics.setElem? l i (.immediate (some (v b))) = some l') :
    writePlace l m i isz (v b) = .ok (l', m) := by
  unfold writePlace; rw [h, hg]; dsimp only; rw [hs]; rfl

theorem lt_of_wf {b : BitVec 128} (h : (truncateBits .isize b == b) = true) :
    b.toNat < intWidthModulus .isize := by
  rw [← eq_of_beq h, toNat_truncateBits]
  exact Nat.mod_lt _ (intWidth_modulus_pos .isize)

theorem add_ok {b : BitVec 128} (h : b.toNat < intWidthModulus .isize) :
    evalBinOp .add (v b) (v baseBits) = .ok (v (sumBits b)) :=
  evalBinOp_add_unsigned_eq .isize h (by decide)

-- Stated for arbitrary numbers so the kernel never normalises the literal base.
theorem ofNat_mod (a m : Nat) (h0 : 0 < m) (h : m < 2 ^ 128) :
    (BitVec.ofNat 128 (Nat.mod a m)).toNat = Nat.mod a m :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ h0) h)

theorem sum_toNat (b : BitVec 128) :
    (sumBits b).toNat = Nat.mod (b.toNat + baseBits.toNat) (intWidthModulus .isize) :=
  ofNat_mod (b.toNat + baseBits.toNat) (intWidthModulus .isize) (intWidth_modulus_pos .isize) (by decide)

theorem sum_wf (b : BitVec 128) : (truncateBits .isize (sumBits b) == sumBits b) = true := by
  rw [truncateBits_of_toNat_lt (by rw [sum_toNat]; exact Nat.mod_lt _ (intWidth_modulus_pos .isize))]
  exact beq_self_eq_true _

theorem const_ok (l : List LocalSlot) (m : MemoryState) :
    evalPrimitiveOperand Captured.body_0.locals l m
      (.constant ⟨isz, .scalar baseBits⟩) = .ok (v baseBits, l, m) := by
  have hb : (truncateBits .isize baseBits == baseBits) = true := by decide
  rfl

theorem step0 (b : BitVec 128) :
    evalStep P 0 (st 0 none b .dead) = .step (st 1 none b (.immediate none)) := rfl

theorem step1 {b : BitVec 128} (h : checkVal (v b) isz = true) :
    evalStep P 0 (st 1 none b (.immediate none)) =
      .step (st 2 none b (.immediate (some (v b)))) := by
  have e : evalStep P 0 (st 1 none b (.immediate none)) =
      attachCallers [] (match writePlace [.immediate none, .immediate (some (v b)), .immediate none]
          entryMemory 2 isz (v b) with
        | .error k => .fault k
        | .ok (l, m) => .step
            { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 2, locals := l }]
              callerMem := ⟨[]⟩, mem := m }) := rfl
  rw [e, write_ok h rfl rfl]; rfl

abbrev addRv : Rvalue := .binaryOp .add (.move ⟨2, []⟩) (.constant ⟨isz, .scalar baseBits⟩)

theorem step2_unfold (b : BitVec 128) :
    evalStep P 0 (st 2 none b (.immediate (some (v b)))) =
      attachCallers [] (evalStatement Captured.body_0
        { defId := 0, blockIdx := 0, stmtIdx := 2,
          locals := [.immediate none, .immediate (some (v b)), .immediate (some (v b))] }
        entryMemory ⟨[]⟩ (.assign ⟨0, []⟩ addRv)) := rfl

theorem step2_rvalue {b k r : BitVec 128}
    (hc : ∀ l m, evalPrimitiveOperand Captured.body_0.locals l m
      (.constant ⟨isz, .scalar k⟩) = .ok (v k, l, m))
    (ha : evalBinOp .add (v b) (v k) = .ok (v r)) :
    evalRvalue Captured.body_0.locals
      [.immediate none, .immediate (some (v b)), .immediate (some (v b))] entryMemory isz
      (.binaryOp .add (.move ⟨2, []⟩) (.constant ⟨isz, .scalar k⟩)) =
      .ok (v r, [.immediate none, .immediate (some (v b)), .immediate none], entryMemory) := by
  have hm : evalPrimitiveOperand Captured.body_0.locals
      [.immediate none, .immediate (some (v b)), .immediate (some (v b))] entryMemory
      (.move ⟨2, []⟩) = .ok (v b, [.immediate none, .immediate (some (v b)), .immediate none],
        entryMemory) := rfl
  unfold evalRvalue; dsimp only
  rw [hm]; dsimp only; rw [hc]; dsimp only; rw [ha]

theorem step2_assign {rv : Rvalue} {b r : BitVec 128} (h : checkVal (v r) isz = true)
    (hr : evalRvalue Captured.body_0.locals
      [.immediate none, .immediate (some (v b)), .immediate (some (v b))] entryMemory isz rv =
      .ok (v r, [.immediate none, .immediate (some (v b)), .immediate none], entryMemory)) :
    attachCallers [] (evalStatement Captured.body_0
        { defId := 0, blockIdx := 0, stmtIdx := 2,
          locals := [.immediate none, .immediate (some (v b)), .immediate (some (v b))] }
        entryMemory ⟨[]⟩ (.assign ⟨0, []⟩ rv)) =
      .step (st 3 (some (v r)) b (.immediate none)) := by
  have hg : Trusted.MirSemantics.getElem? Captured.body_0.locals 0 = some isz := rfl
  unfold evalStatement; dsimp only
  rw [hg]; dsimp only; rw [hr]; dsimp only; rw [write_ok h rfl rfl]; rfl

theorem step2 {b : BitVec 128} (hb : b.toNat < intWidthModulus .isize)
    (h : checkVal (v (sumBits b)) isz = true) :
    evalStep P 0 (st 2 none b (.immediate (some (v b)))) =
      .step (st 3 (some (v (sumBits b))) b (.immediate none)) :=
  (step2_unfold b).trans (step2_assign h (step2_rvalue const_ok (add_ok hb)))

theorem step3 (r b : BitVec 128) (l2 : Option Val) :
    evalStep P 0 (st 3 (some (v r)) b (.immediate l2)) = .step (st 4 (some (v r)) b .dead) := rfl

theorem step4 (r b : BitVec 128) :
    evalStep P 0 (st 4 (some (v r)) b .dead) = .done (.returned ⟨v r, ⟨[]⟩⟩) := rfl

-- Generic in the program and states: the kernel must not compare unfolded
-- `evalStep P` terms, which contain the literal base.
theorem run5 {p : Program} {q : Query} {post : TerminalOut → Prop} {s0 s1 s2 s3 s4 : State}
    {out : TerminalOut} (hi : initState p q = .ok s0)
    (h0 : evalStep p 0 s0 = .step s1) (h1 : evalStep p 0 s1 = .step s2)
    (h2 : evalStep p 0 s2 = .step s3) (h3 : evalStep p 0 s3 = .step s4)
    (h4 : evalStep p 0 s4 = .done out) (ho : post out) : execProg p 5 q post := by
  unfold execProg; rw [hi]; dsimp only
  unfold execState execOutcomeState Anneal.Framework.StepWp.execStepOutcome
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, h0]; dsimp only
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, h1]; dsimp only
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, h2]; dsimp only
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, h3]; dsimp only
  rw [Anneal.Framework.StepWp.execStepPred_succ_iff, h4]; exact ho

theorem exec {b : BitVec 128} (h : (truncateBits .isize b == b) = true) :
    execProg P 5 { args := [v b] } (fun o => o = .returned ⟨v (sumBits b), ⟨[]⟩⟩) :=
  run5 (init_ok (checkV h)) (step0 b) (step1 (checkV h))
    (step2 (lt_of_wf h) (checkV (sum_wf b))) (step3 _ b none) (step4 _ b) rfl

theorem sum_exact {b : BitVec 128} (h : b.toNat < Spec.paddrBound) :
    (sumBits b).toNat = b.toNat + Spec.base := by
  rw [sum_toNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h _) (by decide))

theorem wf_of_lt {b : BitVec 128} (h : b.toNat < Spec.paddrBound) :
    (truncateBits .isize b == b) = true := by
  rw [truncateBits_of_toNat_lt (Nat.lt_trans h (by decide))]; exact beq_self_eq_true _

theorem correct : Spec.addsBase Captured.program := by
  intro b hb
  have ⟨post, term, _⟩ := wellFormed_and_spec_of_wp P { args := [v b] } 5 _
    (wpProg_of_execProg (exec (wf_of_lt hb)))
  exact ⟨⟨post.1, fun out ho => ⟨sumBits b, sum_exact hb, post.2 out ho⟩⟩, term⟩

theorem arg_inv {a : Val} (h : checkVal a isz = true) :
    ∃ b, a = v b ∧ (truncateBits .isize b == b) = true := by
  cases a with
  | scalar s =>
    cases s with
    | mk w sg b =>
      cases hw : (truncateBits w b == b) with
      | false =>
        have e : checkVal (.scalar ⟨w, sg, b⟩) isz =
          (match (if (truncateBits w b == b) = true then some (MirTy.int w sg) else none) with
           | some t => MirTy.beq t isz
           | none => false) := rfl
        rw [e, hw] at h; cases h
      | true =>
        have e : checkVal (.scalar ⟨w, sg, b⟩) isz =
          (match (if (truncateBits w b == b) = true then some (MirTy.int w sg) else none) with
           | some t => MirTy.beq t isz
           | none => false) := rfl
        rw [e, hw] at h
        cases w <;> cases sg <;> first | (exact ⟨b, rfl, hw⟩) | cases h
  | enumVal t x =>
    unfold checkVal Val.ty? at h
    dsimp only at h
    cases hc : (enumAdmitted t && Nat.blt x t.discriminants.length) <;>
      (rw [hc] at h; cases h)
  | tuple fs =>
    unfold checkVal at h
    cases ht : (Val.tuple fs).ty? with
    | none => rw [ht] at h; cases h
    | some t =>
      rw [ht] at h
      unfold Val.ty? at ht
      split at ht
      all_goals first
        | contradiction
        | (split at ht <;> first | (injection ht with ht; subst ht; cases h) | cases ht)
  | _ => cases h

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, correct⟩
  intro id body found
  cases id with
  | zero =>
    have same : Captured.program.bodies[0] = body := Option.some.inj found
    subst body
    refine ⟨found, rfl, ?_⟩
    intro args valid _
    cases args with
    | nil => cases valid
    | cons a rest =>
      cases rest with
      | cons _ _ =>
        have valid' : (checkVal a isz && false) = true := valid
        rw [Bool.and_false] at valid'; cases valid'
      | nil =>
        have valid' : (checkVal a isz && true) = true := valid
        rw [Bool.and_true] at valid'
        have ⟨b, hb, hw⟩ := arg_inv valid'
        subst hb
        exact (wellFormed_and_spec_of_wp P { args := [v b] } 5 _
          (wpProg_of_execProg (exec hw))).1.1
  | succ id => cases found

end Proof
