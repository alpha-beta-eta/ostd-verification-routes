prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.Range
import Init.Data.List.Nat.Range
import Expected
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2ReturnMem
import Anneal.MirSymExec.V2
import Anneal.CallSummaryV2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.CallSummaryV2 Anneal.MirSymExec.V2 Spec

/-! ## Generic: `u32` values -/

abbrev uty : MirTy := .int .i32 false

theorem bits (x : BitVec 32) : (BitVec.ofNat 128 x.toNat).toNat = x.toNat :=
  toNat_bvOfNat_128 (Nat.lt_trans x.isLt (by decide))

theorem bits_lt (x : BitVec 32) :
    (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i32 := by
  rw [bits]; exact x.isLt

theorem u_ok (x : BitVec 32) : checkValV2 (u32 x) uty = true :=
  checkVal_scalar_of_toNat_lt (w := .i32) (s := false) (bits_lt x)

theorem u_const {k : Nat} (h : k < 2 ^ 32) :
    Val.scalar ⟨.i32, false, BitVec.ofNat 128 k⟩ = u32 (BitVec.ofNat 32 k) := by
  unfold u32
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ev_add (x y : BitVec 32) :
    evalBinOp .add (u32 x) (u32 y) = .ok (u32 (x + y)) := by
  unfold u32
  rw [evalBinOp_add_unsigned_eq .i32 (bits_lt x) (bits_lt y), bits, bits,
    BitVec.toNat_add]
  rfl

theorem ev_sub (x y : BitVec 32) :
    evalBinOp .sub (u32 x) (u32 y) = .ok (u32 (x - y)) := by
  unfold u32
  rw [evalBinOp_sub_unsigned_eq .i32 (bits_lt x) (bits_lt y), bits, bits,
    BitVec.toNat_sub, Nat.add_comm (2 ^ 32 - y.toNat)]
  rfl

theorem ev_xor (x y : BitVec 32) :
    evalBinOp .bitXor (u32 x) (u32 y) = .ok (u32 (x ^^^ y)) := by
  unfold u32
  rw [evalBinOp_bitXor_eq .i32 false _ _ (bits_lt x) (bits_lt y), bits, bits]
  have e := bits_lt (x ^^^ y)
  rw [BitVec.toNat_xor] at e ⊢
  rw [show Nat.xor x.toNat y.toNat = x.toNat ^^^ y.toNat from rfl,
    truncateBits_of_toNat_lt e]

theorem ev_rot (m : MemoryState) (x : BitVec 32) {n : Nat} (h : n < 32)
    (h0 : Nat.beq n 0 = false) :
    execCoreCallOpWithMemOutcome m (.numRotateLeft .i32 false)
      [(uty, u32 x), (uty, .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩)] uty =
      .ok (u32 (x.rotateLeft n)) m := by
  have hn : (BitVec.ofNat 128 n).toNat = n :=
    toNat_bvOfNat_128 (Nat.lt_trans h (by decide))
  have hw : (BitVec.ofNat 128 n).toNat < intWidthModulus .i32 := by
    rw [hn]; exact Nat.lt_trans h (by decide)
  have hr : ∀ k : Nat, truncateBits .i32 (BitVec.ofNat 128 k) =
      BitVec.ofNat 128 (k % 2 ^ 32) := fun k => bitVec_eq_of_toNat_eq (by
    rw [toNat_truncateBits, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change k % 2 ^ 128 % 2 ^ 32 = _
    rw [Nat.mod_mod_of_dvd k ⟨2 ^ 96, by decide⟩,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt k (by decide)) (by decide))])
  have key : truncateBits .i32 (BitVec.ofNat 128
      (if Nat.beq (Nat.mod (truncateBits .i32 (BitVec.ofNat 128 n)).toNat 32) 0
        then (truncateBits .i32 (BitVec.ofNat 128 x.toNat)).toNat
        else Nat.lor (Nat.shiftLeft (truncateBits .i32 (BitVec.ofNat 128 x.toNat)).toNat
            (Nat.mod (truncateBits .i32 (BitVec.ofNat 128 n)).toNat 32))
          (Nat.shiftRight (truncateBits .i32 (BitVec.ofNat 128 x.toNat)).toNat
            (32 - Nat.mod (truncateBits .i32 (BitVec.ofNat 128 n)).toNat 32)))) =
      BitVec.ofNat 128 (x.rotateLeft n).toNat := by
    rw [truncateBits_of_toNat_lt hw, hn, truncateBits_of_toNat_lt (bits_lt x), bits,
      show Nat.mod n 32 = n from Nat.mod_eq_of_lt h, ite_bool_false h0, hr,
      BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt h]
    change BitVec.ofNat 128 ((x.toNat <<< n ||| x.toNat >>> (32 - n)) % 2 ^ 32) = _
    rw [Nat.or_mod_two_pow, Nat.mod_eq_of_lt (a := x.toNat >>> (32 - n))
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.isLt)]
  exact congrArg (fun b => CoreCallOutcome.ok (.scalar ⟨.i32, false, b⟩) m) key

/-! ## Generic: steps of a frame above any caller frames -/

noncomputable abbrev P (e : Nat) : Program := entryProgForBody Captured.program e

abbrev un : LocalSlot := .immediate none
abbrev iv (x : BitVec 32) : LocalSlot := .immediate (some (u32 x))

abbrev fr (d b i : Nat) (l : List LocalSlot) (rd : Option Place)
    (rt : Option BasicBlockId) : FrameState :=
  { defId := d, blockIdx := b, stmtIdx := i, locals := l,
    retDst? := rd, retTarget? := rt }

/-- Every execution from `s` reaches `stop`, or ends with `od`; no fault. -/
def Go (e : Nat) (stop : State → Prop) (od : TerminalOut → Prop) (s : State) : Prop :=
  ∃ f, wpUntilV2 (P e) stop od (fun _ => False) f s

/-- Function `d` is at its `return` with result `r` and memory `m`. -/
def AtRet (d : Nat) (rd : Option Place) (rt : Option BasicBlockId)
    (stack : List FrameState) (cm : CallerMemory) (m : MemoryState)
    (ty : MirTy) (r : Val) (s : State) : Prop :=
  ∃ b i l body bb, s = mkStateV2 (fr d b i l rd rt :: stack) cm m ∧
    Trusted.MirSemantics.getElem? Captured.program.bodies d = some body ∧
    Trusted.MirSemantics.getElem? body.basicBlocks b = some bb ∧
    Trusted.MirSemantics.getElem? bb.statements i = none ∧
    Nat.beq i bb.statements.length = true ∧ bb.terminator = .return_ ∧
    bb.cleanup = false ∧ Trusted.MirSemantics.getElem? body.locals 0 = some ty ∧
    Trusted.MirSemantics.getElem? l 0 = some (.immediate (some r)) ∧
    deallocateFrameLocalsV2 m l = .ok m ∧ refsValidInMem m ty r = true ∧
    spansPairwiseDisjoint (valueAccessSpans m ty r) = true ∧ tyHasDynV2 ty = false

section
variable {e d b i : Nat} {l l1 l2 : List LocalSlot} {rd : Option Place}
  {rt : Option BasicBlockId} {stack : List FrameState} {cm : CallerMemory}
  {m : MemoryState} {stop : State → Prop} {od : TerminalOut → Prop}
  {body : Body} {bb : BasicBlock} {k t : Nat} {o : Option Val}

theorem go_live
    (hB : Trusted.MirSemantics.getElem? Captured.program.bodies d = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hS : Trusted.MirSemantics.getElem? bb.statements i = some (.storageLive k))
    (_hL : Trusted.MirSemantics.setElem? l k un = some l1)
    (hE : evalStatementV2 body (fr d b i l rd rt) m cm (.storageLive k) =
      .step (mkStateV2 [fr d b (i + 1) l1 rd rt] cm m))
    (h : Go e stop od (mkStateV2 (fr d b (i + 1) l1 rd rt :: stack) cm m)) :
    Go e stop od (mkStateV2 (fr d b i l rd rt :: stack) cm m) :=
  let ⟨f, hf⟩ := h
  ⟨f + 1, wpUntilV2_step_eq (evalStepV2_stmt_frame_step hB hBB hS hE) hf⟩

theorem go_dead
    (hB : Trusted.MirSemantics.getElem? Captured.program.bodies d = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hS : Trusted.MirSemantics.getElem? bb.statements i = some (.storageDead k))
    (_hL : Trusted.MirSemantics.setElem? l k .dead = some l1)
    (hE : evalStatementV2 body (fr d b i l rd rt) m cm (.storageDead k) =
      .step (mkStateV2 [fr d b (i + 1) l1 rd rt] cm m))
    (h : Go e stop od (mkStateV2 (fr d b (i + 1) l1 rd rt :: stack) cm m)) :
    Go e stop od (mkStateV2 (fr d b i l rd rt :: stack) cm m) :=
  let ⟨f, hf⟩ := h
  ⟨f + 1, wpUntilV2_step_eq (evalStepV2_stmt_frame_step hB hBB hS hE) hf⟩

/-- An assignment to a local whose rvalue evaluates to `x`. -/
theorem go_assign {rv : Rvalue} {x : BitVec 32}
    (hB : Trusted.MirSemantics.getElem? Captured.program.bodies d = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hS : Trusted.MirSemantics.getElem? bb.statements i = some (.assign ⟨k, []⟩ rv))
    (hT : placeStaticTyV2 body.locals ⟨k, []⟩ = some uty)
    (hR : evalRvalueV2 body.locals l m uty rv body.vtables = .ok (u32 x, l1, m))
    (hO : Trusted.MirSemantics.getElem? l1 k = some (.immediate o))
    (hW : Trusted.MirSemantics.setElem? l1 k (iv x) = some l2)
    (hZ : checkAssignCopyHazardV2 body.locals l m (.local k) uty rv = .ok ())
    (h : Go e stop od (mkStateV2 (fr d b (i + 1) l2 rd rt :: stack) cm m)) :
    Go e stop od (mkStateV2 (fr d b i l rd rt :: stack) cm m) :=
  let ⟨f, hf⟩ := h
  ⟨f + 1, wpUntilV2_step_eq (evalStepV2_assign_local_callers
    (f := fr d b i l rd rt) hB hBB hS hT hR
    (writePlaceDestV2_immediate_ok (u_ok x) hO hW) hZ) hf⟩

/-- The rvalue `lhs ^ rhs`. -/
theorem rv_xor {bl : List MirTy} {p q : Operand} {vt : List VTableDesc}
    {x y : BitVec 32}
    (h1 : evalPrimitiveOperandV2 bl l m p = .ok (u32 x, l1, m))
    (h2 : evalPrimitiveOperandV2 bl l1 m q = .ok (u32 y, l2, m)) :
    evalRvalueV2 bl l m uty (.binaryOp .bitXor p q) vt =
      .ok (u32 (x ^^^ y), l2, m) := by
  unfold evalRvalueV2
  dsimp only
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [ev_xor]

/-- `core::num` wrapping calls; the library has this only without callers. -/
theorem go_sys {op : SysrootNumOp} {args : List Operand} {uw : UnwindAction}
    {t1 t2 : MirTy} {v w : Val} {z : BitVec 32}
    (hB : Trusted.MirSemantics.getElem? Captured.program.bodies d = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hS : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hE : Nat.beq i bb.statements.length = true)
    (hT : bb.terminator = .sysrootCall op args ⟨k, []⟩ (some t) uw)
    (hA : evalArgOperandsV2 body.locals l m args = .ok ([(t1, v), (t2, w)], l1, m))
    (hV : evalBinOp (sysrootNumBinOp op.kind) v w = .ok (u32 z))
    (hO : Trusted.MirSemantics.getElem? l1 k = some (.immediate o))
    (hW : Trusted.MirSemantics.setElem? l1 k (iv z) = some l2)
    (hTy : MirTy.int op.width op.signed = uty)
    (hAdm : sysrootCallTargetAdmittedV2 body (sysrootNumBody op) args ⟨k, []⟩
      (some t) uw (P e).panicStrategy = true)
    (h : Go e stop od (mkStateV2 (fr d t 0 l2 rd rt :: stack) cm m)) :
    Go e stop od (mkStateV2 (fr d b i l rd rt :: stack) cm m) := by
  let ⟨f, hf⟩ := h
  refine ⟨f + 1, wpUntilV2_step_eq ?_ hf⟩
  have hB' : activeFrameBody (P e) (fr d b i l rd rt) = some body := hB
  unfold evalStepV2
  dsimp only
  rw [hB']; dsimp only; rw [hBB]; dsimp only; rw [hS]; dsimp only
  rw [ite_bool_true hE, hT]
  dsimp only
  unfold evalTerminatorV2
  rw [hT]
  dsimp only
  rw [hAdm, Bool.not_true, ite_bool_false rfl, hA]
  dsimp only
  rw [hV]
  dsimp only
  rw [hTy, writePlaceV2_immediate_ok (u_ok z) hO hW]
  exact attachCallers_step stack _

theorem go_rot {args : List Operand} {uw : UnwindAction} {x : BitVec 32} {n : Nat}
    (hB : Trusted.MirSemantics.getElem? Captured.program.bodies d = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hS : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hE : Nat.beq i bb.statements.length = true)
    (hT : bb.terminator =
      .coreCall (.numRotateLeft .i32 false) args ⟨k, []⟩ (some t) uw)
    (hK : Trusted.MirSemantics.getElem? body.locals k = some uty)
    (hA : evalArgOperandsV2 body.locals l m args = .ok ([(uty, u32 x),
      (uty, .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩)], l1, m))
    (hn : n < 32) (h0 : Nat.beq n 0 = false)
    (hO : Trusted.MirSemantics.getElem? l1 k = some (.immediate o))
    (hW : Trusted.MirSemantics.setElem? l1 k (iv (x.rotateLeft n)) = some l2)
    (hAdm : coreCallOperandsAdmittedV2 l (.numRotateLeft .i32 false) args ⟨k, []⟩ =
      true)
    (h : Go e stop od (mkStateV2 (fr d t 0 l2 rd rt :: stack) cm m)) :
    Go e stop od (mkStateV2 (fr d b i l rd rt :: stack) cm m) :=
  let ⟨f, hf⟩ := h
  ⟨f + 1, wpUntilV2_step_eq (evalStepV2_coreCall_ok (f := fr d b i l rd rt)
    hB hBB hS hE hT rfl hK hA (ev_rot m x hn h0)
    (writePlaceV2_immediate_ok (u_ok _) hO hW) hAdm rfl) hf⟩

/-- `go_assign` for a value of any type. -/
theorem go_assign_agg {rv : Rvalue} {ty : MirTy} {v : Val} {old : LocalSlot}
    (hB : Trusted.MirSemantics.getElem? Captured.program.bodies d = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hS : Trusted.MirSemantics.getElem? bb.statements i = some (.assign ⟨k, []⟩ rv))
    (hT : placeStaticTyV2 body.locals ⟨k, []⟩ = some ty)
    (hR : evalRvalueV2 body.locals l m ty rv body.vtables = .ok (v, l1, m))
    (hO : Trusted.MirSemantics.getElem? l1 k = some old)
    (hI : (∃ o, old = .immediate o) ∨ (∃ fs, old = .partialTuple fs))
    (hW : Trusted.MirSemantics.setElem? l1 k (.immediate (some v)) = some l2)
    (hC : checkValV2 v ty = true)
    (hZ : checkAssignCopyHazardV2 body.locals l m (.local k) ty rv = .ok ())
    (h : Go e stop od (mkStateV2 (fr d b (i + 1) l2 rd rt :: stack) cm m)) :
    Go e stop od (mkStateV2 (fr d b i l rd rt :: stack) cm m) :=
  let ⟨f, hf⟩ := h
  ⟨f + 1, wpUntilV2_step_eq (evalStepV2_assign_local_callers
    (f := fr d b i l rd rt) hB hBB hS hT hR
    (writePlaceDestV2_immOrPartial_ok hC hO hI hW) hZ) hf⟩

/-- From "the body reaches its `return`" to a call summary. -/
theorem summary_of {f : Nat} {args : List Val} {ty : MirTy} {z : Val}
    (hB : Trusted.MirSemantics.getElem? Captured.program.bodies f = some body)
    (h : ∀ rd rt stack cm m, Go e (AtRet f rd rt stack cm m ty z) od (mkStateV2
      (fr f 0 0 (initLocalsLoop body args 0 body.locals) rd rt :: stack) cm m)) :
    CallSummaryV2 (P e) f (fun a _ => a = args)
      (fun _ m r m' => r = z ∧ m' = m) od (fun _ => False) := by
  intro cb a m dst t stack cm hC hA
  cases hB.symm.trans hC
  subst hA
  refine wpUntilV2_bind_exists (h (some dst) (some t) stack cm m) fun s hs => ?_
  let ⟨b, i, l, body, bb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := hs
  subst e1
  exact ⟨0, wpUntilV2_stop ⟨_, body, bb, ty, z, m, rfl, rfl, rfl, rfl, e2, e2,
    e3, e4, e5, e6, e7, e8, e9, e10, by rw [e13]; exact e11, by rw [e13]; exact e12,
    rfl, rfl⟩⟩

/-- From "the body reaches its `return`" to a theorem about it as an entry. -/
theorem entry_of {args : List Val} {ty : MirTy} {z : Val}
    (hT : refsTrackedByValidV2 ty = true)
    (hV : ValidEntryArgsV2 body ⟨args, cm⟩)
    (hI : initStateV2 (P d) ⟨args, cm⟩ = .ok (mkStateV2
      [fr d 0 0 (initLocalsLoop body args 0 body.locals) none none] cm
        (entryMemoryWithCaller cm)))
    (h : ∀ od, Go d (AtRet d none none [] cm (entryMemoryWithCaller cm) ty z) od (mkStateV2
      [fr d 0 0 (initLocalsLoop body args 0 body.locals) none none] cm
        (entryMemoryWithCaller cm))) :
    WellFormedV2 (P d) ⟨args, cm⟩ := by
  let ⟨f, hf⟩ := wpUntilV2_bind_exists (stop := fun _ => False)
    (h (fun o => o = .returned ⟨z, cm⟩)) fun s hs => by
      let ⟨b, i, l, body, bb, e1, e2, e3, e4, e5, e6, e7, e8, e9, _, e11, e12, e13⟩ := hs
      subst e1
      exact ⟨1, wpUntilV2_done_eq (evalStepV2_return_entry_any
        hV.1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e12 hT e13) rfl⟩
  let ⟨h1, _, _⟩ := wellFormed_and_spec_of_wpUntilV2 hI hf (fun _ h => h.elim)
  exact h1.1

end

/-- Run the straight-line code of the active frame up to a call or `return`. -/
macro "run" : tactic => `(tactic| repeat first
  | refine go_live rfl rfl rfl rfl rfl ?_
  | refine go_dead rfl rfl rfl rfl rfl ?_
  | refine go_assign (rv := .use (.copy ⟨_, []⟩)) rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl) rfl rfl rfl ?_
  | refine go_assign (rv := .use (.move ⟨_, []⟩)) rfl rfl rfl rfl rfl rfl rfl rfl ?_
  | refine go_assign (rv := .binaryOp .bitXor _ _) rfl rfl rfl rfl
      (rv_xor rfl rfl) rfl rfl rfl ?_
  | refine go_sys (op := ⟨.wrappingAdd, _, _⟩) rfl rfl rfl rfl rfl rfl (ev_add _ _)
      rfl rfl rfl rfl ?_
  | refine go_sys (op := ⟨.wrappingSub, _, _⟩) rfl rfl rfl rfl rfl rfl (ev_sub _ _)
      rfl rfl rfl rfl ?_
  | refine go_rot rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl ?_)

/-! ## `jhash_final` -/

theorem final_run (e : Nat) (od : TerminalOut → Prop) (a b c : BitVec 32)
    (rd : Option Place) (rt : Option BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m : MemoryState) :
    Go e (AtRet 2 rd rt stack cm m uty (u32 (jhashFinal a b c))) od (mkStateV2
      (fr 2 0 0 (initLocalsLoop Captured.body_2 [u32 a, u32 b, u32 c] 0
        Captured.body_2.locals) rd rt :: stack) cm m) := by
  rw [show initLocalsLoop Captured.body_2 [u32 a, u32 b, u32 c] 0 _ = [un, iv a, iv b, iv c,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead] from rfl]
  run
  exact ⟨0, wpUntilV2_stop
    ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem final_summary (e : Nat) (od : TerminalOut → Prop) (a b c : BitVec 32) :
    CallSummaryV2 (P e) 2 (fun args _ => args = [u32 a, u32 b, u32 c])
      (fun _ m r m' => r = u32 (jhashFinal a b c) ∧ m' = m) od (fun _ => False) :=
  summary_of rfl (final_run e od a b c)

theorem chk3 (x y z : BitVec 32) :
    checkArgsMatchV2 [u32 x, u32 y, u32 z] [uty, uty, uty] = true := by
  change (checkValV2 (u32 x) uty && (checkValV2 (u32 y) uty &&
    (checkValV2 (u32 z) uty && true))) = true
  rw [u_ok, u_ok, u_ok]; rfl

/-! ## `jhash_mix` -/

abbrev t3 : MirTy := Captured.ty_0
def mixV (x : BitVec 32 × BitVec 32 × BitVec 32) : Val :=
  .tuple [u32 x.1, u32 x.2.1, u32 x.2.2]

theorem mixV_ok (x) : checkValV2 (mixV x) t3 = true := by
  change (checkValV2 (u32 x.1) uty && (checkValV2 (u32 x.2.1) uty &&
    (checkValV2 (u32 x.2.2) uty && true))) = true
  rw [u_ok, u_ok, u_ok]; rfl

/-- The rvalue `(x, y, z)`. -/
theorem rv_tuple {bl : List MirTy} {l l1 : List LocalSlot} {m : MemoryState}
    {fs : List Operand} {vt : List VTableDesc} {x y z : BitVec 32}
    (h : evalArgOperandsV2 bl l m fs =
      .ok ([(uty, u32 x), (uty, u32 y), (uty, u32 z)], l1, m)) :
    evalRvalueV2 bl l m t3 (.aggregateStruct t3 fs) vt =
      .ok (mixV (x, y, z), l1, m) := by
  change (match evalArgOperandsV2 bl l m fs with
    | .error k => Except.error k
    | .ok (tv, l1, m1) =>
      if !typedArgsMatchV2 tv [uty, uty, uty] ||
          !checkValV2List (argValues tv) [uty, uty, uty] then Except.error .unsupported
      else Except.ok (Val.tuple (argValues tv), l1, m1)) = _
  rw [h]
  dsimp only
  rw [ite_bool_false]
  · rfl
  · change (!true || !(checkValV2 (u32 x) uty && (checkValV2 (u32 y) uty &&
      (checkValV2 (u32 z) uty && true)))) = false
    rw [u_ok, u_ok, u_ok]; rfl

theorem mix_run (e : Nat) (od : TerminalOut → Prop) (a b c : BitVec 32)
    (rd : Option Place) (rt : Option BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m : MemoryState) :
    Go e (AtRet 1 rd rt stack cm m t3 (mixV (jhashMix a b c))) od (mkStateV2
      (fr 1 0 0 (initLocalsLoop Captured.body_1 [u32 a, u32 b, u32 c] 0
        Captured.body_1.locals) rd rt :: stack) cm m) := by
  rw [show initLocalsLoop Captured.body_1 [u32 a, u32 b, u32 c] 0 _ =
    [liveUninitSlot t3, iv a, iv b, iv c, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead] from rfl]
  run
  refine go_assign_agg (rv := .aggregateStruct t3 _) (old := .immediate none)
    rfl rfl rfl rfl (rv_tuple rfl) rfl (.inl ⟨_, rfl⟩) rfl (mixV_ok _) rfl ?_
  run
  exact ⟨0, wpUntilV2_stop
    ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem mix_summary (e : Nat) (od : TerminalOut → Prop) (a b c : BitVec 32) :
    CallSummaryV2 (P e) 1 (fun args _ => args = [u32 a, u32 b, u32 c])
      (fun _ m r m' => r = mixV (jhashMix a b c) ∧ m' = m) od (fun _ => False) :=
  summary_of rfl (mix_run e od a b c)

/-! ## `usize` and `u8` values, `u32` values given as a `Nat` -/

abbrev isz : MirTy := .int .isize false
abbrev u8 : MirTy := .int .i8 false
def n (k : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 k⟩
def w (k : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 k⟩
def byteV (b : UInt8) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩

theorem n_toNat {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 128 k).toNat = k :=
  toNat_bvOfNat_128 (Nat.lt_trans h (by decide))

theorem w_toNat {k : Nat} (h : k < 2 ^ 32) : (BitVec.ofNat 128 k).toNat = k :=
  toNat_bvOfNat_128 (Nat.lt_trans h (by decide))

theorem n_ok {k : Nat} (h : k < 2 ^ 64) : checkValV2 (n k) isz = true :=
  checkVal_scalar_of_toNat_lt (w := .isize) (s := false)
    (by rw [n_toNat h]; exact h)

theorem w_ok {k : Nat} (h : k < 2 ^ 32) : checkValV2 (w k) uty = true :=
  checkVal_scalar_of_toNat_lt (w := .i32) (s := false)
    (by rw [w_toNat h]; exact h)

theorem byte_lt (b : UInt8) : b.toNat < 2 ^ 8 := b.toBitVec.isLt

theorem byte_toNat (b : UInt8) : (BitVec.ofNat 128 b.toNat).toNat = b.toNat :=
  toNat_bvOfNat_128 (Nat.lt_trans (byte_lt b) (by decide))

theorem byte_ok (b : UInt8) : checkValV2 (byteV b) u8 = true :=
  checkVal_scalar_of_toNat_lt (w := .i8) (s := false)
    (by rw [byte_toNat]; exact byte_lt b)

theorem n_dec {k : Nat} (h : k < 2 ^ 64) :
    decodeScalar ⟨.isize, false, BitVec.ofNat 128 k⟩ = Int.ofNat k := by
  rw [decodeScalar_unsigned_of_lt (by rw [n_toNat h]; exact h), n_toNat h]

theorem w_dec {k : Nat} (h : k < 2 ^ 32) :
    decodeScalar ⟨.i32, false, BitVec.ofNat 128 k⟩ = Int.ofNat k := by
  rw [decodeScalar_unsigned_of_lt (by rw [w_toNat h]; exact h), w_toNat h]

theorem ev_lt {i l : Nat} (hl : l < 2 ^ 64) (h : i < l) :
    evalBinOp .lt (n i) (n l) = .ok (.bool true) := by
  unfold n
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.1, n_dec (Nat.lt_trans h hl), n_dec hl,
    decide_eq_true ((int_ofNat_lt_iff _ _).mpr h)]

theorem ev_idx {i k : Nat} (h : i + k < 2 ^ 64) (hk : k < 2 ^ 64) :
    evalBinOp .add (n i) (n k) = .ok (n (i + k)) := by
  have hi : i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right i k) h
  unfold n
  rw [evalBinOp_add_unsigned_eq .isize (by rw [n_toNat hi]; exact hi)
    (by rw [n_toNat hk]; exact hk), n_toNat hi, n_toNat hk]
  rw [show Nat.mod (i + k) (intWidthModulus .isize) = i + k from Nat.mod_eq_of_lt h]

theorem ev_gt {r t : Nat} (hr : r < 2 ^ 32) (ht : t < 2 ^ 32) :
    evalBinOp .gt (w r) (w t) = .ok (.bool (decide (t < r))) := by
  unfold w
  rw [(evalBinOp_cmp_eq .i32 false _ _).2.2.2.2.1, w_dec hr, w_dec ht]
  exact congrArg (fun b => Except.ok (Val.bool b)) (decide_eq_decide.mpr (int_ofNat_lt_iff _ _))

theorem ev_ge {r t : Nat} (hr : r < 2 ^ 32) (ht : t < 2 ^ 32) :
    evalBinOp .ge (w r) (w t) = .ok (.bool (decide (t ≤ r))) := by
  unfold w
  rw [(evalBinOp_cmp_eq .i32 false _ _).2.2.2.2.2, w_dec hr, w_dec ht]
  exact congrArg (fun b => Except.ok (Val.bool b)) (decide_eq_decide.mpr Int.ofNat_le)

theorem ev_eq {r t : Nat} (hr : r < 2 ^ 32) (ht : t < 2 ^ 32) :
    evalBinOp .eq (w r) (w t) = .ok (.bool (decide (r = t))) := by
  unfold w
  rw [(evalBinOp_cmp_eq .i32 false _ _).1, w_dec hr, w_dec ht]
  exact congrArg (fun b => Except.ok (Val.bool b)) (decide_eq_decide.mpr Int.ofNat_inj)

theorem sub_mod {N r k : Nat} (h : k ≤ r) (hk : k ≤ N) (hr : r < N) :
    (r + (N - k)) % N = r - k := by
  have e : r + (N - k) = r - k + N := by
    calc r + (N - k) = (r - k + k) + (N - k) := by rw [Nat.sub_add_cancel h]
      _ = r - k + N := by rw [Nat.add_assoc, Nat.add_sub_cancel' hk]
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr)]

theorem ev_sub12 {r : Nat} (hr : r < 2 ^ 32) (h : 12 ≤ r) :
    evalBinOp .sub (w r) (w 12) = .ok (w (r - 12)) := by
  have h12 : (12 : Nat) < 2 ^ 32 := by decide
  unfold w
  rw [evalBinOp_sub_unsigned_eq .i32 (by rw [w_toNat hr]; exact hr)
    (by rw [w_toNat h12]; exact h12), w_toNat hr, w_toNat h12]
  rw [show Nat.mod (r + (intWidthModulus .i32 - 12)) (intWidthModulus .i32) = r - 12 from
    sub_mod h (Nat.le_of_lt h12) hr]

theorem ev_shl (x : BitVec 32) {k : Nat} (h : k < 32) :
    evalBinOp .shl (u32 x) (.scalar ⟨.i32, true, BitVec.ofNat 128 k⟩) =
      .ok (u32 (x <<< k)) := by
  have hk : (BitVec.ofNat 128 k).toNat = k := w_toNat (Nat.lt_trans h (by decide))
  unfold u32
  rw [evalBinOp_shl_unsigned_signed_rhs_eq .i32 .i32 (bits_lt x)
    (by rw [hk]; exact Nat.lt_trans h (by decide)), bits, hk,
    show Nat.mod k (IntWidth.bitWidth .i32) = k from Nat.mod_eq_of_lt h, BitVec.toNat_shiftLeft]
  rfl

theorem cast_byte (b : UInt8) :
    evalIntToIntCast (byteV b) uty = .ok (u32 (BitVec.ofNat 32 b.toNat)) := by
  have h32 : b.toNat < 2 ^ 32 := Nat.lt_trans (byte_lt b) (by decide)
  unfold byteV
  rw [evalIntToIntCast_unsigned, byte_toNat]
  unfold u32
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32,
    show Nat.mod b.toNat (intWidthModulus .i8) = b.toNat from Nat.mod_eq_of_lt (byte_lt b),
    show Nat.mod b.toNat (intWidthModulus .i32) = b.toNat from Nat.mod_eq_of_lt h32]

theorem cast_len {k : Nat} (h : k < 2 ^ 64) :
    evalIntToIntCast (n k) uty = .ok (w (k % 2 ^ 32)) := by
  unfold n
  rw [evalIntToIntCast_unsigned, n_toNat h,
    show Nat.mod k (intWidthModulus .isize) = k from Nat.mod_eq_of_lt h]
  rfl

/-- `u32::from_le_bytes`. -/
theorem exec_le (m : MemoryState) (b0 b1 b2 b3 : UInt8) :
    execCoreCallOpWithMemOutcome m (.intFromLeBytes .i32 false)
      [(.array u8 4, .array [byteV b0, byteV b1, byteV b2, byteV b3])] uty =
      .ok (u32 (BitVec.ofNat 32 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat +
        2 ^ 24 * b3.toNat))) m := by
  have wf : ∀ b : UInt8, ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩ = true :=
    fun b => by
      change (truncateBits .i8 (BitVec.ofNat 128 b.toNat) == BitVec.ofNat 128 b.toNat) = true
      rw [truncateBits_of_toNat_lt (by rw [byte_toNat]; exact byte_lt b)]
      exact beq_self_eq_true _
  have of : ∀ b : UInt8, UInt8.ofNat (BitVec.ofNat 128 b.toNat).toNat = b := fun b => by
    rw [byte_toNat]
    cases b with
    | ofBitVec x => exact congrArg UInt8.ofBitVec (bitVec_eq_of_toNat_eq
        ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt x.isLt)))
  have hb : byteArrayVals? [byteV b0, byteV b1, byteV b2, byteV b3] =
      some [b0, b1, b2, b3] := by
    dsimp only [byteArrayVals?, byteV]
    rw [wf, wf, wf, wf, of, of, of, of]; rfl
  have hd : decodeUInt .little [b0, b1, b2, b3] =
      b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat := by
    change b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * 0))) = _
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  have ht : ∀ k : Nat, truncateBits .i32 (BitVec.ofNat 128 k) =
      BitVec.ofNat 128 (BitVec.ofNat 32 k).toNat := fun k => bitVec_eq_of_toNat_eq (by
    rw [toNat_truncateBits, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change k % 2 ^ 128 % 2 ^ 32 = _
    rw [Nat.mod_mod_of_dvd k ⟨2 ^ 96, by decide⟩,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt k (by decide)) (by decide))])
  have he : execIntFromBytes .little .i32 false
      [(.array u8 4, .array [byteV b0, byteV b1, byteV b2, byteV b3])] uty =
      .ok (u32 (BitVec.ofNat 32 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat +
        2 ^ 24 * b3.toNat))) := by
    dsimp only [execIntFromBytes]
    rw [ite_bool_false (b := (!Nat.beq 4 IntWidth.i32.byteSize ||
      !Nat.beq [byteV b0, byteV b1, byteV b2, byteV b3].length IntWidth.i32.byteSize ||
      !MirTy.beq uty (.int .i32 false))) rfl, hb]
    dsimp only
    rw [hd, ht]; rfl
  change (match execIntFromBytes .little .i32 false
      [(.array u8 4, .array [byteV b0, byteV b1, byteV b2, byteV b3])] uty with
    | .ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) = _
  rw [he]

/-! ## The bytes of the slice -/

noncomputable abbrev M (cm : CallerMemory) : MemoryState := entryMemoryWithCaller cm

theorem init_at : ∀ (l : List AllocByte) (k : Nat), k < l.length →
    isSliceAllInit ((l.drop k).take 1) = true →
    ∃ b pr, Trusted.MirSemantics.getElem? l k = some (.init b pr) ∧
      (l.drop k).take 1 = [.init b pr]
  | [], _, h, _ => False.elim (Nat.not_lt_zero _ h)
  | .init b pr :: _, 0, _, _ => ⟨b, pr, rfl, rfl⟩
  | .uninit :: _, 0, _, h => by cases h
  | _ :: l, k + 1, h, hi => init_at l k (Nat.lt_of_succ_lt_succ h) hi

theorem decode_byte (b : UInt8) (pr : Option AllocId) :
    decodeValV2 profileV2TargetEndian u8 [.init b pr] = .ok (some (byteV b)) := by
  have hN : decodeUInt TargetEndian.little [b] = b.toNat := by
    change b.toNat + 256 * 0 = b.toNat; rfl
  have hT : truncateBits .i8 (BitVec.ofNat 128 b.toNat) = BitVec.ofNat 128 b.toNat :=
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
  rfl

/-- Reading byte `k` of the slice gives `b`. -/
def Reads (cm : CallerMemory) (p : PtrVal) (len k : Nat) (b : UInt8) : Prop :=
  ∃ aid off, sliceElemAddrV2 (M cm) u8 p len [.constantIndex k (k + 1) false] =
      .ok (u8, aid, off) ∧ loadIndirectV2 (M cm) u8 ⟨aid, off⟩ = .ok (some (byteV b))

theorem elem_ok {cm : CallerMemory} {p : PtrVal} {len : UInt64} {k : Nat}
    (hRef : refValidInMem (M cm) .shared (.slice u8) (.slicePtr p len) = .ok ())
    (hk : k < len.toNat) :
    ∃ b, (∃ pr, byteAt cm p k = some (.init b pr)) ∧ Reads cm p len.toNat k b := by
  let ⟨_, _, hNone, hSome⟩ := sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hRef)
  cases hA : p.allocId with
  | none => rw [(hNone hA).2] at hk; exact False.elim (Nat.not_lt_zero _ hk)
  | some aid =>
    let ⟨a, hFind, hLive, hBnd, _, hInit⟩ := hSome aid hA
    have hIn : p.offsetBytes.toNat + k < a.bytes.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hBnd
    let ⟨b, pr, hGet, hTake⟩ := init_at a.bytes _ hIn
      (isSliceAllInit_drop_take _ _ k 1 _ hk hInit)
    have hB : isInBounds a (p.offsetBytes.toNat + k) 1 = true := Nat.ble_eq_true_of_le hIn
    refine ⟨b, ⟨pr, ?_⟩, aid, p.offsetBytes.toNat + k, ?_, ?_⟩
    · unfold byteAt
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
    · unfold loadIndirectV2
      rw [show layoutOfTyV2 u8 = some ⟨1, 0⟩ from rfl]
      dsimp only
      rw [readBytes_ok_of_alloc (m := M cm)
        (place := ⟨aid, p.offsetBytes.toNat + k⟩) hFind hLive hB (isAligned_zero _ _)]
      dsimp only
      rw [hTake, decode_byte]

theorem list_of : ∀ (l : Nat) (Q : Nat → UInt8 → Prop),
    (∀ k, k < l → ∃ b, Q k b) → ∃ s : List UInt8, s.length = l ∧ ∀ k, k < l → Q k (s.getD k 0)
  | 0, _, _ => ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | l + 1, Q, h => by
    let ⟨b, hb⟩ := h 0 (Nat.succ_pos l)
    let ⟨s, e, hs⟩ := list_of l (fun k => Q (k + 1)) fun k hk => h (k + 1) (Nat.succ_lt_succ hk)
    exact ⟨b :: s, congrArg Nat.succ e, fun k hk => match k, hk with
      | 0, _ => hb
      | k + 1, hk => hs k (Nat.lt_of_succ_lt_succ hk)⟩

/-- What the proof uses about the arguments. -/
structure Env (cm : CallerMemory) (p : PtrVal) (ln : UInt64) (s : List UInt8) : Prop where
  cmv : validCallerMemory cm = true
  ref : refValidInMem (M cm) .shared (.slice u8) (.slicePtr p ln) = .ok ()
  has : Contains cm p ln.toNat s
  rd : ∀ k, k < ln.toNat → Reads cm p ln.toNat k (s.getD k 0)

theorem env_of {cm : CallerMemory} {p : PtrVal} {ln : UInt64}
    (h : validCallerMemory cm = true)
    (hRef : refValidInMem (M cm) .shared (.slice u8) (.slicePtr p ln) = .ok ()) :
    ∃ s, Env cm p ln s :=
  let ⟨s, e, hs⟩ := list_of ln.toNat _ fun _ hk => elem_ok hRef hk
  ⟨s, h, hRef, ⟨e, fun k hk => (hs k hk).1⟩, fun k hk => (hs k hk).2⟩

/-! ## Locals as a function

`jhash_slice` has 246 locals, so its proof keeps them as a function. -/

def tab (h : Nat → LocalSlot) : (count start : Nat) → List LocalSlot
  | 0, _ => []
  | c + 1, k => h k :: tab h c (k + 1)

def upd (h : Nat → LocalSlot) (p : Nat) (v : LocalSlot) (k : Nat) : LocalSlot :=
  bif Nat.beq k p then v else h k

theorem tab_get (h : Nat → LocalSlot) : ∀ (c s k : Nat), k < c →
    Trusted.MirSemantics.getElem? (tab h c s) k = some (h (s + k))
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | c + 1, s, k + 1, hk => by
    change Trusted.MirSemantics.getElem? (tab h c (s + 1)) k = _
    rw [tab_get h c (s + 1) k (Nat.lt_of_succ_lt_succ hk), Nat.add_assoc, Nat.add_comm 1 k]

theorem tab_congr {h g : Nat → LocalSlot} : ∀ (c s : Nat), (∀ k, s ≤ k → h k = g k) →
    tab h c s = tab g c s
  | 0, _, _ => rfl
  | c + 1, s, e => by
    unfold tab
    rw [e s (Nat.le_refl _), tab_congr c (s + 1) fun k hk => e k (Nat.le_of_succ_le hk)]

theorem upd_ne {h : Nat → LocalSlot} {p k : Nat} {v : LocalSlot} (hk : k ≠ p) :
    upd h p v k = h k := by
  unfold upd
  cases e : Nat.beq k p with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) hk

theorem upd_eq {h : Nat → LocalSlot} {p : Nat} {v : LocalSlot} : upd h p v p = v := by
  unfold upd
  rw [Nat.beq_refl]; rfl

theorem tab_set (h : Nat → LocalSlot) (v : LocalSlot) : ∀ (c s k : Nat), k < c →
    Trusted.MirSemantics.setElem? (tab h c s) k v = some (tab (upd h (s + k) v) c s)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | c + 1, s, 0, _ => by
    change some (v :: tab h c (s + 1)) = some (upd h s v s :: tab (upd h s v) c (s + 1))
    rw [upd_eq, tab_congr c (s + 1) fun k hk => (upd_ne (Nat.ne_of_gt hk)).symm]
  | c + 1, s, k + 1, hk => by
    dsimp only [tab, Trusted.MirSemantics.setElem?]
    rw [tab_set h v c (s + 1) k (Nat.lt_of_succ_lt_succ hk)]
    change some (h s :: tab (upd h (s + 1 + k) v) c (s + 1)) =
      some (upd h (s + (k + 1)) v s :: tab (upd h (s + (k + 1)) v) c (s + 1))
    rw [upd_ne (Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos k))),
      Nat.add_assoc, Nat.add_comm 1 k]

abbrev L (h : Nat → LocalSlot) : List LocalSlot := tab h 246 0
abbrev im (v : Val) : LocalSlot := .immediate (some v)
abbrev lt246 (k : Nat) : Prop := Nat.blt k 246 = true

theorem L_get (h : Nat → LocalSlot) {k : Nat} (hk : lt246 k) :
    Trusted.MirSemantics.getElem? (L h) k = some (h k) := by
  rw [tab_get h 246 0 k (Nat.le_of_ble_eq_true hk), Nat.zero_add]

theorem L_set (h : Nat → LocalSlot) (v : LocalSlot) {k : Nat} (hk : lt246 k) :
    Trusted.MirSemantics.setElem? (L h) k v = some (L (upd h k v)) := by
  rw [tab_set h v 246 0 k (Nat.le_of_ble_eq_true hk), Nat.zero_add]

/-- The slot is not in memory. -/
def NI (s : LocalSlot) : Prop := ∀ m, deallocateLocal m s = .ok m

/-- The locals without `StorageLive`: they stay allocated in the whole body. -/
abbrev mask : Nat := 0x608c00c00c00c01801801801803003003002800c63180c63180c631804001

/-- What is true of the locals everywhere. -/
def W (h : Nat → LocalSlot) : Prop :=
  ∀ k, NI (h k) ∧ (Nat.testBit mask k = true → ∃ o, h k = .immediate o)

theorem W.im {h : Nat → LocalSlot} {k : Nat} {o : Option Val} (H : W h) :
    W (upd h k (.immediate o)) := fun j => by
  unfold upd
  cases Nat.beq j k with
  | true => exact ⟨fun _ => rfl, fun _ => ⟨o, rfl⟩⟩
  | false => exact H j

theorem uninit_im (ty : MirTy) : ∃ o, liveUninitSlot ty = .immediate o := by
  cases ty with
  | «enum» e =>
    dsimp only [liveUninitSlot]
    cases isZstEnumTy e with
    | true => exact ⟨_, rfl⟩
    | false => exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem W.live {h : Nat → LocalSlot} {k : Nat} {ty : MirTy} (H : W h) :
    W (upd h k (liveUninitSlot ty)) := by
  let ⟨o, e⟩ := uninit_im ty
  rw [e]; exact H.im

theorem W.dead {h : Nat → LocalSlot} {k : Nat} (hk : Nat.testBit mask k = false) (H : W h) :
    W (upd h k .dead) := fun j => by
  unfold upd
  cases e : Nat.beq j k with
  | true =>
    refine ⟨fun _ => rfl, fun hj => ?_⟩
    rw [Nat.eq_of_beq_eq_true e, hk] at hj; cases hj
  | false => exact H j

theorem dealloc_tab {h : Nat → LocalSlot} (H : W h) (m : MemoryState) : ∀ (c s : Nat),
    deallocateFrameLocalsV2 m (tab h c s) = .ok m
  | 0, _ => rfl
  | c + 1, s => by
    unfold tab deallocateFrameLocalsV2
    rw [(H s).1]
    exact dealloc_tab H m c (s + 1)

/-! ## Operands and rvalues -/

abbrev B : List MirTy := Captured.body_0.locals

section
variable {cm : CallerMemory} {p : PtrVal} {ln : UInt64} {s : List UInt8}
variable {h h1 h2 h3 h4 : Nat → LocalSlot} {k : Nat} {ty t1 t2 : MirTy} {v v1 v2 : Val}

/-- Operand `o` of type `ty` has the value `v` and leaves the locals `h1`. -/
def Op (cm : CallerMemory) (h : Nat → LocalSlot) (o : Operand) (ty : MirTy) (v : Val)
    (h1 : Nat → LocalSlot) : Prop :=
  evalOperandToSlotV2 B (L h) (M cm) o = .ok (ty, some v, L h1, M cm) ∧ (W h → W h1)

theorem op_copy (hk : lt246 k) (hT : Trusted.MirSemantics.getElem? B k = some ty)
    (hS : isSupportedV2LocalTy ty = true) (hv : h k = im v) :
    Op cm h (.copy ⟨k, []⟩) ty v h := by
  unfold Op evalOperandToSlotV2 readPlaceV2
  refine ⟨?_, id⟩
  dsimp only
  rw [hT, L_get h hk, hv]
  dsimp only
  rw [hS]; rfl

theorem op_move (hk : lt246 k) (hT : Trusted.MirSemantics.getElem? B k = some ty)
    (hS : isSupportedV2LocalTy ty = true) (hv : h k = im v) :
    Op cm h (.move ⟨k, []⟩) ty v (upd h k (liveUninitSlot ty)) := by
  unfold Op evalOperandToSlotV2 readPlaceV2
  refine ⟨?_, W.live⟩
  dsimp only
  rw [hT, L_get h hk, hv]
  dsimp only
  rw [hS, L_set h _ hk]; rfl

theorem op_const {wd : IntWidth} {sg : Bool} {x : BitVec 128} (hx : truncateBits wd x = x) :
    Op cm h (.constant ⟨.int wd sg, .scalar x⟩) (.int wd sg) (.scalar ⟨wd, sg, x⟩) h := by
  unfold Op evalOperandToSlotV2
  refine ⟨?_, id⟩
  dsimp only [evalConstLit]
  rw [hx, ite_bool_false (bne_self_eq_false _)]

theorem op_w {j : Nat} (hx : truncateBits .i32 (BitVec.ofNat 128 j) = BitVec.ofNat 128 j) :
    Op cm h (.constant ⟨uty, .scalar (BitVec.ofNat 128 j)⟩) uty (w j) h := op_const hx

theorem op_n {j : Nat} (hx : truncateBits .isize (BitVec.ofNat 128 j) = BitVec.ofNat 128 j) :
    Op cm h (.constant ⟨isz, .scalar (BitVec.ofNat 128 j)⟩) isz (n j) h := op_const hx

theorem op_unit : Op cm h (.constant ⟨.unit, .zeroSized⟩) .unit .unit h := ⟨rfl, id⟩

/-- `slice[k]`. -/
theorem op_elem {i : Nat} (E : Env cm p ln s) (hs : h 1 = im (.slicePtr p ln))
    (hk : lt246 k) (hT : Trusted.MirSemantics.getElem? B k = some isz)
    (hv : h k = im (n i)) (hi : i < ln.toNat) :
    Op cm h (.copy ⟨1, [.deref, .index k]⟩) u8 (byteV (s.getD i 0)) h := by
  let ⟨aid, off, hA, hLd⟩ := E.rd i hi
  have hR : resolveIndexProjsV2 B (L h) (M cm) [.index k] =
      .ok [.constantIndex i (i + 1) false] := by
    unfold resolveIndexProjsV2 readIndexLocalV2
    rw [hT, L_get h hk, hv]
    dsimp only [n]
    rw [ite_bool_true (b := IntWidth.beq .isize .isize && !false) rfl, n_toNat (Nat.lt_trans hi ln.toBitVec.isLt)]
    rfl
  unfold Op evalOperandToSlotV2
  refine ⟨?_, id⟩
  dsimp only [readPlaceV2]
  rw [show Trusted.MirSemantics.getElem? B 1 = some (.ref .shared (.slice u8)) from rfl,
    L_get h rfl, hs]
  dsimp only
  rw [ite_bool_false rfl, ite_bool_true (show (![ProjectionElem.index k].isEmpty) = true from rfl),
    hR]
  dsimp only [readDerefProjectedV2]
  rw [ite_bool_true (show isUnsizedTy (.slice u8) = true from rfl)]
  dsimp only [readDerefSliceV2]
  rw [hA]
  dsimp only
  rw [hLd]

/-- Field `f` of the result of `jhash_mix`. -/
theorem op_fld {f : Nat} {x : BitVec 32 × BitVec 32 × BitVec 32} (hv : h 92 = im (mixV x))
    (hF : f = 0 ∧ v = u32 x.1 ∨ f = 1 ∧ v = u32 x.2.1 ∨ f = 2 ∧ v = u32 x.2.2) :
    Op cm h (.copy ⟨92, [.field f uty]⟩) uty v h := by
  unfold Op evalOperandToSlotV2 readPlaceV2
  refine ⟨?_, id⟩
  dsimp only
  rw [show Trusted.MirSemantics.getElem? B 92 = some t3 from rfl, L_get h rfl, hv]
  match hF with
  | .inl ⟨e, e'⟩ => subst e e'; rfl
  | .inr (.inl ⟨e, e'⟩) => subst e e'; rfl
  | .inr (.inr ⟨e, e'⟩) => subst e e'; rfl

def Rv (cm : CallerMemory) (h : Nat → LocalSlot) (ty : MirTy) (rv : Rvalue) (v : Val)
    (h1 : Nat → LocalSlot) : Prop :=
  evalRvalueV2 B (L h) (M cm) ty rv Captured.body_0.vtables = .ok (v, L h1, M cm) ∧ (W h → W h1)

theorem rv_use {o : Operand} (hO : Op cm h o ty v h1) (hT : MirTy.beq ty ty = true) :
    Rv cm h ty (.use o) v h1 := by
  refine ⟨?_, hO.2⟩
  unfold evalRvalueV2
  dsimp only
  rw [show evalOperandToSlotV2 _ _ _ o = _ from hO.1]
  dsimp only
  rw [hT]; rfl

theorem rv_cast {o : Operand} (hO : Op cm h o t1 v1 h1) (hI : isIntLikeTy t1 = true)
    (hV : evalIntToIntCast v1 uty = .ok v) : Rv cm h uty (.cast .intToInt o uty) v h1 := by
  refine ⟨?_, hO.2⟩
  unfold evalRvalueV2
  dsimp only
  rw [show evalOperandToSlotV2 _ _ _ o = _ from hO.1]
  dsimp only
  rw [hI, ite_bool_false (b := !true || !MirTy.beq uty uty) rfl, hV]

theorem rv_bin {op : BinOp} {o1 o2 : Operand} (hO : Op cm h o1 t1 v1 h1)
    (hO' : Op cm h1 o2 t2 v2 h2) (hP : isPrimitiveReadableTy t1 = true)
    (hP' : isPrimitiveReadableTy t2 = true) (hN : op ≠ .offset)
    (hV : evalBinOp op v1 v2 = .ok v) : Rv cm h ty (.binaryOp op o1 o2) v h2 := by
  have e1 := evalPrimitiveOperandV2_of_slot_ty hP hO.1
  have e2 := evalPrimitiveOperandV2_of_slot_ty hP' hO'.1
  refine ⟨?_, fun q => hO'.2 (hO.2 q)⟩
  unfold evalRvalueV2
  cases op with
  | offset => exact absurd rfl hN
  | _ =>
    dsimp only
    rw [e1]; dsimp only; rw [e2]; dsimp only; rw [hV]

theorem rv_meta (E : Env cm p ln s) (hs : h 1 = im (.slicePtr p ln)) :
    Rv cm h isz (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)) (n ln.toNat) h := by
  have hO : Op cm h (.copy ⟨1, []⟩) (.ref .shared (.slice u8)) (.slicePtr p ln) h :=
    op_copy rfl rfl rfl hs
  refine ⟨?_, id⟩
  unfold evalRvalueV2
  dsimp only
  rw [show evalOperandToSlotV2 _ _ _ (.copy ⟨1, []⟩) = _ from hO.1]
  dsimp only
  rw [ite_bool_false (b := !MirTy.beq isz (.int .isize false)) rfl, E.ref]
  dsimp only
  rw [truncateBits_ofNat_of_lt .isize (show ln.toNat < _ from ln.toBitVec.isLt)]
  rfl

theorem rv_ref (E : Env cm p ln s) (hs : h 1 = im (.slicePtr p ln)) :
    Rv cm h (.ref .shared (.slice u8)) (.ref .shared ⟨1, [.deref]⟩) (.slicePtr p ln) h :=
  ⟨evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl (by rw [L_get h rfl, hs]) rfl E.ref, id⟩

theorem rv_arr {o1 o2 o3 o4 : Operand} {b1 b2 b3 b4 : UInt8}
    (q1 : Op cm h o1 u8 (byteV b1) h1) (q2 : Op cm h1 o2 u8 (byteV b2) h2)
    (q3 : Op cm h2 o3 u8 (byteV b3) h3) (q4 : Op cm h3 o4 u8 (byteV b4) h4) :
    Rv cm h (.array u8 4) (.aggregateArray u8 [o1, o2, o3, o4])
      (.array [byteV b1, byteV b2, byteV b3, byteV b4]) h4 := by
  have e : evalArgOperandsV2 B (L h) (M cm) [o1, o2, o3, o4] = .ok ([(u8, byteV b1),
      (u8, byteV b2), (u8, byteV b3), (u8, byteV b4)], L h4, M cm) := by
    unfold evalArgOperandsV2; rw [show evalOperandToSlotV2 _ _ _ o1 = _ from q1.1]; dsimp only
    unfold evalArgOperandsV2; rw [show evalOperandToSlotV2 _ _ _ o2 = _ from q2.1]; dsimp only
    unfold evalArgOperandsV2; rw [show evalOperandToSlotV2 _ _ _ o3 = _ from q3.1]; dsimp only
    unfold evalArgOperandsV2; rw [show evalOperandToSlotV2 _ _ _ o4 = _ from q4.1]; rfl
  have c : checkValUniformV2 (fun v => checkValV2 v u8)
      [byteV b1, byteV b2, byteV b3, byteV b4] = true := by
    change (checkValV2 (byteV b1) u8 && (checkValV2 (byteV b2) u8 &&
      (checkValV2 (byteV b3) u8 && (checkValV2 (byteV b4) u8 && true)))) = true
    rw [byte_ok, byte_ok, byte_ok, byte_ok]; rfl
  refine ⟨?_, fun q => q4.2 (q3.2 (q2.2 (q1.2 q)))⟩
  change (match evalArgOperandsV2 B (L h) (M cm) [o1, o2, o3, o4] with
    | .error k => Except.error k
    | .ok (tv, l1, m1) =>
      if !checkValUniformV2 (fun v => checkValV2 v u8) (argValues tv) then
        Except.error .unsupported
      else Except.ok (Val.array (argValues tv), l1, m1)) = _
  rw [e]
  dsimp only
  rw [ite_bool_false (by
    change (!checkValUniformV2 (fun v => checkValV2 v u8)
      [byteV b1, byteV b2, byteV b3, byteV b4]) = false
    rw [c]; rfl)]
  rfl

theorem arr_ok (b1 b2 b3 b4 : UInt8) :
    checkValV2 (.array [byteV b1, byteV b2, byteV b3, byteV b4]) (.array u8 4) = true := by
  change (checkValV2 (byteV b1) u8 && (checkValV2 (byteV b2) u8 &&
    (checkValV2 (byteV b3) u8 && (checkValV2 (byteV b4) u8 && true)))) = true
  rw [byte_ok, byte_ok, byte_ok, byte_ok]; rfl

theorem args2 {o1 o2 : Operand} (q1 : Op cm h o1 t1 v1 h1) (q2 : Op cm h1 o2 t2 v2 h2) :
    evalArgOperandsV2 B (L h) (M cm) [o1, o2] =
      .ok ([(t1, v1), (t2, v2)], L h2, M cm) := by
  unfold evalArgOperandsV2; rw [show evalOperandToSlotV2 _ _ _ o1 = _ from q1.1]; dsimp only
  unfold evalArgOperandsV2; rw [show evalOperandToSlotV2 _ _ _ o2 = _ from q2.1]; rfl

theorem args3 {o1 o2 o3 : Operand} {x y z : BitVec 32} (q1 : Op cm h o1 uty (u32 x) h1)
    (q2 : Op cm h1 o2 uty (u32 y) h2) (q3 : Op cm h2 o3 uty (u32 z) h3) :
    evalArgOperandsV2 B (L h) (M cm) [o1, o2, o3] =
      .ok ([(uty, u32 x), (uty, u32 y), (uty, u32 z)], L h3, M cm) := by
  unfold evalArgOperandsV2; rw [show evalOperandToSlotV2 _ _ _ o1 = _ from q1.1]; dsimp only
  unfold evalArgOperandsV2; rw [show evalOperandToSlotV2 _ _ _ o2 = _ from q2.1]; dsimp only
  unfold evalArgOperandsV2; rw [show evalOperandToSlotV2 _ _ _ o3 = _ from q3.1]; rfl

/-! ## Steps -/

variable {stop : State → Prop} {od : TerminalOut → Prop} {b i t : Nat}
  {rest : List StatementKind} {tm : TerminatorKind} {rv : Rvalue} {o : Operand}

/-- From statement `i` of block `b` the execution goes well (`Go`). -/
abbrev At (cm : CallerMemory) (stop : State → Prop) (od : TerminalOut → Prop) (b i : Nat)
    (h : Nat → LocalSlot) : Prop :=
  W h → Go 0 stop od (mkStateV2 [fr 0 b i (L h) none none] cm (M cm))

/-- The same, given that `rest` and `tm` are what remains of the block. -/
def G (cm : CallerMemory) (stop : State → Prop) (od : TerminalOut → Prop) (b i : Nat)
    (rest : List StatementKind) (tm : TerminatorKind) (h : Nat → LocalSlot) : Prop :=
  ∀ bb, Trusted.MirSemantics.getElem? Captured.body_0.basicBlocks b = some bb →
    (∀ k, Trusted.MirSemantics.getElem? bb.statements (i + k) =
      Trusted.MirSemantics.getElem? rest k) →
    i + rest.length = bb.statements.length → bb.terminator = tm → At cm stop od b i h

theorem g_enter {ss : List StatementKind} {cl : Bool}
    (hB : Trusted.MirSemantics.getElem? Captured.body_0.basicBlocks b = some ⟨ss, tm, cl⟩)
    (H : G cm stop od b 0 ss tm h) : At cm stop od b 0 h :=
  H _ hB (fun k => by rw [Nat.zero_add]) (Nat.zero_add _) rfl

theorem g_step {st : StatementKind} (hW : W h → W h1)
    (H : G cm stop od b (i + 1) rest tm h1)
    (hE : ∀ bb, W h → Trusted.MirSemantics.getElem? Captured.body_0.basicBlocks b = some bb →
      Trusted.MirSemantics.getElem? bb.statements i = some st →
      evalStepV2 (P 0) (mkStateV2 [fr 0 b i (L h) none none] cm (M cm)) =
        .step (mkStateV2 [fr 0 b (i + 1) (L h1) none none] cm (M cm))) :
    G cm stop od b i (st :: rest) tm h := fun bb hB hG hL hT q =>
  let ⟨f, hf⟩ := H bb hB (fun k => by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hG (k + 1))
    (by rw [Nat.add_assoc, Nat.add_comm 1]; exact hL) hT (hW q)
  ⟨f + 1, wpUntilV2_step_eq (hE bb q hB (hG 0)) hf⟩

theorem g_nop (H : G cm stop od b (i + 1) rest tm h) : G cm stop od b i (.nop :: rest) tm h :=
  g_step id H fun _ _ hB hS => evalStepV2_stmt_frame_step (callers := []) (frame := fr 0 b i (L h) none none)
    (body := Captured.body_0) rfl hB hS rfl

theorem g_live (hk : lt246 k) (hT : Trusted.MirSemantics.getElem? B k = some ty)
    (H : G cm stop od b (i + 1) rest tm (upd h k (liveUninitSlot ty))) :
    G cm stop od b i (.storageLive k :: rest) tm h :=
  g_step W.live H fun _ q hB hS => evalStepV2_stmt_frame_step (callers := []) (frame := fr 0 b i (L h) none none)
    (body := Captured.body_0) rfl hB hS (by
      unfold evalStatementV2
      dsimp only
      rw [hT, L_get h hk]
      dsimp only
      rw [L_set h _ hk]
      dsimp only
      rw [(q k).1])

theorem g_dead (hk : lt246 k) (h0 : Nat.beq k 0 = false)
    (hM : Nat.testBit mask k = false) (H : G cm stop od b (i + 1) rest tm (upd h k .dead)) :
    G cm stop od b i (.storageDead k :: rest) tm h :=
  g_step (W.dead hM) H fun _ q hB hS => evalStepV2_stmt_frame_step (callers := []) (frame := fr 0 b i (L h) none none)
    (body := Captured.body_0) rfl hB hS (by
      unfold evalStatementV2
      dsimp only
      rw [ite_bool_false h0, L_get h hk]
      dsimp only
      rw [L_set h _ hk]
      dsimp only
      rw [(q k).1])

theorem g_assign (hk : lt246 k) (hT : Trusted.MirSemantics.getElem? B k = some ty)
    (hR : Rv cm h ty rv v h1) (hC : checkValV2 v ty = true)
    (hI : W h1 → ∃ o, h1 k = .immediate o)
    (hZ : checkAssignCopyHazardV2 B (L h) (M cm) (.local k) ty rv = .ok ())
    (H : G cm stop od b (i + 1) rest tm (upd h1 k (im v))) :
    G cm stop od b i (.assign ⟨k, []⟩ rv :: rest) tm h :=
  g_step (fun q => (hR.2 q).im) H fun _ q hB hS => evalStepV2_assign_local_callers (body := Captured.body_0)
    (callers := []) (f := fr 0 b i (L h) none none) rfl hB hS
    (by unfold placeStaticTyV2; dsimp only; rw [show Trusted.MirSemantics.getElem? _ k = _ from hT])
    hR.1 (let ⟨_, e⟩ := hI (hR.2 q)
      writePlaceDestV2_immediate_ok hC ((L_get h1 hk).trans (congrArg some e)) (L_set h1 _ hk)) hZ

/-- A terminator that goes to block `t`. -/
theorem g_term (hW : W h → W h1) (H : At cm stop od t 0 h1)
    (hE : ∀ bb, W h → Trusted.MirSemantics.getElem? Captured.body_0.basicBlocks b = some bb →
      Trusted.MirSemantics.getElem? bb.statements i = none →
      Nat.beq i bb.statements.length = true → bb.terminator = tm →
      evalStepV2 (P 0) (mkStateV2 [fr 0 b i (L h) none none] cm (M cm)) =
        .step (mkStateV2 [fr 0 t 0 (L h1) none none] cm (M cm))) :
    G cm stop od b i [] tm h := fun bb hB hG hL hT q =>
  let ⟨f, hf⟩ := H (hW q)
  ⟨f + 1, wpUntilV2_step_eq (hE bb q hB (hG 0)
    (by rw [← hL]; exact Nat.beq_refl i) hT) hf⟩

theorem g_goto (H : At cm stop od t 0 h) : G cm stop od b i [] (.goto t) h :=
  g_term id H fun _ _ hB hS hL hT => evalStepV2_goto (body := Captured.body_0) rfl hB hS hL hT

theorem g_assert {e : Bool} {mk : AssertKind} {uw : UnwindAction}
    (hO : Op cm h o .bool (.bool e) h1) (H : At cm stop od t 0 h1) :
    G cm stop od b i [] (.assert o e mk t uw) h :=
  g_term hO.2 H fun _ _ hB hS hL hT => evalStepV2_assert_bool_ok (body := Captured.body_0) rfl hB hS hL
    hT (evalPrimitiveOperandV2_of_slot hO.1)

theorem g_switch {e : Bool} {ts : SwitchTargets} (hO : Op cm h o .bool (.bool e) h1)
    (hS' : evalBoolSwitchBranches e ts.otherwise ts.branches = .ok t)
    (H : At cm stop od t 0 h1) : G cm stop od b i [] (.switchInt o ts) h :=
  g_term hO.2 H fun _ _ hB hS hL hT => evalStepV2_switchInt_bool (body := Captured.body_0) rfl hB hS hL
    hT (evalPrimitiveOperandV2_of_slot hO.1) hS'

/-- `switchInt` on a `bool`, taken and not taken. -/
theorem g_yes {f : Nat} (hO : Op cm h o .bool (.bool true) h1) (H : At cm stop od t 0 h1) :
    G cm stop od b i [] (.switchInt o ⟨[(BitVec.ofNat 128 0, f)], t⟩) h := g_switch hO rfl H
theorem g_no {f : Nat} (hO : Op cm h o .bool (.bool false) h1) (H : At cm stop od f 0 h1) :
    G cm stop od b i [] (.switchInt o ⟨[(BitVec.ofNat 128 0, f)], t⟩) h := g_switch hO rfl H

theorem g_ret {x : BitVec 32} (hCM : validCallerMemory cm = true) (hv : h 0 = im (u32 x))
    (hB' : (Trusted.MirSemantics.getElem? Captured.body_0.basicBlocks b).map (·.cleanup) = some false)
    (H : od (.returned ⟨u32 x, cm⟩)) : G cm stop od b i [] .return_ h :=
  fun bb hB hG hL hT _ => ⟨1, wpUntilV2_done_eq (evalStepV2_return_entry_any hCM
    (body := Captured.body_0) rfl hB (hG 0) (by rw [← hL]; exact Nat.beq_refl i) hT
    (by rw [hB] at hB'; exact Option.some.inj hB') rfl
    ((L_get h rfl).trans (congrArg some hv)) rfl rfl) H⟩

theorem not_ind (hk : lt246 k) (hI : ∃ o, h k = .immediate o) :
    localIsIndirectV2 (L h) k = false := by
  let ⟨_, e⟩ := hI
  unfold localIsIndirectV2
  rw [L_get h hk, e]

/-- A call of `jhash_mix` or `jhash_final`, by its summary. -/
theorem g_call {callee : Nat} {cb : Body} {o1 o2 o3 : Operand} {uw : UnwindAction}
    {x y z : BitVec 32} {r : Val}
    (hSum : CallSummaryV2 (P 0) callee (fun a _ => a = [u32 x, u32 y, u32 z])
      (fun _ m v m' => v = r ∧ m' = m) od (fun _ => False))
    (q1 : Op cm h o1 uty (u32 x) h1) (q2 : Op cm h1 o2 uty (u32 y) h2)
    (q3 : Op cm h2 o3 uty (u32 z) h3)
    (hU : ∀ c, uw ≠ .cleanup c) (hD : moveDefinitelyDisjoint [o1, o2, o3] ⟨k, []⟩ = true)
    (hP : callInPlaceArgsV2 (L h) [o1, o2, o3] = false)
    (hJ : W h → ∃ o, h k = .immediate o)
    (hk : lt246 k) (hT' : Trusted.MirSemantics.getElem? B k = some ty)
    (hC : Trusted.MirSemantics.getElem? Captured.program.bodies callee = some cb)
    (hA : bodyCallAdmittedV2 cb = true)
    (hR : Trusted.MirSemantics.getElem? cb.locals 0 = some ty) (hE : MirTy.beq ty ty = true)
    (hN : paramTysV2 cb = [uty, uty, uty])
    (hVt : ((Captured.program.vtables.isEmpty && cb.vtables.isEmpty) ||
      vtableDescListBeq cb.vtables Captured.program.vtables) = true)
    (hI : W h3 → ∃ o, h3 k = .immediate o) (hV : checkValV2 r ty = true)
    (H : At cm stop od t 0 (upd h3 k (im r))) :
    G cm stop od b i [] (.call callee [o1, o2, o3] ⟨k, []⟩ (some t) uw) h :=
  fun bb hB hG hL hT q => by
    have q' := q3.2 (q2.2 (q1.2 q))
    let ⟨_, e⟩ := hI q'
    have hEnd : Nat.beq i bb.statements.length = true := by rw [← hL]; exact Nat.beq_refl i
    have hs : Trusted.MirSemantics.getElem? (L h3) k = some (.immediate _) :=
      (L_get h3 hk).trans (congrArg some e)
    exact wpUntilV2_call_of_summary (caller1 := fr 0 b i (L h3) none none)
      (rest := []) (callerBody := Captured.body_0) (args := [u32 x, u32 y, u32 z])
      hSum hC rfl
      (evalStepV2_call_ok (caller := fr 0 b i (L h) none none) (body := Captured.body_0)
        (typedArgs := [(uty, u32 x), (uty, u32 y), (uty, u32 z)]) (rest := [])
        rfl hB (hG 0) hEnd hT hU hD hP (not_ind hk (hJ q)) hT' hC hA hR hE (args3 q1 q2 q3) hs
        (fun h => by cases h) (by rw [hN]; rfl) (by rw [hN]; exact chk3 _ _ _)
        (by rw [hN]; rfl) (by rw [hN]; rfl) (by rw [hN]; rfl) hVt)
      rfl hB hT hT' hEnd rfl (fun v m' ⟨hr, hm⟩ => by
        subst hr hm
        exact ⟨_, _, writePlaceV2_immediate_ok hV hs (L_set h3 _ hk), H q'.im⟩)

theorem g_add {o1 o2 : Operand} {uw : UnwindAction} {x y : BitVec 32}
    (q1 : Op cm h o1 uty (u32 x) h1) (q2 : Op cm h1 o2 uty (u32 y) h2)
    (hk : lt246 k) (hI : W h2 → ∃ o, h2 k = .immediate o)
    (hA : sysrootCallTargetAdmittedV2 Captured.body_0
      (sysrootNumBody ⟨.wrappingAdd, .i32, false⟩) [o1, o2] ⟨k, []⟩ (some t) uw
      (P 0).panicStrategy = true)
    (H : At cm stop od t 0 (upd h2 k (im (u32 (x + y))))) :
    G cm stop od b i [] (.sysrootCall ⟨.wrappingAdd, .i32, false⟩ [o1, o2] ⟨k, []⟩ (some t) uw) h :=
  fun _ hB hG hL hT q => let ⟨_, e⟩ := hI (q2.2 (q1.2 q))
    go_sys (body := Captured.body_0) rfl hB (hG 0) (by rw [← hL]; exact Nat.beq_refl i) hT
      (args2 q1 q2) (ev_add x y) ((L_get h2 hk).trans (congrArg some e)) (L_set h2 _ hk) rfl hA (H (q2.2 (q1.2 q)).im)

theorem g_core {op : CoreCallOp} {uw : UnwindAction}
    (hO : Op cm h o t1 v1 h1) (hk : lt246 k)
    (hT' : Trusted.MirSemantics.getElem? B k = some ty)
    (hX : execCoreCallOpWithMemOutcome (M cm) op [(t1, v1)] ty = .ok v (M cm))
    (hC : checkValV2 v ty = true) (hI : W h1 → ∃ o, h1 k = .immediate o)
    (hA : coreCallOperandsAdmittedV2 (L h) op [o] ⟨k, []⟩ = true)
    (hV : ∀ vt m a d, execCoreCallOpWithVTablesOutcome vt m op a d =
      execCoreCallOpWithMemOutcome m op a d)
    (H : At cm stop od t 0 (upd h1 k (im v))) :
    G cm stop od b i [] (.coreCall op [o] ⟨k, []⟩ (some t) uw) h :=
  g_term (fun q => (hO.2 q).im) H fun _ q hB hS hL hT => let ⟨_, e⟩ := hI (hO.2 q)
    evalStepV2_coreCall_ok (f := fr 0 b i (L h) none none) (body := Captured.body_0)
      (callers := []) rfl hB hS hL hT rfl hT'
      (by unfold evalArgOperandsV2; rw [show evalOperandToSlotV2 _ _ _ o = _ from hO.1]; rfl) hX
      (writePlaceV2_immediate_ok hC ((L_get h1 hk).trans (congrArg some e)) (L_set h1 _ hk)) hA
      (hV _ _ _ _)

/-! ## Running a block -/

/-- The live variables at the start of a block after the loop or of the loop:
`index = i`, `length = r`, and `a`, `b`, `c`. -/
structure Fr (p : PtrVal) (ln : UInt64) (i r : Nat) (a b c : BitVec 32)
    (h : Nat → LocalSlot) : Prop where
  h1 : h 1 = im (.slicePtr p ln)
  h3 : h 3 = im (w r)
  h6 : h 6 = im (n i)
  h7 : h 7 = im (u32 a)
  h11 : h 11 = im (u32 b)
  h12 : h 12 = im (u32 c)

end

theorem bnd {i K k N : Nat} (h : i + K < N) (hk : Nat.ble k K = true) : i + k < N :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_ble_eq_true hk) i) h

theorem ln_lt (ln : UInt64) : ln.toNat < 2 ^ 64 := ln.toBitVec.isLt

theorem ev_ge_t {r t : Nat} (hr : r < 2 ^ 32) (ht : t < 2 ^ 32) (h : t ≤ r) :
    evalBinOp .ge (w r) (w t) = .ok (.bool true) := by rw [ev_ge hr ht, decide_eq_true h]
theorem ev_ge_f {r t : Nat} (hr : r < 2 ^ 32) (ht : t < 2 ^ 32) (h : ¬ t ≤ r) :
    evalBinOp .ge (w r) (w t) = .ok (.bool false) := by rw [ev_ge hr ht, decide_eq_false h]
theorem ev_gt_t {r t : Nat} (hr : r < 2 ^ 32) (ht : t < 2 ^ 32) (h : t < r) :
    evalBinOp .gt (w r) (w t) = .ok (.bool true) := by rw [ev_gt hr ht, decide_eq_true h]
theorem ev_gt_f {r t : Nat} (hr : r < 2 ^ 32) (ht : t < 2 ^ 32) (h : ¬ t < r) :
    evalBinOp .gt (w r) (w t) = .ok (.bool false) := by rw [ev_gt hr ht, decide_eq_false h]
theorem ev_eq_t {r t : Nat} (hr : r < 2 ^ 32) (ht : t < 2 ^ 32) (h : r = t) :
    evalBinOp .eq (w r) (w t) = .ok (.bool true) := by rw [ev_eq hr ht, decide_eq_true h]
theorem ev_eq_f {r t : Nat} (hr : r < 2 ^ 32) (ht : t < 2 ^ 32) (h : ¬ r = t) :
    evalBinOp .eq (w r) (w t) = .ok (.bool false) := by rw [ev_eq hr ht, decide_eq_false h]

/-- The value of a local. -/
macro "lk" : tactic => `(tactic| first | exact rfl | assumption)
/-- A slot is allocated. -/
macro "sl" : tactic => `(tactic| first
  | exact fun _ => ⟨_, rfl⟩ | exact fun q => (q _).2 rfl
  | exact fun _ => ⟨_, by assumption⟩ | exact fun _ => by assumption)
/-- An index is in bounds, or fits `usize`. -/
macro "bd" : tactic => `(tactic| first
  | assumption | exact ln_lt _ | exact bnd ‹_› rfl
  | exact Nat.lt_trans (bnd ‹_› rfl) (ln_lt _)
  | exact Nat.lt_trans ‹_› (ln_lt _)
  | exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans ‹_ + _ < UInt64.toNat _› (ln_lt _))
  | decide)
/-- A value has its type. -/
macro "cv" : tactic => `(tactic| first
  | exact u_ok _ | exact byte_ok _ | exact n_ok (by bd) | exact w_ok (by assumption) | exact rfl)
/-- A comparison of `length` with a constant. -/
macro "cmp" : tactic => `(tactic| first
  | exact ev_ge_t (by assumption) (by decide) (by assumption)
  | exact ev_ge_f (by assumption) (by decide) (by assumption)
  | exact ev_gt_t (by assumption) (by decide) (by assumption)
  | exact ev_gt_f (by assumption) (by decide) (by assumption)
  | exact ev_eq_t (by assumption) (by decide) (by assumption)
  | exact ev_eq_f (by assumption) (by decide) (by assumption))

/-- One statement or terminator of `jhash_slice`. The `show` selects the case. -/
macro "one" : tactic => `(tactic| first
  | (show G _ _ _ _ _ (.storageDead _ :: _) _ _; refine g_dead rfl rfl rfl ?_)
  | (show G _ _ _ _ _ (.storageLive _ :: _) _ _; refine g_live rfl rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.use (.copy ⟨_, []⟩)) :: _) _ _; refine g_assign rfl rfl (rv_use (op_copy rfl rfl rfl (by lk)) rfl) (by cv) (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.use (.move _)) :: _) _ _; refine g_assign rfl rfl (rv_use (op_move rfl rfl rfl (by lk)) rfl) (by cv) (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.use (.constant ⟨.unit, _⟩)) :: _) _ _; refine g_assign rfl rfl (rv_use op_unit rfl) rfl (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.use (.copy ⟨_, .deref :: _⟩)) :: _) _ _; refine g_assign rfl rfl (rv_use (op_elem ‹_› (by lk) rfl rfl (by lk) (by bd)) rfl)
      (by cv) (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.unaryOp _ _) :: _) _ _; refine g_assign rfl rfl (rv_meta ‹_› (by lk)) (by cv) (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.binaryOp .add (.move _) _) :: _) _ _; refine g_assign rfl rfl (rv_bin (op := .add) (op_move rfl rfl rfl (by lk)) (op_n rfl)
      rfl rfl (by intro e; cases e) (ev_idx (by bd) (by decide))) (by cv) (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.binaryOp .lt _ _) :: _) _ _; refine g_assign rfl rfl (rv_bin (op := .lt) (op_copy rfl rfl rfl (by lk))
      (op_copy rfl rfl rfl (by lk)) rfl rfl (by intro e; cases e) (ev_lt (ln_lt _) (by bd)))
      rfl (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.cast _ _ _) :: _) _ _; refine g_assign rfl rfl (rv_cast (op_move rfl rfl rfl (by lk)) rfl (cast_byte _))
      (by cv) (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.binaryOp .shl _ _) :: _) _ _; refine g_assign rfl rfl (rv_bin (op := .shl) (op_move rfl rfl rfl (by lk)) (op_const rfl)
      rfl rfl (by intro e; cases e) (ev_shl _ (by decide))) (by cv) (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.binaryOp .add (.copy _) _) :: _) _ _; refine g_assign rfl rfl (rv_bin (op := .add) (op_copy rfl rfl rfl (by lk)) (op_n rfl)
      rfl rfl (by intro e; cases e) (ev_idx (by bd) (by decide))) (by cv) (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.binaryOp .sub _ _) :: _) _ _; refine g_assign rfl rfl (rv_bin (op := .sub) (op_copy rfl rfl rfl (by lk)) (op_w rfl)
      rfl rfl (by intro e; cases e) (ev_sub12 (by assumption) (Nat.le_of_lt (by assumption))))
      (w_ok (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by assumption))) (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.binaryOp _ (.move _) _) :: _) _ _; refine g_assign rfl rfl (rv_bin (op_move rfl rfl rfl (by lk)) (op_w rfl)
      rfl rfl (by intro e; cases e) (by cmp)) rfl (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.use (.copy ⟨_, .field _ _ :: _⟩)) :: _) _ _; refine g_assign rfl rfl (rv_use (op_fld (by lk) (by first
      | exact .inl ⟨rfl, rfl⟩ | exact .inr (.inl ⟨rfl, rfl⟩) | exact .inr (.inr ⟨rfl, rfl⟩))) rfl)
      (by cv) (by sl) rfl ?_)
  | (show G _ _ _ _ _ (.assign _ (.aggregateArray _ _) :: _) _ _; refine g_assign rfl rfl (rv_arr (op_move rfl rfl rfl (by lk)) (op_move rfl rfl rfl (by lk))
      (op_move rfl rfl rfl (by lk)) (op_move rfl rfl rfl (by lk))) (arr_ok _ _ _ _) (by sl) rfl ?_)
  | (show G _ _ _ _ _ [] (.assert ..) _; refine g_assert (op_move rfl rfl rfl (by lk)) (g_enter rfl ?_))
  | (show G _ _ _ _ _ [] (.sysrootCall ..) _; refine g_add (op_move rfl rfl rfl (by lk)) (op_move rfl rfl rfl (by lk)) rfl (by sl) rfl
      (g_enter rfl ?_))
  | (show G _ _ _ _ _ [] (.coreCall (.intFromLeBytes ..) ..) _; refine g_core (op_move rfl rfl rfl (by lk)) rfl rfl (exec_le _ _ _ _ _) (by cv) (by sl) rfl
      (fun _ _ _ _ => rfl) (g_enter rfl ?_))
  | (show G _ _ _ _ _ (.nop :: _) _ _; refine g_nop ?_))

section
attribute [local irreducible] w n byteV u32 G
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ## After the loop -/

theorem last_yes {s : List UInt8} {i r j sh : Nat} (h : j < r) :
    last s i r j sh = BitVec.ofNat 32 (s.getD (i + j) 0).toNat <<< sh := ite_eq_left h
theorem last_yes0 {s : List UInt8} {i r j : Nat} (h : j < r) :
    last s i r j 0 = BitVec.ofNat 32 (s.getD (i + j) 0).toNat :=
  (last_yes h).trans (BitVec.shiftLeft_zero _)
theorem last_no {s : List UInt8} {i r j sh : Nat} (h : ¬ j < r) :
    last s i r j sh = 0#32 := ite_eq_right h

section
variable {cm : CallerMemory} {p : PtrVal} {ln : UInt64} {s : List UInt8}
  {stop : State → Prop} {od : TerminalOut → Prop} {i r : Nat} {a b c : BitVec 32}

/-- From block `bk` with these variables the execution goes well. -/
def K (cm : CallerMemory) (p : PtrVal) (ln : UInt64) (stop : State → Prop)
    (od : TerminalOut → Prop) (i r bk : Nat) (a b c : BitVec 32) : Prop :=
  ∀ h, Fr p ln i r a b c h → At cm stop od bk 0 h

/-- One of the tests `if length >= j + 1 { .. }`. -/
macro "tail_block" c:term ", " H:ident ", " hi:ident : tactic => `(tactic| (
  intro h ⟨h1, h3, h6, h7, h11, h12⟩
  refine g_enter rfl ?_
  by_cases hj : $c
  · have hb := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) $hi
    first | rw [last_yes0 hj] at $H:ident | rw [last_yes hj] at $H:ident
    repeat one
    refine g_yes (op_move rfl rfl rfl (by lk)) (g_enter rfl ?_)
    repeat one
    exact g_goto ($H _ ⟨by lk, by lk, by lk, by lk, by lk, by lk⟩)
  · rw [last_no hj, BitVec.add_zero] at $H:ident
    repeat one
    refine g_no (op_move rfl rfl rfl (by lk)) (g_enter rfl ?_)
    repeat one
    exact g_goto ($H _ ⟨by lk, by lk, by lk, by lk, by lk, by lk⟩)))

variable (E : Env cm p ln s) (hr : r < 2 ^ 32) (hi : i + r ≤ ln.toNat)
include E hr hi

theorem k30 (H : K cm p ln stop od i r 35 a b (c + last s i r 10 16)) :
    K cm p ln stop od i r 30 a b c := by tail_block (10 < r), H, hi

theorem k35 (H : K cm p ln stop od i r 40 a b (c + last s i r 9 8)) :
    K cm p ln stop od i r 35 a b c := by tail_block (9 < r), H, hi

theorem k40 (H : K cm p ln stop od i r 45 a b (c + last s i r 8 0)) :
    K cm p ln stop od i r 40 a b c := by tail_block (8 < r), H, hi

theorem k45 (H : K cm p ln stop od i r 50 a (b + last s i r 7 24) c) :
    K cm p ln stop od i r 45 a b c := by tail_block (7 < r), H, hi

theorem k50 (H : K cm p ln stop od i r 55 a (b + last s i r 6 16) c) :
    K cm p ln stop od i r 50 a b c := by tail_block (6 < r), H, hi

theorem k55 (H : K cm p ln stop od i r 60 a (b + last s i r 5 8) c) :
    K cm p ln stop od i r 55 a b c := by tail_block (5 < r), H, hi

theorem k60 (H : K cm p ln stop od i r 65 a (b + last s i r 4 0) c) :
    K cm p ln stop od i r 60 a b c := by tail_block (4 < r), H, hi

theorem k65 (H : K cm p ln stop od i r 70 (a + last s i r 3 24) b c) :
    K cm p ln stop od i r 65 a b c := by tail_block (3 < r), H, hi

theorem k70 (H : K cm p ln stop od i r 75 (a + last s i r 2 16) b c) :
    K cm p ln stop od i r 70 a b c := by tail_block (2 < r), H, hi

theorem k75 (H : K cm p ln stop od i r 80 (a + last s i r 1 8) b c) :
    K cm p ln stop od i r 75 a b c := by tail_block (1 < r), H, hi

end

section
variable {cm : CallerMemory} {p : PtrVal} {ln : UInt64} {s : List UInt8}
  {stop : State → Prop} {od : TerminalOut → Prop} {i r : Nat} {a b c : BitVec 32}

/-- The same as `K` where `_13`, the result of the loop, is still allocated. -/
def Kl (cm : CallerMemory) (p : PtrVal) (ln : UInt64) (stop : State → Prop)
    (od : TerminalOut → Prop) (i r bk : Nat) (a b c : BitVec 32) : Prop :=
  ∀ h, Fr p ln i r a b c h → (∃ o, h 13 = .immediate o) → At cm stop od bk 0 h

variable (E : Env cm p ln s) (hr : r < 2 ^ 32) (hi : i + r ≤ ln.toNat)
include E hr hi

theorem k25 (h12' : r ≤ 12) (H : K cm p ln stop od i r 30 a b (c + last s i r 11 24)) :
    Kl cm p ln stop od i r 25 a b c := by
  intro h ⟨h1, h3, h6, h7, h11, h12⟩ h13
  refine g_enter rfl ?_
  by_cases hj : r = 12
  · have hj' : 11 < r := by rw [hj]; decide
    have hb := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj' _) hi
    rw [last_yes hj'] at H
    repeat one
    refine g_yes (op_move rfl rfl rfl (by lk)) (g_enter rfl ?_)
    repeat one
    exact g_goto (H _ ⟨by lk, by lk, by lk, by lk, by lk, by lk⟩)
  · rw [last_no (fun q => hj (Nat.le_antisymm h12' q)), BitVec.add_zero] at H
    repeat one
    refine g_no (op_move rfl rfl rfl (by lk)) (g_enter rfl ?_)
    repeat one
    exact g_goto (H _ ⟨by lk, by lk, by lk, by lk, by lk, by lk⟩)

/-- The last test, `if length >= 1 { .. jhash_final } else { c }`, and the return. -/
theorem k80 (H : od (.returned ⟨u32 (if 0 < r then jhashFinal (a + last s i r 0 0) b c else c), cm⟩)) :
    K cm p ln stop od i r 80 a b c := by
  intro h ⟨h1, h3, h6, h7, h11, h12⟩
  refine g_enter rfl ?_
  by_cases hj : 0 < r
  · have hb : i < ln.toNat := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hi
    rw [ite_eq_left hj, last_yes0 hj] at H
    have hj1 : 1 ≤ r := hj
    repeat one
    refine g_yes (op_move rfl rfl rfl (by lk)) (g_enter rfl ?_)
    repeat one
    refine g_call (final_summary 0 od _ _ _) (op_move rfl rfl rfl (by lk))
      (op_move rfl rfl rfl (by lk)) (op_move rfl rfl rfl (by lk)) (fun _ h => by cases h)
      rfl rfl (by sl) rfl rfl rfl rfl rfl rfl rfl rfl (by sl) (u_ok _) (g_enter rfl ?_)
    repeat one
    exact g_goto (g_enter rfl (g_ret E.cmv (by lk) rfl H))
  · rw [ite_eq_right hj] at H
    have hj1 : ¬ 1 ≤ r := hj
    repeat one
    refine g_no (op_move rfl rfl rfl (by lk)) (g_enter rfl ?_)
    repeat one
    exact g_goto (g_enter rfl (g_ret E.cmv (by lk) rfl H))

theorem ktail (h12' : r ≤ 12) (H : od (.returned ⟨u32 (tail s i r a b c), cm⟩)) :
    Kl cm p ln stop od i r 25 a b c :=
  k25 E hr hi h12' <| k30 E hr hi <| k35 E hr hi <| k40 E hr hi <| k45 E hr hi <|
  k50 E hr hi <| k55 E hr hi <| k60 E hr hi <| k65 E hr hi <| k70 E hr hi <|
  k75 E hr hi <| k80 E hr hi H

end

/-! ## The loop -/

section
variable {cm : CallerMemory} {p : PtrVal} {ln : UInt64} {s : List UInt8}
  {stop : State → Prop} {od : TerminalOut → Prop} {i r : Nat} {a b c : BitVec 32}

variable (E : Env cm p ln s) (hr : r < 2 ^ 32) (hi : i + r ≤ ln.toNat)
include E hr hi

/-- One iteration. -/
theorem loop_body (hj : 12 < r) {x : BitVec 32 × BitVec 32 × BitVec 32}
    (hx : x = jhashMix (a + le32 s i) (b + le32 s (i + 4)) (c + le32 s (i + 8)))
    (H : Kl cm p ln stop od (i + 12) (r - 12) 4 x.1 x.2.1 x.2.2) :
    Kl cm p ln stop od i r 4 a b c := by
  intro h ⟨h1, h3, h6, h7, h11, h12⟩ h13
  have hb := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hi
  have hb0 : i < ln.toNat := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb
  subst hx
  refine g_enter rfl ?_
  repeat one
  refine g_yes (op_move rfl rfl rfl (by lk)) (g_enter rfl ?_)
  repeat one
  refine g_call (mix_summary 0 od _ _ _) (op_move rfl rfl rfl (by lk))
    (op_move rfl rfl rfl (by lk)) (op_move rfl rfl rfl (by lk)) (fun _ h => by cases h)
    rfl rfl (by sl) rfl rfl rfl rfl rfl rfl rfl rfl (by sl) (mixV_ok _) (g_enter rfl ?_)
  repeat one
  exact g_goto (H _ ⟨by lk, by lk, by lk, by lk, by lk, by lk⟩ (by lk))

theorem loop_exit (hj : ¬ 12 < r) (H : od (.returned ⟨u32 (tail s i r a b c), cm⟩)) :
    Kl cm p ln stop od i r 4 a b c := by
  intro h ⟨h1, h3, h6, h7, h11, h12⟩ h13
  refine g_enter rfl ?_
  repeat one
  refine g_no (op_move rfl rfl rfl (by lk)) ?_
  exact ktail E hr hi (Nat.le_of_not_lt hj) H _ ⟨by lk, by lk, by lk, by lk, by lk, by lk⟩ (by lk)

end

theorem loop {cm : CallerMemory} {p : PtrVal} {ln : UInt64} {s : List UInt8}
    {stop : State → Prop} {od : TerminalOut → Prop} (E : Env cm p ln s) :
    ∀ (fuel i r : Nat) (a b c : BitVec 32), r ≤ fuel → r < 2 ^ 32 → i + r ≤ ln.toNat →
      od (.returned ⟨u32 (rounds s fuel i r a b c), cm⟩) → Kl cm p ln stop od i r 4 a b c
  | 0, _, _, _, _, _, hf, hr, hi, H =>
    loop_exit E hr hi (fun q => absurd (Nat.lt_of_lt_of_le q hf) (Nat.not_lt_zero _)) H
  | fuel + 1, i, r, a, b, c, hf, hr, hi, H => by
    unfold rounds at H
    by_cases hj : 12 < r
    · rw [ite_eq_left hj] at H
      have h12 : 12 ≤ r := Nat.le_of_lt hj
      exact loop_body E hr hi hj rfl (loop E fuel (i + 12) (r - 12) _ _ _
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h12)
          (by decide)) hf))
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr)
        (by rw [Nat.add_assoc, Nat.add_sub_cancel' h12]; exact hi) H)
    · rw [ite_eq_right hj] at H
      exact loop_exit E hr hi hj H

end

/-! ## Before the loop -/

theorem exec_len {cm : CallerMemory} {p : PtrVal} {ln : UInt64} {s : List UInt8}
    (E : Env cm p ln s) :
    execCoreCallOpWithMemOutcome (M cm) .sliceLen
      [(.ref .shared (.slice u8), .slicePtr p ln)] isz = .ok (n ln.toNat) (M cm) := by
  have h : execCoreCallOp (M cm) .sliceLen
      [(.ref .shared (.slice u8), .slicePtr p ln)] isz = .ok (n ln.toNat) := by
    unfold execCoreCallOp
    dsimp only
    rw [E.ref]
    dsimp only
    rw [truncateBits_ofNat_of_lt .isize (show ln.toNat < _ from ln.toBitVec.isLt)]
    rfl
  unfold execCoreCallOpWithMemOutcome
  rw [show execAllocCoreCallOutcome (M cm) .sliceLen
    [(.ref .shared (.slice u8), .slicePtr p ln)] isz = none from rfl]
  dsimp only
  unfold execCoreCallWithMemOutcome
  dsimp only
  rw [h]

theorem w_u {k : Nat} (h : k < 2 ^ 32) : w k = u32 (BitVec.ofNat 32 k) := u_const h

section
attribute [local irreducible] w n byteV u32 G
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem start {cm : CallerMemory} {p : PtrVal} {ln : UInt64} {s : List UInt8}
    {stop : State → Prop} {od : TerminalOut → Prop} {iv : BitVec 32} (E : Env cm p ln s)
    (hw : checkValV2 (.slicePtr p ln) (.ref .shared (.slice u8)) = true)
    (H : od (.returned ⟨u32 (jhash s iv), cm⟩)) {h : Nat → LocalSlot}
    (h1 : h 1 = im (.slicePtr p ln)) (h2 : h 2 = im (u32 iv)) : At cm stop od 0 0 h := by
  have hr : ln.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hu : w (ln.toNat % 2 ^ 32) = u32 (BitVec.ofNat 32 (ln.toNat % 2 ^ 32)) := w_u hr
  have hd : w 3735928559 = u32 0xdeadbeef#32 := w_u (by decide)
  unfold jhash at H
  rw [E.has.1] at H
  refine g_enter rfl ?_
  repeat one
  refine g_assign rfl rfl (rv_ref E (by lk)) (hw) (by sl) rfl ?_
  refine g_core (op_move rfl rfl rfl (by lk)) rfl rfl (exec_len E) (n_ok (ln_lt ln)) (by sl) rfl
    (fun _ _ _ _ => rfl) (g_enter rfl ?_)
  repeat one
  refine g_assign rfl rfl (rv_cast (op_move rfl rfl rfl (by lk)) rfl (cast_len (ln_lt ln)))
    (w_ok hr) (by sl) rfl ?_
  repeat one
  refine g_assign rfl rfl (rv_use (op_n rfl) rfl) (n_ok (by decide)) (by sl) rfl ?_
  repeat one
  refine g_add (x := 0xdeadbeef#32) (by rw [← hd]; exact op_w rfl)
    (op_move rfl rfl rfl (congrArg im hu)) rfl (by sl) rfl (g_enter rfl ?_)
  repeat one
  exact g_goto (loop E _ 0 _ _ _ _ (Nat.le_refl _) hr (by rw [Nat.zero_add]; exact Nat.mod_le _ _)
    H _ ⟨by lk, by lk, by lk, by lk, by lk, by lk⟩ ⟨_, rfl⟩)
end

/-! ## The first state -/

/-- The slots that `initLocalsLoop` makes. -/
noncomputable def h0 (args : List Val) (k : Nat) : LocalSlot :=
  match Trusted.MirSemantics.getElem? B k with
  | none => .dead
  | some ty =>
    if Nat.beq k 0 then liveUninitSlot ty
    else if Nat.ble k Captured.body_0.argumentCount then
      match Trusted.MirSemantics.getElem? args (k - 1) with
      | some v => .immediate (some v)
      | none => .dead
    else if hasStorageAnnotation Captured.body_0 k then .dead
    else liveUninitSlot ty

theorem init_tab (args : List Val) : ∀ (ts : List MirTy) (j : Nat),
    (∀ k, Trusted.MirSemantics.getElem? B (j + k) = Trusted.MirSemantics.getElem? ts k) →
    initLocalsLoop Captured.body_0 args j ts = tab (h0 args) ts.length j
  | [], _, _ => rfl
  | ty :: ts, j, e => by
    have e0 : Trusted.MirSemantics.getElem? B j = some ty := e 0
    change _ :: initLocalsLoop Captured.body_0 args (j + 1) ts =
      h0 args j :: tab (h0 args) ts.length (j + 1)
    rw [init_tab args ts (j + 1) fun k => by
      rw [Nat.add_assoc, Nat.add_comm 1 k]; exact e (k + 1)]
    refine congrArg (· :: _) ?_
    unfold h0
    rw [e0]; rfl

theorem mask_ok : (List.range 246).all (fun k => !Nat.testBit mask k ||
    (!hasStorageAnnotation Captured.body_0 k && Nat.blt 2 k || Nat.beq k 0)) = true := by
  decide +kernel

theorem some_all : (List.range 246).all (fun k =>
    (Trusted.MirSemantics.getElem? B k).isSome) = true := by decide +kernel

theorem locals_some {k : Nat} (h : k < 246) :
    Trusted.MirSemantics.getElem? B k ≠ none := fun e => by
  have q := List.all_eq_true.mp some_all k (List.mem_range.mpr h)
  rw [e] at q; cases q

theorem W_h0 (args : List Val) : W (h0 args) := fun k => by
  unfold h0
  cases e : Trusted.MirSemantics.getElem? B k with
  | none =>
    refine ⟨fun _ => rfl, fun hk => ?_⟩
    cases Nat.lt_or_ge k 246 with
    | inr hg =>
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : mask < 2 ^ 246)
        (Nat.pow_le_pow_right (by decide) hg))] at hk
      cases hk
    | inl hg => exact absurd e (locals_some hg)
  | some ty =>
    dsimp only
    let ⟨o, eo⟩ := uninit_im ty
    rw [eo]
    cases e0 : Nat.beq k 0 with
    | true => exact ⟨fun _ => rfl, fun _ => ⟨o, rfl⟩⟩
    | false =>
      rw [ite_bool_false rfl]
      have hm : Nat.testBit mask k = true → Nat.ble k 2 = false ∧
          hasStorageAnnotation Captured.body_0 k = false := fun hk => by
        have hg : k < 246 := (Nat.lt_or_ge k 246).elim id fun hg => by
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : mask < 2 ^ 246)
            (Nat.pow_le_pow_right (by decide) hg))] at hk
          cases hk
        have q := List.all_eq_true.mp mask_ok k (List.mem_range.mpr hg)
        rw [hk, e0] at q
        cases e1 : hasStorageAnnotation Captured.body_0 k with
        | true => rw [e1] at q; cases q
        | false =>
          rw [e1] at q
          refine ⟨?_, rfl⟩
          cases e2 : Nat.ble k 2 with
          | false => rfl
          | true =>
            have h2 : Nat.blt 2 k = true := by
              cases e3 : Nat.blt 2 k with
              | true => rfl
              | false => rw [e3] at q; cases q
            exact absurd (Nat.le_of_ble_eq_true e2) (Nat.not_le_of_lt (Nat.le_of_ble_eq_true h2))
      change NI (if Nat.ble k 2 = true then _ else _) ∧ (_ → ∃ o, (if Nat.ble k 2 = true then _ else _) = _)
      cases e2 : Nat.ble k 2 with
      | true =>
        rw [ite_bool_true rfl]
        refine ⟨?_, fun hk => by rw [(hm hk).1] at e2; cases e2⟩
        cases Trusted.MirSemantics.getElem? args (k - 1) with
        | none => exact fun _ => rfl
        | some v => exact fun _ => rfl
      | false =>
        rw [ite_bool_false rfl]
        cases e3 : hasStorageAnnotation Captured.body_0 k with
        | true => exact ⟨fun _ => rfl, fun hk => by rw [(hm hk).2] at e3; cases e3⟩
        | false => exact ⟨fun _ => rfl, fun _ => ⟨o, rfl⟩⟩

/-! ## The claim -/

set_option maxRecDepth 100000

abbrev sty : MirTy := .ref .shared (.slice u8)

theorem slice_main {cm : CallerMemory} {p : PtrVal} {ln : UInt64} {iv : BitVec 32}
    (hV : ValidEntryArgsV2 Captured.body_0 ⟨[.slicePtr p ln, u32 iv], cm⟩) :
    SatisfiesPostV2 (P 0) ⟨[.slicePtr p ln, u32 iv], cm⟩ (fun out =>
      ∃ s, Contains cm p ln.toNat s ∧ out = .returned ⟨u32 (jhash s iv), cm⟩) ∧
    ¬ DivergesV2 (P 0) ⟨[.slicePtr p ln, u32 iv], cm⟩ := by
  have hw : checkValV2 (.slicePtr p ln) sty = true := bool_and_left hV.2.1
  have hR : refValidInMem (M cm) .shared (.slice u8) (.slicePtr p ln) = .ok () := by
    have h := hV.2.2.1
    change refsValidInMemList (M cm) [sty, uty] [.slicePtr p ln, u32 iv] = true at h
    dsimp only [refsValidInMemList, refsValidInMem] at h
    cases e : refValidInMem (M cm) .shared (.slice u8) (.slicePtr p ln) with
    | error x => rw [e] at h; cases h
    | ok u => cases u; rfl
  let ⟨s, E⟩ := env_of hV.1 hR
  have hI := initStateV2_ok_of (p := P 0) (q := ⟨[.slicePtr p ln, u32 iv], cm⟩)
    (body := Captured.body_0) rfl rfl hV.1 rfl rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hV.2.1 hV.2.2.1 hV.2.2.2.1
  rw [init_tab _ _ 0 fun k => by rw [Nat.zero_add]] at hI
  let ⟨f, hf⟩ := start (stop := fun _ => False)
    (od := fun out => ∃ s, Contains cm p ln.toNat s ∧ out = .returned ⟨u32 (jhash s iv), cm⟩)
    E hw ⟨s, E.has, rfl⟩ (h := h0 [.slicePtr p ln, u32 iv]) rfl rfl (W_h0 _)
  let ⟨h1, h2, _⟩ := wellFormed_and_spec_of_wpUntilV2 hI hf (fun _ h => h.elim)
  exact ⟨h1, h2⟩

/-- The first of a list of valid arguments of type `u32`. -/
theorem arg_inv {vs : List Val} {ts : List MirTy}
    (h : checkArgsMatchV2 vs (uty :: ts) = true) :
    ∃ x r, vs = u32 x :: r ∧ checkArgsMatchV2 r ts = true := by
  let ⟨v, r, e, c, h1⟩ := checkArgsMatchV2_cons_iff.mp h
  let ⟨b, eb, hT⟩ := checkValV2_int_iff.mp c
  have hb : b.toNat < 2 ^ 32 := by
    rw [← hT, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
  refine ⟨BitVec.ofNat 32 b.toNat, r, ?_, h1⟩
  rw [← u_const hb, e, eb, show BitVec.ofNat 128 b.toNat = b from
    bitVec_eq_of_toNat_eq (toNat_bvOfNat_128 b.isLt)]

theorem args_uuu {vs : List Val} (h : checkArgsMatchV2 vs [uty, uty, uty] = true) :
    ∃ a b c, vs = [u32 a, u32 b, u32 c] := by
  let ⟨a, _, e0, h0⟩ := arg_inv h
  let ⟨b, _, e1, h1⟩ := arg_inv h0
  let ⟨c, _, e2, h2⟩ := arg_inv h1
  cases checkArgsMatchV2_nil_iff.mp h2
  subst e2 e1
  exact ⟨a, b, c, e0⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun cm p ln iv hV => slice_main hV⟩
  intro d body hF
  match d with
  | 0 =>
    cases hF
    refine ⟨rfl, rfl, fun ⟨args, cm⟩ hV _ => ?_⟩
    let ⟨v, _, e0, c0, h0⟩ := checkArgsMatchV2_cons_iff.mp
      (show checkArgsMatchV2 args [sty, uty] = true from hV.2.1)
    let ⟨p, ln, e, _⟩ := checkValV2_slice_u8_inv c0
    let ⟨iv, _, e1, h1⟩ := arg_inv h0
    cases checkArgsMatchV2_nil_iff.mp h1
    subst e e1; cases e0
    exact (slice_main hV).1.1
  | 1 =>
    cases hF
    refine ⟨rfl, rfl, fun ⟨args, cm⟩ hV _ => ?_⟩
    let ⟨a, b, c, e⟩ := args_uuu (vs := args) hV.2.1
    cases e
    exact entry_of (d := 1) rfl hV
      (initStateV2_ok_of (p := P 1) rfl rfl hV.1 rfl rfl rfl rfl rfl rfl rfl rfl
        hV.2.1 hV.2.2.1 hV.2.2.2.1)
      (fun od => mix_run 1 od a b c none none [] cm _)
  | 2 =>
    cases hF
    refine ⟨rfl, rfl, fun ⟨args, cm⟩ hV _ => ?_⟩
    let ⟨a, b, c, e⟩ := args_uuu (vs := args) hV.2.1
    cases e
    exact entry_of (d := 2) rfl hV
      (initStateV2_ok_of (p := P 2) rfl rfl hV.1 rfl rfl rfl rfl rfl rfl rfl rfl
        hV.2.1 hV.2.2.1 hV.2.2.2.1)
      (fun od => final_run 2 od a b c none none [] cm _)
  | _ + 3 => cases hF

end Proof
