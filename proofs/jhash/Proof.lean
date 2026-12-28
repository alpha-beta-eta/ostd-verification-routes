prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Lemmas
import Expected
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2ReturnMem
import Anneal.MirSymExec.V2
import Anneal.CallSummaryV2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.CallSummaryV2 Spec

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
    (r : BitVec 32) (s : State) : Prop :=
  ∃ b i l body bb, s = mkStateV2 (fr d b i l rd rt :: stack) cm m ∧
    Trusted.MirSemantics.getElem? Captured.program.bodies d = some body ∧
    Trusted.MirSemantics.getElem? body.basicBlocks b = some bb ∧
    Trusted.MirSemantics.getElem? bb.statements i = none ∧
    Nat.beq i bb.statements.length = true ∧ bb.terminator = .return_ ∧
    bb.cleanup = false ∧ Trusted.MirSemantics.getElem? body.locals 0 = some uty ∧
    Trusted.MirSemantics.getElem? l 0 = some (iv r) ∧
    deallocateFrameLocalsV2 m l = .ok m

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

/-- A call whose summary gives the result `z` and leaves memory unchanged. -/
theorem go_call {callee : Nat} {cb : Body} {args : List Operand} {uw : UnwindAction}
    {ta : List (MirTy × Val)} {z : BitVec 32}
    (hSum : CallSummaryV2 (P e) callee (fun a _ => a = argValues ta)
      (fun _ m r m' => r = u32 z ∧ m' = m) od (fun _ => False))
    (hB : Trusted.MirSemantics.getElem? Captured.program.bodies d = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hE : Nat.beq i bb.statements.length = true)
    (hT : bb.terminator = .call callee args ⟨k, []⟩ (some t) uw)
    (hC : Trusted.MirSemantics.getElem? Captured.program.bodies callee = some cb)
    (hK : Trusted.MirSemantics.getElem? body.locals k = some uty)
    (hO : Trusted.MirSemantics.getElem? l1 k = some (.immediate o))
    (hW : Trusted.MirSemantics.setElem? l1 k (iv z) = some l2)
    (hStep : evalStepV2 (P e) (mkStateV2 (fr d b i l rd rt :: stack) cm m) =
      .step (mkStateV2 (calleeFrameV2 callee
        (initLocalsLoop cb (argValues ta) 0 cb.locals) ⟨k, []⟩ t ::
        fr d b i l1 rd rt :: stack) cm m))
    (h : Go e stop od (mkStateV2 (fr d t 0 l2 rd rt :: stack) cm m)) :
    Go e stop od (mkStateV2 (fr d b i l rd rt :: stack) cm m) :=
  wpUntilV2_call_of_summary hSum hC rfl hStep (caller1 := fr d b i l1 rd rt)
    hB hBB hT hK hE rfl (fun r m' ⟨hr, hm⟩ => by
      subst hr hm
      exact ⟨l2, m', writePlaceV2_immediate_ok (u_ok z) hO hW, h⟩)

/-- From "the body reaches its `return`" to a call summary. -/
theorem summary_of {f : Nat} {args : List Val} {z : BitVec 32}
    (hB : Trusted.MirSemantics.getElem? Captured.program.bodies f = some body)
    (h : ∀ rd rt stack cm m, Go e (AtRet f rd rt stack cm m z) od (mkStateV2
      (fr f 0 0 (initLocalsLoop body args 0 body.locals) rd rt :: stack) cm m)) :
    CallSummaryV2 (P e) f (fun a _ => a = args)
      (fun _ m r m' => r = u32 z ∧ m' = m) od (fun _ => False) := by
  intro cb a m dst t stack cm hC hA
  cases hB.symm.trans hC
  subst hA
  refine wpUntilV2_bind_exists (h (some dst) (some t) stack cm m) fun s hs => ?_
  let ⟨b, i, l, body, bb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hs
  subst e1
  exact ⟨0, wpUntilV2_stop ⟨_, body, bb, uty, u32 z, m, rfl, rfl, rfl, rfl, e2, e2,
    e3, e4, e5, e6, e7, e8, e9, e10, rfl, rfl, rfl, rfl⟩⟩

/-- From "the body reaches its `return`" to a theorem about it as an entry. -/
theorem entry_of {args : List Val} {z : BitVec 32}
    (hV : ValidEntryArgsV2 body ⟨args, cm⟩)
    (hI : initStateV2 (P d) ⟨args, cm⟩ = .ok (mkStateV2
      [fr d 0 0 (initLocalsLoop body args 0 body.locals) none none] cm
        (entryMemoryWithCaller cm)))
    (h : ∀ od, Go d (AtRet d none none [] cm (entryMemoryWithCaller cm) z) od (mkStateV2
      [fr d 0 0 (initLocalsLoop body args 0 body.locals) none none] cm
        (entryMemoryWithCaller cm))) :
    SatisfiesPostV2 (P d) ⟨args, cm⟩ (fun o => o = .returned ⟨u32 z, cm⟩) ∧
      ¬ DivergesV2 (P d) ⟨args, cm⟩ := by
  let ⟨f, hf⟩ := wpUntilV2_bind_exists (stop := fun _ => False)
    (h (fun o => o = .returned ⟨u32 z, cm⟩)) fun s hs => by
      let ⟨b, i, l, body, bb, e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := hs
      subst e1
      exact ⟨1, wpUntilV2_done_eq (Anneal.MirSymExec.V2.evalStepV2_return_entry_any
        hV.1 e2 e3 e4 e5 e6 e7 e8 e9 rfl rfl) rfl⟩
  let ⟨h1, h2, _⟩ := wellFormed_and_spec_of_wpUntilV2 hI hf (fun _ h => h.elim)
  exact ⟨h1, h2⟩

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
    Go e (AtRet 2 rd rt stack cm m (jhashFinal a b c)) od (mkStateV2
      (fr 2 0 0 (initLocalsLoop Captured.body_2 [u32 a, u32 b, u32 c] 0
        Captured.body_2.locals) rd rt :: stack) cm m) := by
  rw [show initLocalsLoop Captured.body_2 [u32 a, u32 b, u32 c] 0 _ = [un, iv a, iv b, iv c,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead] from rfl]
  run
  exact ⟨0, wpUntilV2_stop
    ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem final_summary (e : Nat) (od : TerminalOut → Prop) (a b c : BitVec 32) :
    CallSummaryV2 (P e) 2 (fun args _ => args = [u32 a, u32 b, u32 c])
      (fun _ m r m' => r = u32 (jhashFinal a b c) ∧ m' = m) od (fun _ => False) :=
  summary_of rfl (final_run e od a b c)

/-! ## `jhash_3vals_inner`: uses `final_summary` for the call -/

theorem chk3 (x y z : BitVec 32) :
    checkArgsMatchV2 [u32 x, u32 y, u32 z] [uty, uty, uty] = true := by
  change (checkValV2 (u32 x) uty && (checkValV2 (u32 y) uty &&
    (checkValV2 (u32 z) uty && true))) = true
  rw [u_ok, u_ok, u_ok]; rfl

theorem chk4 (w x y z : BitVec 32) :
    checkArgsMatchV2 [u32 w, u32 x, u32 y, u32 z] [uty, uty, uty, uty] = true := by
  change (checkValV2 (u32 w) uty && checkArgsMatchV2 [u32 x, u32 y, u32 z]
    [uty, uty, uty]) = true
  rw [u_ok, chk3]; rfl

theorem inner_run (e : Nat) (od : TerminalOut → Prop) (a b c n : BitVec 32)
    (rd : Option Place) (rt : Option BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m : MemoryState) :
    Go e (AtRet 1 rd rt stack cm m (jhash3Inner a b c n)) od (mkStateV2
      (fr 1 0 0 (initLocalsLoop Captured.body_1 [u32 a, u32 b, u32 c, u32 n] 0
        Captured.body_1.locals) rd rt :: stack) cm m) := by
  rw [show initLocalsLoop Captured.body_1 [u32 a, u32 b, u32 c, u32 n] 0 _ = [un, iv a, iv b, iv c, iv n,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead] from rfl]
  run
  refine go_call (ta := [(uty, u32 (a + n)), (uty, u32 (b + n)), (uty, u32 (c + n))])
    (final_summary e od (a + n) (b + n) (c + n)) rfl rfl rfl rfl rfl rfl rfl rfl
    (evalStepV2_call_ok rfl rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl (fun h => by cases h) rfl (chk3 _ _ _) rfl rfl) ?_
  run
  exact ⟨0, wpUntilV2_stop
    ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem inner_summary (e : Nat) (od : TerminalOut → Prop) (a b c n : BitVec 32) :
    CallSummaryV2 (P e) 1 (fun args _ => args = [u32 a, u32 b, u32 c, u32 n])
      (fun _ m r m' => r = u32 (jhash3Inner a b c n) ∧ m' = m) od (fun _ => False) :=
  summary_of rfl (inner_run e od a b c n)

/-! ## `jhash_2vals`: uses `inner_summary` for the call -/

theorem jhash2_run (e : Nat) (od : TerminalOut → Prop) (a b n : BitVec 32)
    (rd : Option Place) (rt : Option BasicBlockId) (stack : List FrameState)
    (cm : CallerMemory) (m : MemoryState) :
    Go e (AtRet 0 rd rt stack cm m (jhash2 a b n)) od (mkStateV2
      (fr 0 0 0 (initLocalsLoop Captured.body_0 [u32 a, u32 b, u32 n] 0
        Captured.body_0.locals) rd rt :: stack) cm m) := by
  let s := n + 0xdeadbeef#32
  rw [show initLocalsLoop Captured.body_0 [u32 a, u32 b, u32 n] 0 _ = [un, iv a, iv b, iv n,
    .dead, .dead, .dead, .dead, .dead, .dead] from rfl]
  run
  refine go_assign (x := 2#32 <<< 2) rfl rfl rfl rfl rfl rfl rfl rfl ?_
  run
  refine go_call (ta := [(uty, u32 a), (uty, u32 b), (uty, u32 0#32),
      (uty, u32 (s + 2#32 <<< 2))])
    (inner_summary e od a b 0#32 (s + 2#32 <<< 2)) rfl rfl rfl rfl rfl rfl rfl rfl
    (evalStepV2_call_ok rfl rfl rfl rfl rfl (fun _ h => by cases h) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl (fun h => by cases h) rfl (chk4 _ _ _ _) rfl rfl) ?_
  run
  exact ⟨0, wpUntilV2_stop
    ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ## The claim -/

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

theorem verify : Expected.claim := by
  have main0 : ∀ cm a b n, ValidEntryArgsV2 Captured.body_0 ⟨[u32 a, u32 b, u32 n], cm⟩ →
      _ := fun cm a b n hV => entry_of (d := 0) (z := jhash2 a b n) hV
    (initStateV2_ok_of (p := P 0) rfl rfl hV.1 rfl rfl rfl rfl rfl rfl rfl rfl
      hV.2.1 hV.2.2.1 hV.2.2.2.1)
    (fun od => jhash2_run 0 od a b n none none [] cm _)
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, main0⟩
  intro d body hF
  match d with
  | 0 =>
    cases hF
    refine ⟨rfl, rfl, fun ⟨args, cm⟩ hV _ => ?_⟩
    let ⟨a, _, e0, h0⟩ := arg_inv hV.2.1
    let ⟨b, _, e1, h1⟩ := arg_inv h0
    let ⟨n, _, e2, h2⟩ := arg_inv h1
    cases checkArgsMatchV2_nil_iff.mp h2
    subst e2 e1; cases e0
    exact (main0 cm a b n hV).1.1
  | 1 =>
    cases hF
    refine ⟨rfl, rfl, fun ⟨args, cm⟩ hV _ => ?_⟩
    let ⟨a, _, e0, h0⟩ := arg_inv hV.2.1
    let ⟨b, _, e1, h1⟩ := arg_inv h0
    let ⟨c, _, e2, h2⟩ := arg_inv h1
    let ⟨n, _, e3, h3⟩ := arg_inv h2
    cases checkArgsMatchV2_nil_iff.mp h3
    subst e3 e2 e1; cases e0
    exact (entry_of (d := 1) hV
      (initStateV2_ok_of (p := P 1) rfl rfl hV.1 rfl rfl rfl rfl rfl rfl rfl rfl
        hV.2.1 hV.2.2.1 hV.2.2.2.1)
      (fun od => inner_run 1 od a b c n none none [] cm _)).1.1
  | 2 =>
    cases hF
    refine ⟨rfl, rfl, fun ⟨args, cm⟩ hV _ => ?_⟩
    let ⟨a, _, e0, h0⟩ := arg_inv hV.2.1
    let ⟨b, _, e1, h1⟩ := arg_inv h0
    let ⟨c, _, e2, h2⟩ := arg_inv h1
    cases checkArgsMatchV2_nil_iff.mp h2
    subst e2 e1; cases e0
    exact (entry_of (d := 2) hV
      (initStateV2_ok_of (p := P 2) rfl rfl hV.1 rfl rfl rfl rfl rfl rfl rfl rfl
        hV.2.1 hV.2.2.1 hV.2.2.2.1)
      (fun od => final_run 2 od a b c none none [] cm _)).1.1
  | _ + 3 => cases hF

end Proof
