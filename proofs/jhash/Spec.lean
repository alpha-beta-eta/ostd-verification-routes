prelude
import Init.Data.BitVec.Basic
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- `jhash_final`: `+`, `-`, `^^^` are the wrapping operations on 32 bits. -/
def jhashFinal (a b c : BitVec 32) : BitVec 32 :=
  let c := (c ^^^ b) - b.rotateLeft 14
  let a := (a ^^^ c) - c.rotateLeft 11
  let b := (b ^^^ a) - a.rotateLeft 25
  let c := (c ^^^ b) - b.rotateLeft 16
  let a := (a ^^^ c) - c.rotateLeft 4
  let b := (b ^^^ a) - a.rotateLeft 14
  (c ^^^ b) - b.rotateLeft 24

/-- `jhash_3vals_inner`. -/
def jhash3Inner (a b c initval : BitVec 32) : BitVec 32 :=
  jhashFinal (a + initval) (b + initval) (c + initval)

/-- `jhash_2vals`; `0xdeadbeef` is `JHASH_INITVAL`. -/
def jhash2 (a b initval : BitVec 32) : BitVec 32 :=
  jhash3Inner a b 0#32 (initval + 0xdeadbeef#32 + 2#32 <<< 2)

/-- The `u32` value `x`. -/
def u32 (x : BitVec 32) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 x.toNat⟩

/-- For all `a`, `b`, `initval`, `jhash_2vals` terminates, returns `jhash2`,
and leaves the caller's memory unchanged. -/
def correct (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body =>
    ∀ (cm : CallerMemory) (a b initval : BitVec 32),
      let call : Query := ⟨[u32 a, u32 b, u32 initval], cm⟩
      ValidEntryArgsV2 body call →
      SatisfiesPostV2 (entryProgForBody program 0) call (fun out =>
        out = .returned ⟨u32 (jhash2 a b initval), cm⟩) ∧
      ¬ DivergesV2 (entryProgForBody program 0) call

/-- Safe functions: no precondition beyond validity of the arguments. -/
def specs : SpecsV2 := ⟨fun _ _ => True, correct⟩

end Spec
