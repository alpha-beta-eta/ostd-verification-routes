prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

abbrev usize : MirTy := .int .isize false
abbrev word (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- In caller memory `cm`, the `usize` at byte offset `k` of `*p` is `n`. -/
def Field (cm : CallerMemory) (p : PtrVal) (k n : Nat) : Prop :=
  n < 2 ^ 64 ∧ ∃ aid, p.allocId = some aid ∧
    loadIndirectV2 (entryMemoryWithCaller cm) usize ⟨aid, p.offsetBytes.toNat + k⟩ =
      .ok (some (word n))

/-- `*p` is `FileRange { start: s, end: e }`. -/
def Range (cm : CallerMemory) (p : PtrVal) (s e : Nat) : Prop :=
  Field cm p 0 s ∧ Field cm p 8 e

/-- The eight little-endian bytes of `n`. -/
noncomputable def wordBytes (n : Nat) : List AllocByte :=
  (encodeUInt .little 8 n).map fun b => .init b none

/-- `cm` with the eight bytes at offset `k` of `*p` set to `n`, and every other
byte of every allocation unchanged. -/
noncomputable def setField (cm : CallerMemory) (p : PtrVal) (k n : Nat) : CallerMemory :=
  match p.allocId with
  | none => cm
  | some aid =>
    match findAllocation aid cm.allocations with
    | none => cm
    | some a =>
      ⟨replaceAllocation
        { a with bytes := a.bytes.take (p.offsetBytes.toNat + k) ++ wordBytes n ++
            a.bytes.drop (p.offsetBytes.toNat + k + 8) } cm.allocations⟩

/-- `Err(())`. -/
abbrev err : Val := .adtVal 1 (.tuple [.unit])

/-- `FileRangeChange` with variant `i`: 0 is `Same`, 1 is `Expanded`. -/
abbrev change (i : Nat) : Val :=
  .enumVal { id := 1640983792, discrWidth := .isize, discrSigned := true
             tagRepr := .scalar .i8 false, discriminants := [0, 1, 2] } i

/-- `Ok(change i)`. -/
abbrev ok (i : Nat) : Val := .adtVal 0 (.tuple [change i])

/-- Only the fields of `*p` that change are written. -/
noncomputable def merged (cm : CallerMemory) (p : PtrVal) (s1 e1 s2 e2 : Nat) :
    CallerMemory :=
  let c := if s2 < s1 then setField cm p 0 s2 else cm
  if e1 < e2 then setField c p 8 e2 else c

/-- The outcome of `merge(p, q)` with `*p = s1..e1` and `*q = s2..e2`. -/
def Post (cm : CallerMemory) (p q : PtrVal) (s1 e1 s2 e2 : Nat)
    (out : TerminalOut) : Prop :=
  ((e1 < s2 ∨ e2 < s1) → out = .returned ⟨err, cm⟩) ∧
  (¬ (e1 < s2 ∨ e2 < s1) → ∃ i cm', out = .returned ⟨ok i, cm'⟩ ∧
    ((s2 < s1 ∨ e1 < e2) → i = 1) ∧ (¬ (s2 < s1 ∨ e1 < e2) → i = 0) ∧
    Range cm' p (min s1 s2) (max e1 e2) ∧ Range cm' q s2 e2 ∧
    cm' = merged cm p s1 e1 s2 e2)

/-- For every valid call: both arguments point to initialized ranges, and the
function terminates without fault or panic, in an outcome that satisfies `Post`. -/
def merges (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body =>
    ∀ call : Query, ValidEntryArgsV2 body call →
      ∃ p q s1 e1 s2 e2, call.args = [.ptr p, .ptr q] ∧
        Range call.callerMem p s1 e1 ∧ Range call.callerMem q s2 e2 ∧
        SatisfiesPostV2 (entryProgForBody program 0) call
          (Post call.callerMem p q s1 e1 s2 e2) ∧
        ¬ DivergesV2 (entryProgForBody program 0) call

/-- A safe function: no precondition beyond validity of its arguments. -/
def specs : SpecsV2 := ⟨fun _ _ => True, merges⟩

end Spec
