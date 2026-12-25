prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Byte `k` of the slice that starts at `p`, in the caller's memory. -/
noncomputable def byteAt (cm : CallerMemory) (p : PtrVal) (k : Nat) : Option AllocByte :=
  match p.allocId with
  | none => none
  | some aid =>
    match findAllocation aid cm.allocations with
    | none => none
    | some a => Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + k)

def isFree (cm : CallerMemory) (p : PtrVal) (k : Nat) : Prop :=
  ∃ prov, byteAt cm p k = some (.init 0 prov)

def isUsed (cm : CallerMemory) (p : PtrVal) (k : Nat) : Prop :=
  ∃ b prov, byteAt cm p k = some (.init b prov) ∧ b.toNat ≠ 0

/-- `r` is the first index at or after `start` that is free or past the end. -/
def FirstFree (cm : CallerMemory) (p : PtrVal) (len start r : Nat) : Prop :=
  start ≤ r ∧ (∀ k, start ≤ k → k < r → k < len ∧ isUsed cm p k) ∧
    (len ≤ r ∨ isFree cm p r)

/-- For every valid `used` and every `start`, the function terminates, returns
the first free index, and leaves the caller's memory unchanged. -/
def findsFirst (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body =>
    ∀ (cm : CallerMemory) (p : PtrVal) (len : UInt64) (start : BitVec 128),
      let call : Query := ⟨[.slicePtr p len, .scalar ⟨.isize, false, start⟩], cm⟩
      ValidEntryArgsV2 body call →
      SatisfiesPostV2 (entryProgForBody program 0) call (fun out =>
        ∃ r : Nat, r < 2 ^ 64 ∧ FirstFree cm p len.toNat start.toNat r ∧
          out = .returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 r⟩, cm⟩) ∧
      ¬ DivergesV2 (entryProgForBody program 0) call

/-- A safe function: no precondition beyond validity of its arguments. -/
def specs : SpecsV2 := ⟨fun _ _ => True, findsFirst⟩

end Spec
