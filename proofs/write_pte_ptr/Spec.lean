prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Byte offset of entry `idx` in the allocation that `p` points into. -/
def off (p : PtrVal) (idx : BitVec 128) : Nat := p.offsetBytes.toNat + idx.toNat * 8

/-- `a` is a live, mutable table in which entry `idx` is in bounds and aligned. -/
def Writable (cm : CallerMemory) (p : PtrVal) (idx : BitVec 128)
    (aid : AllocId) (a : Allocation) : Prop :=
  p.allocId = some aid ∧ findAllocation aid cm.allocations = some a ∧
    a.live = true ∧ a.mutability = .mut ∧
    off p idx + 8 ≤ a.bytes.length ∧ isAligned a (off p idx) 3 = true

/-- The caller's side of the `# Safety` contract. -/
def safe (_ : String) (q : Query) : Prop :=
  match q.args with
  | [.ptr p, .scalar idx, .scalar _] => ∃ aid a, Writable q.callerMem p idx.bits aid a
  | _ => False

/-- The eight little-endian bytes of an entry. -/
noncomputable def entryBytes (pte : BitVec 128) : List AllocByte :=
  (encodeUInt .little 8 pte.toNat).map fun b => .init b none

/-- `cm` with entry `idx` of `a` overwritten and every other byte unchanged. -/
noncomputable def written (cm : CallerMemory) (a : Allocation) (o : Nat)
    (pte : BitVec 128) : CallerMemory :=
  ⟨replaceAllocation
    { a with bytes := a.bytes.take o ++ entryBytes pte ++ a.bytes.drop (o + 8) }
    cm.allocations⟩

/-- Every execution returns, with exactly entry `idx` overwritten. -/
noncomputable def writesEntry (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body =>
    ∀ (cm : CallerMemory) (p : PtrVal) (idx pte : BitVec 128) (aid : AllocId)
        (a : Allocation),
      let call : Query := ⟨[.ptr p, .scalar ⟨.isize, false, idx⟩,
        .scalar ⟨.isize, false, pte⟩], cm⟩
      ValidEntryArgsV2 body call → Writable cm p idx aid a →
      SatisfiesPostV2 (entryProgForBody program 0) call (fun out =>
        out = .returned ⟨.unit, written cm a (off p idx) pte⟩) ∧
      ¬ DivergesV2 (entryProgForBody program 0) call

noncomputable def specs : SpecsV2 := ⟨safe, writesEntry⟩

end Spec
