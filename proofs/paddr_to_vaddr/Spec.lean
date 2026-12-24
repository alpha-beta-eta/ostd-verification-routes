module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- `LINEAR_MAPPING_BASE_VADDR` on x86-64: 0xffff_8000_0000_0000. -/
def base : Nat := 18446603336221196288

/-- `VMALLOC_BASE_VADDR - LINEAR_MAPPING_BASE_VADDR` = 2^46, the bound in the
original `debug_assert!`. -/
def paddrBound : Nat := 70368744177664

/-- For every physical address below the bound, the function terminates and
returns exactly `pa + base`, without wrapping. -/
noncomputable def addsBase (program : Program) : Prop :=
  ∀ b : BitVec 128, b.toNat < paddrBound →
    let entry := entryProgForBody program 0
    let call : Query := { args := [.scalar ⟨.isize, false, b⟩] }
    SatisfiesPost entry call (fun out =>
      ∃ r : BitVec 128, r.toNat = b.toNat + base ∧
        out = .returned ⟨.scalar ⟨.isize, false, r⟩, ⟨[]⟩⟩) ∧
    ¬ Diverges entry call

noncomputable def specs : Specs := ⟨fun _ _ => True, addsBase⟩

end Spec

end
