prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- The value `CpuId(id)`. -/
def cpuId (id : BitVec 128) : Val := .tuple [.scalar ⟨.i32, false, id⟩]

/-- The type invariant: the number is less than `NR_CPUS`. -/
def Inv (v : Val) : Prop := ∃ id : BitVec 128, v = cpuId id ∧ id.toNat < 4

/-- `storage_of` (the only unsafe function) requires the invariant of its
second argument. Anneal ignores this precondition on safe functions. -/
def safe (_ : String) (q : Query) : Prop :=
  match q.args with
  | [_, c] => Inv c
  | _ => False

/-- `v` can be obtained by calling a safe constructor of `CpuId` with valid
arguments (`0` is `bsp`, `1` is `from_raw`). The list of constructors is written
by hand: Anneal does not check that these are the only ways to make a value. -/
inductive Obtainable (p : Program) : Val → Prop where
  | bsp {body cm cm' v} :
      Trusted.MirSemantics.getElem? p.bodies 0 = some body →
      ValidEntryArgsV2 body ⟨[], cm⟩ →
      BehaviorV2 (entryProgForBody p 0) ⟨[], cm⟩ (.returned ⟨v, cm'⟩) →
      Obtainable p v
  | from_raw {body raw cm cm' v} :
      Trusted.MirSemantics.getElem? p.bodies 1 = some body →
      ValidEntryArgsV2 body ⟨[raw], cm⟩ →
      BehaviorV2 (entryProgForBody p 1) ⟨[raw], cm⟩
        (.returned ⟨.adtVal 1 (.tuple [v]), cm'⟩) →
      Obtainable p v

/-- The type invariant argument: every value obtainable from the constructors
satisfies the invariant, and `storage_of` is free of UB on every such value and
every valid table. -/
def SoundForClients (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 2 with
  | none => False
  | some body =>
    ∀ v, Obtainable p v → Inv v ∧
      ∀ t cm, ValidEntryArgsV2 body ⟨[t, v], cm⟩ →
        WellFormedV2 (entryProgForBody p 2) ⟨[t, v], cm⟩

/-- The same program with every function declared safe, as in OSTD. -/
noncomputable def declaredSafe (p : Program) : Program :=
  { p with bodies := p.bodies.map fun b => { b with isUnsafe := false } }

/-- With `storage_of` declared safe, a call with valid arguments has UB, so no
specification whatsoever makes the unit verifiable. -/
def UnverifiableIfSafe (p : Program) : Prop :=
  (match Trusted.MirSemantics.getElem? p.bodies 2 with
    | none => False
    | some body => ∃ q, ValidEntryArgsV2 body q ∧
      ReachesResultV2 (entryProgForBody p 2) q (.fault .undefined)) ∧
  ∀ specs, ¬ UnitTheoremV2 ⟨p, specs⟩

def specs : SpecsV2 :=
  ⟨safe, fun p => SoundForClients p ∧ UnverifiableIfSafe (declaredSafe p)⟩

end Spec
