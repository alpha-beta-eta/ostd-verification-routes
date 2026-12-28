prelude
import Init.Data.List.Basic
import Trusted.MirSemantics
import Trusted.Concurrency

namespace Spec

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency

/-- The caller's memory at `p` holds an unlocked `SpinLock<u64>` in writable
memory: the flag at offset 0 is `false` and the data at offset 8 is
initialized. The semantics does not derive this from the validity of
`&SpinLock<u64>`. -/
def Unlocked (cm : CallerMemory) (p : PtrVal) : Prop :=
  ∃ aid a raw, p.allocId = some aid ∧ findAllocation aid cm.allocations = some a ∧
    a.mutability = .mut ∧ (a.bytes.drop p.offsetBytes.toNat).take 1 = [.init 0] ∧
    initBytes? ((a.bytes.drop (p.offsetBytes.toNat + 8)).take 8) = some raw

/-- Any number `n ≥ 1` of threads call `bump` on one shared lock. The claim is
fault freedom only; it has no place for the final value of the counter. -/
def specs : ConcurrentClientSpec where
  minThreads := 1
  harness := fun n _ =>
    { threadEntry := fun _ => 0
      pre := fun cm argss =>
        ∃ p : PtrVal, argss = List.replicate n [.ptr p] ∧ Unlocked cm p }
  gaps := [.unbridgedSemantics "concurrent_mir_v2"]

end Spec
