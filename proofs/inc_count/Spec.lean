prelude
import Init.Data.List.Basic
import Trusted.MirSemantics
import Trusted.Concurrency

namespace Spec

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency

/-- The 8 bytes of the counter are initialized in the caller's memory. The
semantics does not derive this from the validity of `&AtomicU64`. -/
def Initialized (cm : CallerMemory) (p : PtrVal) : Prop :=
  ∃ aid a raw, p.allocId = some aid ∧ findAllocation aid cm.allocations = some a ∧
    initBytes? ((a.bytes.drop p.offsetBytes.toNat).take 8) = some raw

/-- Any number `n ≥ 1` of threads call `inc_count` on one shared counter. The
claim is fault freedom only: it has no place for "the counter grew by `n`". -/
def specs : ConcurrentClientSpec where
  minThreads := 1
  harness := fun n _ =>
    { threadEntry := fun _ => 0
      pre := fun cm argss =>
        ∃ p : PtrVal, argss = List.replicate n [.ptr p] ∧ Initialized cm p }
  gaps := [.unbridgedSemantics "concurrent_mir_v2"]

end Spec
