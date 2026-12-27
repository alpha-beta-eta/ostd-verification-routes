-- Specification: SPEC.md written in Lean (invariant I1-I4 and the lookup function).
import RangeLock.Funs
open Aeneas Aeneas.Std Result
namespace range_lock

/-- `lk` covers offset `x`. -/
def covers (lk : RangeLock) (x : Nat) : Prop :=
  lk.range.start.val ≤ x ∧ x < lk.range.end.val

instance (lk : RangeLock) (x : Nat) : Decidable (covers lk x) := by
  unfold covers; infer_instance

/-- `at(L, o, x)` of SPEC.md: type of the lock of `o` in `L` that covers `x`. -/
def lockAt (L : List RangeLock) (o : RangeLockOwner) (x : Nat) : Option RangeLockType :=
  (L.find? (fun lk => decide (lk.owner = o ∧ covers lk x))).map (·.type_)

/-- `inv(L)` of SPEC.md. -/
structure inv (L : List RangeLock) : Prop where
  /-- I1: every range is non-empty. -/
  i1 : ∀ lk ∈ L, lk.range.start.val < lk.range.end.val
  /-- I2: the locks of one owner are contiguous. -/
  i2 : ∀ i j k, (hij : i < j) → (hjk : j < k) → (hk : k < L.length) →
    L[i].owner = L[k].owner → L[j].owner = L[i].owner
  /-- I3: adjacent locks of one owner are ordered; a gap if the types agree. -/
  i3 : ∀ i, (h : i + 1 < L.length) → L[i].owner = L[i+1].owner →
    L[i].range.end.val ≤ L[i+1].range.start.val ∧
    (L[i].type_ = L[i+1].type_ → L[i].range.end.val < L[i+1].range.start.val)
  /-- I4: no lock has type `Unlock`. -/
  i4 : ∀ lk ∈ L, lk.type_ ≠ RangeLockType.Unlock

end range_lock
