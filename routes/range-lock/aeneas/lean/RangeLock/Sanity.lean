-- The precondition holds for a concrete list, and the theorems give concrete answers.
import RangeLock.Main
open Aeneas Aeneas.Std Result
namespace range_lock

/-- owner 1: read 0..10, write 10..20; owner 2: read 5..6. -/
def exL : List RangeLock :=
  [⟨1#usize, .ReadLock, ⟨0#usize, 10#usize⟩⟩, ⟨1#usize, .WriteLock, ⟨10#usize, 20#usize⟩⟩,
   ⟨2#usize, .ReadLock, ⟨5#usize, 6#usize⟩⟩]
/-- owner 1: write 3..12. -/
def exK : RangeLock := ⟨1#usize, .WriteLock, ⟨3#usize, 12#usize⟩⟩

theorem ex_len : exL.length + 2 ≤ Usize.max := by simp [exL]; scalar_tac

theorem ex_inv : inv exL := by
  constructor
  · simp [exL]
  · intro i j k hij hjk hk he
    simp only [exL, List.length_cons, List.length_nil] at hk
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 := by omega
    simp [exL] at he
  · intro i hi he
    simp only [exL, List.length_cons, List.length_nil] at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp [exL]
    · simp [exL] at he
  · simp [exL]

example : ∃ L', insert_lock_into_list (.from exL (by have := ex_len; omega)) exK = ok L' ∧
    inv L'.val ∧ lockAt L'.val 1#usize 2 = some .ReadLock ∧
    lockAt L'.val 1#usize 3 = some .WriteLock ∧ lockAt L'.val 2#usize 5 = some .ReadLock := by
  obtain ⟨L', e, h1, h2⟩ := insert_correct (.from exL (by have := ex_len; omega)) exK
    (by simpa using ex_inv) (by simp [exK]) (by simp [exK]) (by simpa using ex_len)
  refine ⟨L', e, h1, ?_, ?_, ?_⟩ <;> rw [h2] <;> simp [exK, exL, lockAt, covers]

example : ∃ L', unlock (.from exL (by have := ex_len; omega)) exK = ok L' ∧
    inv L'.val ∧ lockAt L'.val 1#usize 2 = some .ReadLock ∧
    lockAt L'.val 1#usize 11 = none ∧ lockAt L'.val 1#usize 12 = some .WriteLock := by
  obtain ⟨L', e, h1, h2⟩ := unlock_correct (.from exL (by have := ex_len; omega)) exK
    (by simpa using ex_inv) (by simp [exK]) (by simpa using ex_len)
  refine ⟨L', e, h1, ?_, ?_, ?_⟩ <;> rw [h2] <;> simp [exK, exL, lockAt, covers]

end range_lock
