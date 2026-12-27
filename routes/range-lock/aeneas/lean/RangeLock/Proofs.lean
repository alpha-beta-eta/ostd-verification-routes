-- Program-level proofs: the extracted functions against the list lemmas of Pure.lean.
import RangeLock.Pure
open Aeneas Aeneas.Std Result ControlFlow WP
namespace range_lock

theorem ok_of_spec {α} {m : Result α} {p : α → Prop} (h : spec m p) : ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | div => simp at h
  | vis e k => simp at h

/-! ### Iterators -/

/-- Iterating from state `st` gives exactly the items `l`. -/
def Yields {I T : Type} (inst : core.iter.traits.iterator.Iterator I T) : I → List T → Prop
  | st, [] => ∃ st', inst.next st = ok (none, st')
  | st, x :: l => ∃ st', inst.next st = ok (some x, st') ∧ Yields inst st' l

theorem yields_slice {T : Type} (s : Slice T) (l : List T) (k : Nat) (h : s.val.drop k = l) :
    Yields (core.iter.traits.iterator.IteratorSliceIter T) ⟨s, k⟩ l := by
  induction l generalizing k with
  | nil =>
    have : ¬ k < s.val.length := by simpa using h
    simp [Yields, core.slice.iter.IteratorSliceIter.next, this]
  | cons x l ih =>
    have hk : k < s.val.length := by
      by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
    rw [List.drop_eq_getElem_cons hk] at h
    injection h with h1 h2
    refine ⟨⟨s, k + 1⟩, ?_, ih (k+1) h2⟩
    simp [core.slice.iter.IteratorSliceIter.next, hk]; exact h1

theorem nth_yields {I T : Type} (inst : core.iter.traits.iterator.Iterator I T) (n : Nat)
    (st : I) (l : List T) (h : Yields inst st l) :
    match l.drop n with
    | [] => ∃ st', core.iter.traits.iterator.Iterator.nth_model inst st n = ok (none, st')
    | x :: l' => ∃ st', core.iter.traits.iterator.Iterator.nth_model inst st n = ok (some x, st') ∧
        Yields inst st' l' := by
  induction n generalizing st l with
  | zero => cases l <;> simpa [Yields, core.iter.traits.iterator.Iterator.nth_model] using h
  | succ n ih =>
    cases l with
    | nil =>
      obtain ⟨st', h⟩ := h
      simp [core.iter.traits.iterator.Iterator.nth_model, h]
    | cons x l =>
      obtain ⟨st', h, h'⟩ := h
      simpa [core.iter.traits.iterator.Iterator.nth_model, h] using ih st' l h'

theorem yields_skip0 {I T : Type} (inst : core.iter.traits.iterator.Iterator I T)
    (l : List T) (st : I) (h : Yields inst st l) :
    Yields (core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator inst)
      ⟨st, 0#usize⟩ l := by
  induction l generalizing st with
  | nil =>
    obtain ⟨st', h⟩ := h
    simp [Yields, core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next,
      core.iter.traits.iterator.Iterator.nth_model, h]
  | cons x l ih =>
    obtain ⟨st', h, h'⟩ := h
    refine ⟨⟨st', 0#usize⟩, ?_, ih st' h'⟩
    simp [core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next,
      core.iter.traits.iterator.Iterator.nth_model, h]

theorem yields_skip {I T : Type} (inst : core.iter.traits.iterator.Iterator I T)
    (l : List T) (st : I) (n : Std.Usize) (h : Yields inst st l) :
    Yields (core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator inst)
      ⟨st, n⟩ (l.drop n.val) := by
  have := nth_yields inst n.val st l h
  rcases hd : l.drop n.val with _ | ⟨x, l'⟩
  · rw [hd] at this
    obtain ⟨st', h⟩ := this
    simp [Yields, core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next, h]
  · rw [hd] at this
    obtain ⟨st', h, h'⟩ := this
    refine ⟨⟨st', 0#usize⟩, ?_, yields_skip0 inst l' st' h'⟩
    simp [core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next, h]

/-- What `position(|lk| lk.owner() == o)` returns on the items `l`. -/
def Pos (l : List RangeLock) (o : RangeLockOwner) : Option Std.Usize → Prop
  | none => ∀ x ∈ l, x.owner ≠ o
  | some i => ∃ A n B, l = A ++ n :: B ∧ A.length = i.val ∧ n.owner = o ∧ ∀ x ∈ A, x.owner ≠ o

theorem position_ok {I : Type} (inst : core.iter.traits.iterator.Iterator I RangeLock)
    (f : core.ops.function.FnMut RangeLock RangeLock Bool) (c : RangeLock)
    (hf : ∀ x, f.call_mut c x = ok (decide (x.owner = c.owner), c))
    (l : List RangeLock) (st : I) (h : Yields inst st l) (hl : l.length ≤ Usize.max) :
    ∃ r st', core.iter.traits.iterator.Iterator.position.default inst f st c = ok (r, st') ∧
      Pos l c.owner r := by
  have key : ∀ (l : List RangeLock) (st : I) (i : Std.Usize) (D : List RangeLock),
      Yields inst st l → D.length = i.val → (∀ x ∈ D, x.owner ≠ c.owner) →
      (D ++ l).length ≤ Usize.max →
      ∃ r st', loop (positionBody inst f) (st, c, i) = ok (r, st') ∧
        Pos (D ++ l) c.owner r := by
    intro l
    induction l with
    | nil =>
      intro st i D ⟨st', h⟩ hD hn _
      unfold loop
      refine ⟨none, st', by simp [positionBody, h], by simpa [Pos] using hn⟩
    | cons x l ih =>
      intro st i D ⟨st', h, h'⟩ hD hn hlen
      unfold loop
      by_cases hx : x.owner = c.owner
      · refine ⟨some i, st', by simp [positionBody, h, hf, hx], D, x, l, rfl, hD, hx, hn⟩
      · simp only [List.length_append, List.length_cons] at hlen
        obtain ⟨i1, e1, e2⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        obtain ⟨r, st'', e, hp⟩ := ih st' i1 (D ++ [x]) h' (by simp; scalar_tac) (by grind)
          (by simp; omega)
        refine ⟨r, st'', ?_, by simpa using hp⟩
        rw [← e]
        simp [positionBody, h, hf, hx, e1]
  simpa [core.iter.traits.iterator.Iterator.position.default] using
    key l st 0#usize [] h (by simp) (by simp) (by simpa using hl)

/-! ### Slice and vector steps -/

section
variable {α : Type}

theorem vec_index_mut {v : alloc.vec.Vec α} {i : Std.Usize} {Q S : List α} {c : α}
    (h : v.val = Q ++ c :: S) (hi : i.val = Q.length) :
    ∃ back, alloc.vec.Vec.index_mut_usize v i = ok (c, back) ∧
      ∀ c', (back c').val = Q ++ c' :: S := by
  obtain ⟨⟨x, b⟩, e, h1, h2⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec v i
    (by simp [h, hi]))
  refine ⟨b, ?_, ?_⟩
  · rw [e, h1]; simp [h, hi]
  · intro c'; subst h2; simp [h, hi]

theorem insertIdx_len (Q S : List α) (c : α) :
    (Q ++ S).insertIdx Q.length c = Q ++ c :: S := by
  induction Q <;> simp_all

theorem vec_insert {v : alloc.vec.Vec α} {i : Std.Usize} {Q S : List α} (c : α)
    (h : v.val = Q ++ S) (hi : i.val = Q.length) (hc : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.insert v i c = ok v' ∧ v'.val = Q ++ c :: S := by
  obtain ⟨v', e, h1⟩ := ok_of_spec (alloc.vec.Vec.insert_spec v i c (by simp [h, hi]) hc)
  exact ⟨v', e, by rw [h1, h, hi]; exact insertIdx_len Q S c⟩

theorem vec_remove {v : alloc.vec.Vec α} {i : Std.Usize} {Q S : List α} {c : α}
    (h : v.val = Q ++ c :: S) (hi : i.val = Q.length) :
    ∃ v', alloc.vec.Vec.remove alloc.alloc.Global v i = ok (c, v') ∧ v'.val = Q ++ S := by
  have hb : i.val < v.val.length := by simp [h, hi]
  refine ⟨_, by simp only [alloc.vec.Vec.remove, hb, ↓reduceDIte]; simp [h, hi]; rfl, ?_⟩
  simp [List.eraseIdx_append_of_length_le]

theorem slice_swap {s : Slice α} {p n : Std.Usize} {Q S : List α} {c m : α}
    (h : s.val = Q ++ c :: m :: S) (hp : p.val = Q.length) (hn : n.val = Q.length + 1) :
    ∃ s', core.slice.Slice.swap s p n = ok s' ∧ s'.val = Q ++ m :: c :: S := by
  obtain ⟨a, e1, h1⟩ := ok_of_spec (Slice.index_usize_spec s p (by simp [h, hp]))
  obtain ⟨b, e2, h2⟩ := ok_of_spec (Slice.index_usize_spec s n (by simp [h, hn]))
  obtain ⟨s1, e3, h3⟩ := ok_of_spec (Slice.update_spec s p b (by simp [h, hp]))
  obtain ⟨s2, e4, h4⟩ := ok_of_spec (Slice.update_spec s1 n a (by simp [h3, h, hn]))
  refine ⟨s2, by simp [core.slice.Slice.swap, e1, e2, e3, e4], ?_⟩
  subst h4 h3 h2 h1
  simp [h, hp, hn]

/-- `split_at_mut(next)`, `left[pre]`, `right[0]` and writing both back. -/
theorem split_pair {s : Slice α} {p n : Std.Usize} {Q S : List α} {c m : α}
    (h : s.val = Q ++ c :: m :: S) (hp : p.val = Q.length) (hn : n.val = Q.length + 1) :
    ∃ l r back, core.slice.Slice.split_at_mut s n = ok ((l, r), back) ∧
      Slice.index_mut_usize l p = ok (c, Slice.set l p) ∧
      Slice.index_mut_usize r 0#usize = ok (m, Slice.set r 0#usize) ∧
      ∀ c' m', (back (Slice.set l p c', Slice.set r 0#usize m')).val = Q ++ c' :: m' :: S := by
  obtain ⟨⟨⟨l, r⟩, back⟩, e, h1, h2, h3, h4, h5⟩ :=
    ok_of_spec (core.slice.Slice.split_at_mut.spec s n (by simp [h, hn]))
  have hl : l.val = Q ++ [c] := by
    replace h3 : l.val = s.val.take n.val := h3; rw [h3, h, hn]; simp [List.take_append]
  have hr : r.val = m :: S := by
    replace h4 : r.val = s.val.drop n.val := h4; rw [h4, h, hn]; simp [List.drop_append]
  obtain ⟨⟨x, b⟩, e1, g1, g2⟩ := ok_of_spec (Slice.index_mut_usize_spec l p (by simp [hl, hp]))
  obtain ⟨⟨y, b'⟩, e2, g3, g4⟩ := ok_of_spec (Slice.index_mut_usize_spec r 0#usize (by simp [hr]))
  refine ⟨l, r, back, e, ?_, ?_, ?_⟩
  · rw [e1, g1, g2]; simp [hl, hp]
  · rw [e2, g3, g4]; simp [hr]
  · intro c' m'
    have := (h5 (Slice.set l p c') (Slice.set r 0#usize m') (by simpa using h1)
      (by simpa using h2)).1
    rw [this]; simp [hl, hr, hp]

end

/-! ### Operations on one lock -/

theorem owner_ne (a b : RangeLockOwner) : core.cmp.PartialEq.ne.trait_default
    RangeLockOwner.Insts.CoreCmpPartialEqRangeLockOwner a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, RangeLockOwner.Insts.CoreCmpPartialEqRangeLockOwner.eq]
  exact UScalar.eq_equiv a b

theorem type_eq {a b : RangeLockType} (h : a = b) :
    RangeLockType.Insts.CoreCmpPartialEqRangeLockType.eq a b = ok true := by
  subst h; simp [RangeLockType.Insts.CoreCmpPartialEqRangeLockType.eq]

theorem type_ne {a b : RangeLockType} (h : a ≠ b) :
    RangeLockType.Insts.CoreCmpPartialEqRangeLockType.eq a b = ok false := by
  cases a <;> cases b <;> first
    | exact absurd rfl h
    | simp [RangeLockType.Insts.CoreCmpPartialEqRangeLockType.eq, RangeLockType.read_discriminant]

theorem clone_ok (l : RangeLock) : RangeLock.Insts.CoreCloneClone.clone l = ok l := by
  simp [RangeLock.Insts.CoreCloneClone.clone, RangeLockOwner.Insts.CoreCloneClone.clone,
    RangeLockType.Insts.CoreCloneClone.clone, FileRange.Insts.CoreCloneClone.clone]

theorem set_start_ok (n : RangeLock) (a : Std.Usize) (h : a.val < n.e) :
    ∃ n', RangeLock.set_start n a = ok n' ∧ n'.owner = n.owner ∧ n'.type_ = n.type_ ∧
      n'.s = a.val ∧ n'.e = n.e := by
  have h' : ¬ n.range.end.val ≤ a.val := by simpa [RangeLock.e] using h
  simp only [RangeLock.set_start, FileRange.set_start, RangeLock.s, RangeLock.e]
  split_ifs <;> simp_all [core.result.Result.expect] 
  omega

theorem set_end_ok (n : RangeLock) (a : Std.Usize) (h : n.s < a.val) :
    ∃ n', RangeLock.set_end n a = ok n' ∧ n'.owner = n.owner ∧ n'.type_ = n.type_ ∧
      n'.s = n.s ∧ n'.e = a.val := by
  have h' : ¬ a.val ≤ n.range.start.val := by simpa [RangeLock.s] using h
  simp only [RangeLock.set_end, FileRange.set_end, RangeLock.s, RangeLock.e]
  split_ifs <;> simp_all [core.result.Result.expect] 
  omega

theorem merge_ok (n c : RangeLock) (h1 : ¬ n.e < c.s) (h2 : ¬ c.e < n.s) :
    ∃ n', RangeLock.merge_with n c = ok n' ∧ n'.owner = n.owner ∧ n'.type_ = n.type_ ∧
      n'.s = min n.s c.s ∧ n'.e = max n.e c.e := by
  simp only [RangeLock.s, RangeLock.e] at *
  simp only [RangeLock.merge_with, FileRange.merge, RangeLock.impl.range, bind_ok]
  split_ifs <;> simp_all [core.result.Result.expect] <;> scalar_tac

/-- Value of `overlap_with`. -/
def ovl (a b : RangeLock) : Option OverlapWith :=
  if b.e ≤ a.s ∨ a.e ≤ b.s then none
  else if a.s ≤ b.s then (if a.e < b.e then some .ToLeft else some .Includes)
  else if a.e < b.e then some .InMiddle else some .ToRight

theorem overlap_ok (a b : RangeLock) : RangeLock.overlap_with a b = ok (ovl a b) := by
  have h1 : a.s = a.range.start.val := rfl
  have h2 : a.e = a.range.end.val := rfl
  have h3 : b.s = b.range.start.val := rfl
  have h4 : b.e = b.range.end.val := rfl
  simp only [RangeLock.overlap_with, FileRange.overlap_with, RangeLock.impl.range, ovl, bind_ok]
  split_ifs <;> first | rfl | (exfalso; scalar_tac)

end range_lock
