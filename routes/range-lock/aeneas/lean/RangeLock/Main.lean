-- The two loops and the top-level theorems P1-P3.
import RangeLock.Proofs
open Aeneas Aeneas.Std Result ControlFlow WP
namespace range_lock

/-! ### `insert_lock_into_list` -/

/-- Loop state: the list is `A ++ (P ++ cur :: R) ++ B`, `pre` points at `cur`. -/
def LoopI (o : RangeLockOwner) (G0 : List RangeLock) (lk : RangeLock) (A B : List RangeLock)
    (st : alloc.vec.Vec RangeLock × Std.Usize × Std.Usize) : Prop :=
  ∃ P cur R, st.1.val = A ++ (P ++ cur :: R) ++ B ∧ st.2.1.val = A.length + P.length ∧
    st.2.2.val = st.2.1.val + 1 ∧ InsI o G0 lk P cur R ∧ st.1.val.length < Usize.max

def DoneI (o : RangeLockOwner) (G0 : List RangeLock) (lk : RangeLock) (A B : List RangeLock)
    (l : alloc.vec.Vec RangeLock) : Prop :=
  ∃ G', l.val = A ++ G' ++ B ∧ Fin o G0 lk G'

theorem ins_body {o G0 lk A B} (hB : ∀ l ∈ B, l.owner ≠ o)
    (list : alloc.vec.Vec RangeLock) (pre next : Std.Usize)
    (h : LoopI o G0 lk A B (list, pre, next)) :
    ∃ r, insert_lock_into_list_loop.body list pre next = ok r ∧
      match r with
      | .done l => DoneI o G0 lk A B l
      | .cont st => LoopI o G0 lk A B st ∧
          st.1.val.length - st.2.1.val < list.val.length - pre.val := by
  obtain ⟨P, cur, R, hl, hp, hn, hI, hcap⟩ := h
  simp only at hl hp hn hcap
  unfold insert_lock_into_list_loop.body
  rcases hS : R ++ B with _ | ⟨n, S⟩
  · -- `cur` is the last lock of the list
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hS
    have : next.val ≥ list.val.length := by rw [hl]; simp; omega
    refine ⟨.done list, by simp [this], _, hl, hI.stop (by simp)⟩
  have hl' : list.val = (A ++ P) ++ cur :: n :: S := by rw [hl, ← hS]; simp
  have hlt : ¬ list.val.length ≤ next.val := by rw [hl']; simp; omega
  obtain ⟨l, r, back, e1, e2, e3, e4⟩ := split_pair (s := list.slice) (p := pre) (n := next)
    (Q := A ++ P) (S := S) (c := cur) (m := n) hl' (by simp [hp]) (by simp [hn, hp])
  -- writing back `c` and `m`, then swapping / removing
  have wb : ∀ c m, (alloc.vec.Vec.mk (back (Slice.set l pre c, Slice.set r 0#usize m))).val =
      (A ++ P) ++ c :: m :: S := e4
  have wsw : ∀ c m, ∃ s', core.slice.Slice.swap
      (back (Slice.set l pre c, Slice.set r 0#usize m)) pre next = ok s' ∧
      (alloc.vec.Vec.mk s').val = (A ++ P) ++ m :: c :: S := fun c m =>
    slice_swap (e4 c m) (by simp [hp]) (by simp [hn, hp])
  have hlen : list.val.length = A.length + P.length + S.length + 2 := by rw [hl']; simp; omega
  obtain ⟨p1, ep, hp1⟩ := ok_of_spec (Usize.add_spec (x := pre) (y := 1#usize) (by scalar_tac))
  obtain ⟨n1, en, hn1⟩ := ok_of_spec (Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac))
  have hp1 : p1.val = pre.val + 1 := by simpa using hp1
  have hn1 : n1.val = next.val + 1 := by simpa using hn1
  simp [hlt, lift, alloc.vec.Vec.deref_mut, e1, e2, e3, RangeLock.impl.owner, owner_ne,
    RangeLock.impl.type_, RangeLock.start, RangeLock.end, RangeLock.impl.range,
    FileRange.impl.start, FileRange.impl.end]
  by_cases hno : n.owner = o
  swap
  · -- the next lock has another owner: `R = []`
    have hR : R = [] := by
      rcases R with _ | ⟨a, R⟩
      · rfl
      · simp only [List.cons_append, List.cons.injEq] at hS
        exact absurd (hS.1 ▸ hI.grp.own a (by simp)) hno
    subst hR
    have hne : ¬ n.owner.val = cur.owner.val := by
      rw [← UScalar.eq_equiv, hI.own]; exact hno
    refine ⟨.done _, by simp [hne]; rfl, P ++ [cur], ?_, hI.stop (by simp)⟩
    rw [wb]; simp only [List.nil_append] at hS; simp [hS]
  -- the next lock belongs to the group: `R = n :: R'`
  obtain ⟨R', rfl, rfl⟩ : ∃ R', R = n :: R' ∧ S = R' ++ B := by
    rcases R with _ | ⟨a, R'⟩
    · simp only [List.nil_append] at hS
      exact absurd hno (hB n (by rw [hS]; simp))
    · simp only [List.cons_append, List.cons.injEq] at hS
      exact ⟨R', by rw [hS.1], hS.2.symm⟩
  simp only [List.length_append] at hlen
  have heq : n.owner.val = cur.owner.val := by rw [← UScalar.eq_equiv, hI.own]; exact hno
  obtain ⟨_, _, _, nw, _, _, _⟩ := hI.grp.split
  have cw := hI.wf
  obtain ⟨nw, -⟩ := nw
  obtain ⟨cw, -⟩ := cw
  have cs : cur.range.start.val = cur.s := rfl
  have ce : cur.range.end.val = cur.e := rfl
  have ns : n.range.start.val = n.s := rfl
  have ne : n.range.end.val = n.e := rfl
  -- the state after `swap; pre += 1; next += 1`
  have pass : ∀ m s', (alloc.vec.Vec.mk s').val = (A ++ P) ++ m :: cur :: (R' ++ B) →
      InsI o G0 lk (P ++ [m]) cur R' →
      LoopI o G0 lk A B (alloc.vec.Vec.mk s', p1, n1) ∧
        (alloc.vec.Vec.mk s').val.length - p1.val < list.val.length - pre.val := by
    intro m s' h h'
    refine ⟨⟨P ++ [m], cur, R', ?_, ?_, ?_, h', ?_⟩, ?_⟩ <;> simp only [h, hlen, hp1, hn1] <;>
      simp <;> omega
  by_cases ht : n.type_ = cur.type_
  · -- same type
    simp only [heq, type_eq ht, ↓reduceIte, bind_ok, cs, ce, ns, ne]
    by_cases c1 : cur.e < n.s
    · refine ⟨.done _, by simp [c1]; rfl, P ++ cur :: n :: R', ?_, hI.stopBefore ⟨by omega, fun _ => c1⟩⟩
      rw [wb]; simp
    by_cases c2 : n.e < cur.s
    · obtain ⟨s', e5, e6⟩ := wsw cur n
      exact ⟨.cont _, by simp [c1, c2, e5, ep, en],
        pass n s' e6 (hI.pass ⟨by omega, fun _ => c2⟩)⟩
    · obtain ⟨n', e5, g1, g2, g3, g4⟩ := merge_ok n cur c2 c1
      obtain ⟨v', e6, e7⟩ := vec_remove (wb cur n') (i := pre) (by simp [hp])
      refine ⟨.cont (v', pre, next), by simp [c1, c2, e5, e6],
        ⟨P, n', R', ?_, hp, hn, hI.merge ht c1 c2 g1 g2 g3 g4, ?_⟩, ?_⟩ <;> simp only [e7]
      · simp
      · simp; omega
      · simp; omega
  · -- different types
    simp only [heq, type_ne ht, ↓reduceIte, bind_ok, cs, ce, ns, ne, Bool.false_eq_true]
    by_cases c1 : cur.e ≤ n.s
    · refine ⟨.done _, by simp [c1]; rfl, P ++ cur :: n :: R', ?_,
        hI.stopBefore ⟨c1, fun h => absurd h.symm ht⟩⟩
      rw [wb]; simp
    by_cases c2 : n.e ≤ cur.s
    · obtain ⟨s', e5, e6⟩ := wsw cur n
      exact ⟨.cont _, by simp [c1, c2, e5, ep, en],
        pass n s' e6 (hI.pass ⟨c2, fun h => absurd h ht⟩)⟩
    simp only [c1, c2, ↓reduceIte, overlap_ok, bind_ok, ovl, or_self, clone_ok]
    by_cases c3 : cur.s ≤ n.s
    · by_cases c4 : cur.e < n.e
      · -- ToLeft
        obtain ⟨n', e5, g1, g2, g3, g4⟩ := set_start_ok n cur.range.end c4
        refine ⟨.done _, by simp [c3, c4, core.option.Option.unwrap, e5]; rfl, P ++ cur :: n' :: R', ?_,
          hI.toLeft ht c3 c4 (by omega) g1 g2 g3 g4⟩
        rw [wb]; simp
      · -- Includes
        obtain ⟨v', e6, e7⟩ := vec_remove (Q := A ++ P ++ [cur]) (S := R' ++ B) (c := n)
          (v := alloc.vec.Vec.mk (back (Slice.set l pre cur, Slice.set r 0#usize n)))
          (i := next) (by rw [wb]; simp) (by simp [hn, hp]; omega)
        refine ⟨.cont (v', pre, next), by simp [c3, c4, core.option.Option.unwrap, e6],
          ⟨P, cur, R', ?_, hp, hn, hI.includes c3 (by omega), ?_⟩, ?_⟩ <;> simp only [e7]
        · simp
        · simp; omega
        · simp; omega
    · by_cases c4 : cur.e < n.e
      · -- InMiddle
        obtain ⟨n2, e5, g1, g2, g3, g4⟩ := set_start_ok n cur.range.end c4
        obtain ⟨n', e6, k1, k2, k3, k4⟩ := set_end_ok n cur.range.start (by omega)
        obtain ⟨s', e7, e8⟩ := wsw cur n'
        obtain ⟨v', e9, e10⟩ := vec_insert (v := alloc.vec.Vec.mk s') (Q := A ++ P ++ [n', cur])
          (S := R' ++ B) (i := n1) n2 (by rw [e8]; simp) (by simp [hn1, hn, hp]; omega)
          (by rw [e8]; simp; omega)
        refine ⟨.done v', by simp [c3, c4, core.option.Option.unwrap, e5, e6, e7, en, e9],
          P ++ n' :: cur :: n2 :: R', by rw [e10]; simp,
          hI.inMiddle ht (by omega) c4 k1 k2 k3 k4 g1 g2 g3 g4⟩
      · -- ToRight
        obtain ⟨n', e6, k1, k2, k3, k4⟩ := set_end_ok n cur.range.start (by omega)
        obtain ⟨s', e7, e8⟩ := wsw cur n'
        exact ⟨.cont _, by simp [c3, c4, core.option.Option.unwrap, e6, e7, ep, en],
          pass n' s' e8 (hI.toRight ht (by omega) (by omega) (by omega) k1 k2 k3 k4)⟩

theorem ins_loop {o G0 lk A B} (hB : ∀ l ∈ B, l.owner ≠ o)
    (list : alloc.vec.Vec RangeLock) (pre next : Std.Usize)
    (h : LoopI o G0 lk A B (list, pre, next)) :
    ∃ l, insert_lock_into_list_loop list pre next = ok l ∧ DoneI o G0 lk A B l := by
  apply ok_of_spec
  unfold insert_lock_into_list_loop
  apply loop.spec_decr_nat (fun st => st.1.val.length - st.2.1.val) (LoopI o G0 lk A B)
  · rintro ⟨l, p, n⟩ hx
    obtain ⟨r, e, hr⟩ := ins_body hB l p n hx
    simp only [e, spec_ok]
    cases r <;> exact hr
  · exact h

theorem owner_eq (a b : RangeLockOwner) :
    RangeLockOwner.Insts.CoreCmpPartialEqRangeLockOwner.eq a b = ok (decide (a = b)) := rfl

/-- The first lock of `o` in `A ++ R ++ B` is the head of `R`. -/
theorem first_unique {o : RangeLockOwner} {A R B A2 B2 : List RangeLock} {n : RangeLock}
    (h : A ++ (R ++ B) = A2 ++ n :: B2) (hA : ∀ l ∈ A, l.owner ≠ o) (hR : ∀ l ∈ R, l.owner = o)
    (hB : ∀ l ∈ B, l.owner ≠ o) (hA2 : ∀ l ∈ A2, l.owner ≠ o) (hn : n.owner = o) :
    A = A2 ∧ ∃ R', R = n :: R' ∧ B2 = R' ++ B := by
  induction A generalizing A2 with
  | nil =>
    simp only [List.nil_append] at h
    rcases R with _ | ⟨r, R'⟩
    · simp only [List.nil_append] at h
      exact absurd hn (hB n (by rw [h]; simp))
    · rcases A2 with _ | ⟨a, A2⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact ⟨rfl, R', by rw [h.1], h.2.symm⟩
      · simp only [List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hR r (by simp)) (hA2 a (by simp))
  | cons a A ih =>
    rcases A2 with _ | ⟨b, A2⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ hn) (hA a (by simp))
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := ih h.2 (fun l hl => hA l (by simp [hl])) (fun l hl => hA2 l (by simp [hl]))
      exact ⟨by rw [h.1, h1], h2⟩

/-- P1-P3 for `insert_lock_into_list`: it returns (no panic, no overflow, it
    terminates), keeps `inv`, and writes `lock.type_` over its range. -/
theorem insert_correct (L : alloc.vec.Vec RangeLock) (lock : RangeLock)
    (hinv : inv L.val) (hrange : lock.range.start.val < lock.range.end.val)
    (htype : lock.type_ ≠ RangeLockType.Unlock) (hcap : L.val.length + 2 ≤ Usize.max) :
    ∃ L', insert_lock_into_list L lock = ok L' ∧ inv L'.val ∧
      ∀ o x, lockAt L'.val o x =
        if o = lock.owner ∧ covers lock x then some lock.type_ else lockAt L.val o x := by
  obtain ⟨A, G, B, hL, hA, hB, hG, hne⟩ := hinv.block lock.owner
  obtain ⟨r, st', e, hp⟩ := position_ok (core.iter.traits.iterator.IteratorSliceIter RangeLock)
    insert_lock_into_list.closure.Insts.CoreOpsFunctionFnMutTupleShared2RangeLockBool lock
    (fun x => by simp only [insert_lock_into_list.closure.Insts.CoreOpsFunctionFnMutTupleShared2RangeLockBool.call_mut,
      RangeLock.impl.owner, bind_ok, owner_eq])
    L.val ⟨alloc.vec.Vec.deref L, 0⟩ (yields_slice _ _ 0 (by simp [alloc.vec.Vec.deref])) (by omega)
  rw [hL] at hinv
  have fin : ∀ L' : alloc.vec.Vec RangeLock, DoneI lock.owner G lock A B L' →
      inv L'.val ∧ ∀ o x, lockAt L'.val o x =
        if o = lock.owner ∧ covers lock x then some lock.type_ else lockAt L.val o x := by
    rintro L' ⟨G', h1, h2⟩
    rw [h1, hL]
    exact insert_done hinv hA hB hG hne h2
  have hI := InsI.init hG ⟨hrange, htype⟩
  simp only [insert_lock_into_list, core.slice.Slice.iter,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position, e, bind_ok,
    clone_ok]
  rcases r with _ | i
  · -- no lock of this owner: push
    have hG0 : G = [] := by
      rcases G with _ | ⟨g, G⟩
      · rfl
      · exact absurd (hG.own g (by simp)) (hp g (by rw [hL]; simp))
    have hB0 := hne hG0
    subst hG0 hB0
    obtain ⟨L', e1, h1⟩ := ok_of_spec (alloc.vec.Vec.push_spec L lock (by omega))
    exact ⟨L', by simpa using e1, fin L' ⟨[lock], by rw [h1, hL]; simp, hI.stop (by simp)⟩⟩
  · obtain ⟨A2, n, B2, h1, h2, h3, h4⟩ := hp
    obtain ⟨rfl, R', rfl, rfl⟩ := first_unique (by rw [← h1, hL]; simp) hA hG.own hB h4 h3
    obtain ⟨L1, e1, h5⟩ := vec_insert (v := L) (i := i) (Q := A) (S := n :: R' ++ B) lock
      (by rw [hL]; simp) h2.symm (by omega)
    have hlen : L.val.length = A.length + (R'.length + 1) + B.length := by
      rw [hL]; simp; omega
    obtain ⟨i1, e2, h6⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨L', e3, h7⟩ := ins_loop (G0 := n :: R') (lk := lock) (A := A) hB L1 i i1
      ⟨[], lock, n :: R', by rw [h5]; simp, by simp [← h2], by simpa using h6, hI,
        by simp only [h5]; simp; omega⟩
    exact ⟨L', by simp [e1, e2, e3], fin L' h7⟩

/-! ### `unlock` -/

/-- Loop state: the list is `A ++ (P ++ R) ++ B`; the search restarts at `R`
    (or at 0 in the first round). -/
def LoopU (o : RangeLockOwner) (G0 : List RangeLock) (lk : RangeLock) (A B : List RangeLock)
    (st : alloc.vec.Vec RangeLock × Std.Usize) : Prop :=
  ∃ P R, st.1.val = A ++ (P ++ R) ++ B ∧ UnI o G0 lk P R ∧
    (st.2.val = A.length + P.length ∨ (P = [] ∧ st.2.val = 0)) ∧ st.1.val.length < Usize.max

def DoneU (o : RangeLockOwner) (G0 : List RangeLock) (lk : RangeLock) (A B : List RangeLock)
    (l : alloc.vec.Vec RangeLock) : Prop :=
  ∃ G', l.val = A ++ G' ++ B ∧ FinU o G0 lk G'

theorem unl_body {G0 lk A B} (hA : ∀ l ∈ A, l.owner ≠ lk.owner) (hB : ∀ l ∈ B, l.owner ≠ lk.owner)
    (hlk : lk.s < lk.e) (list : alloc.vec.Vec RangeLock) (sk : Std.Usize)
    (h : LoopU lk.owner G0 lk A B (list, sk)) :
    ∃ r, unlock_loop.body lk list sk = ok r ∧
      match r with
      | .done l => DoneU lk.owner G0 lk A B l
      | .cont st => LoopU lk.owner G0 lk A B st ∧
          st.1.val.length - st.2.val < list.val.length - sk.val := by
  obtain ⟨P, R, hl, hU, hsk, hcap⟩ := h
  simp only at hl hsk hcap
  obtain ⟨r, st', e, hp⟩ := position_ok
    (core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter RangeLock))
    unlock.closure.Insts.CoreOpsFunctionFnMutTupleShared2RangeLockBool lk
    (fun x => by simp only [unlock.closure.Insts.CoreOpsFunctionFnMutTupleShared2RangeLockBool.call_mut,
      RangeLock.impl.owner, bind_ok, owner_eq])
    (list.val.drop sk.val) ⟨⟨alloc.vec.Vec.deref list, 0⟩, sk⟩
    (yields_skip _ _ _ _ (yields_slice _ _ 0 (by simp [alloc.vec.Vec.deref])))
    (by simp; omega)
  -- the part that is searched
  obtain ⟨A', hd, hA', hs⟩ : ∃ A', list.val.drop sk.val = A' ++ (R ++ B) ∧
      (∀ l ∈ A', l.owner ≠ lk.owner) ∧ A'.length + sk.val = A.length + P.length := by
    rcases hsk with hsk | ⟨rfl, hsk⟩
    · refine ⟨[], ?_, by simp, by simp [hsk]⟩
      rw [hl, hsk, show A ++ (P ++ R) ++ B = (A ++ P) ++ (R ++ B) by simp,
        show A.length + P.length = (A ++ P).length by simp, List.drop_left]; simp
    · exact ⟨A, by rw [hl, hsk]; simp, hA, by simp [hsk]⟩
  rw [hd] at hp
  have hR : ∀ l ∈ R, l.owner = lk.owner := fun l hl => hU.grp.own l (by simp [hl])
  unfold unlock_loop.body
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.skip.default, e, bind_ok]
  rcases r with _ | i
  · have hR0 : R = [] := by
      rcases R with _ | ⟨g, R⟩
      · rfl
      · exact absurd (hR g (by simp)) (hp g (by simp))
    subst hR0
    exact ⟨.done list, rfl, P, by rw [hl]; simp, hU.stop⟩
  obtain ⟨A2, n, B2, h1, h2, h3, h4⟩ := hp
  obtain ⟨rfl, R', rfl, rfl⟩ := first_unique h1 hA' hR hB h4 h3
  have hl' : list.val = (A ++ P) ++ n :: (R' ++ B) := by rw [hl]; simp
  have hlen : list.val.length = A.length + P.length + R'.length + B.length + 1 := by
    rw [hl']; simp; omega
  obtain ⟨i1, ei, hi⟩ := ok_of_spec (Usize.add_spec (x := i) (y := sk) (by scalar_tac))
  have hi : i1.val = A.length + P.length := by rw [hi]; omega
  obtain ⟨i2, ej, hj⟩ := ok_of_spec (Usize.add_spec (x := i1) (y := 1#usize) (by scalar_tac))
  have hj : i2.val = i1.val + 1 := by simpa using hj
  obtain ⟨back, eb, wb⟩ := vec_index_mut (i := i1) hl' (by simp [hi])
  obtain ⟨_, _, _, nw, _, _, _⟩ := hU.grp.split
  obtain ⟨nw, -⟩ := nw
  simp [ei, eb, overlap_ok, ovl]
  -- the state after a trimmed or untouched head: go on behind it
  have next : ∀ m, UnI lk.owner G0 lk (P ++ [m]) R' →
      LoopU lk.owner G0 lk A B (back m, i2) ∧
        (back m).val.length - i2.val < list.val.length - sk.val := by
    intro m h'
    refine ⟨⟨P ++ [m], R', ?_, h', .inl ?_, ?_⟩, ?_⟩ <;> simp only [wb, hlen, hj, hi] <;>
      simp <;> omega
  by_cases c1 : n.e ≤ lk.s ∨ lk.e ≤ n.s
  · -- no overlap
    refine ⟨.cont (back n, i2), by simp [c1, ej], next n ?_⟩
    exact hU.trim rfl rfl (by omega) (by omega) nw (by intro x; omega)
  simp only [c1, ↓reduceIte]
  by_cases c3 : lk.s ≤ n.s
  · by_cases c4 : lk.e < n.e
    · -- ToLeft
      obtain ⟨n', e5, g1, g2, g3, g4⟩ := set_start_ok n lk.range.end c4
      refine ⟨.done (back n'), by simp [c3, c4, RangeLock.end, RangeLock.impl.range,
        FileRange.impl.end, e5], P ++ n' :: R', by rw [wb]; simp,
        hU.toLeft c3 c4 (by omega) g1 g2 g3 g4⟩
    · -- Includes
      obtain ⟨v', e6, e7⟩ := vec_remove (wb n) (i := i1) (by simp [hi])
      refine ⟨.cont (v', i1), by simp [c3, c4, e6],
        ⟨P, R', ?_, hU.remove c3 (by omega), .inl hi, ?_⟩, ?_⟩ <;> simp only [e7]
      · simp
      · simp; omega
      · simp; omega
  · by_cases c4 : lk.e < n.e
    · -- InMiddle
      obtain ⟨n2, e5, g1, g2, g3, g4⟩ := set_start_ok n lk.range.end c4
      obtain ⟨n', e6, k1, k2, k3, k4⟩ := set_end_ok n lk.range.start (by
        change n.s < lk.s; omega)
      obtain ⟨v', e9, e10⟩ := vec_insert (v := back n') (Q := A ++ P ++ [n'])
        (S := R' ++ B) (i := i2) n2 (by rw [wb]; simp) (by simp [hj, hi]; omega)
        (by rw [wb]; simp; omega)
      refine ⟨.done v', by simp [c3, c4, RangeLock.start, RangeLock.end, RangeLock.impl.range,
        FileRange.impl.start, FileRange.impl.end, e5, e6, ej, e9,
        clone_ok], P ++ n' :: n2 :: R', by rw [e10]; simp,
        hU.inMiddle hlk (by omega) c4 k1 k2 k3 k4 g1 g2 g3 g4⟩
    · -- ToRight
      obtain ⟨n', e6, k1, k2, k3, k4⟩ := set_end_ok n lk.range.start (by
        change n.s < lk.s; omega)
      replace k4 : n'.e = lk.s := k4
      refine ⟨.cont (back n', i2), by simp [c3, c4, RangeLock.start, RangeLock.impl.range,
        FileRange.impl.start, e6, ej], next n' ?_⟩
      exact hU.trim k1 k2 (by omega) (by omega) (by omega) (by intro x; omega)

/-- P1-P3 for `unlock`. -/
theorem unlock_correct (L : alloc.vec.Vec RangeLock) (lock : RangeLock)
    (hinv : inv L.val) (hrange : lock.range.start.val < lock.range.end.val)
    (hcap : L.val.length + 2 ≤ Usize.max) :
    ∃ L', unlock L lock = ok L' ∧ inv L'.val ∧
      ∀ o x, lockAt L'.val o x =
        if o = lock.owner ∧ covers lock x then none else lockAt L.val o x := by
  obtain ⟨A, G, B, hL, hA, hB, hG, hne⟩ := hinv.block lock.owner
  have : ∃ L', unlock L lock = ok L' ∧ DoneU lock.owner G lock A B L' := by
    apply ok_of_spec
    unfold unlock unlock_loop
    apply loop.spec_decr_nat (fun st => st.1.val.length - st.2.val) (LoopU lock.owner G lock A B)
    · rintro ⟨l, s⟩ hx
      obtain ⟨r, e, hr⟩ := unl_body hA hB hrange l s hx
      simp only [e, spec_ok]
      cases r <;> exact hr
    · exact ⟨[], G, by simp [hL], UnI.init hG, .inr ⟨rfl, by simp⟩, by simp only; omega⟩
  obtain ⟨L', e, G', h1, h2⟩ := this
  refine ⟨L', e, ?_⟩
  rw [hL] at hinv
  rw [h1, hL]
  exact unlock_done hinv hA hB hG hne h2

end range_lock

#print axioms range_lock.insert_correct
#print axioms range_lock.unlock_correct
