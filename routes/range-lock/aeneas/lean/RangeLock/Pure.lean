-- Pure list lemmas: the per-owner group and what each loop step does to it.
import RangeLock.Spec
open Aeneas Aeneas.Std Result
namespace range_lock

def RangeLock.s (l : RangeLock) : Nat := l.range.start.val
def RangeLock.e (l : RangeLock) : Nat := l.range.end.val

/-- `a` may stand before `b` in the group of one owner. -/
def bef (a b : RangeLock) : Prop := a.e ≤ b.s ∧ (a.type_ = b.type_ → a.e < b.s)
def wf (l : RangeLock) : Prop := l.s < l.e ∧ l.type_ ≠ RangeLockType.Unlock

/-- A well-formed group of owner `o`. -/
structure Grp (o : RangeLockOwner) (G : List RangeLock) : Prop where
  own : ∀ l ∈ G, l.owner = o
  srt : G.Pairwise bef
  wf : ∀ l ∈ G, wf l

def cov (G : List RangeLock) (x : Nat) (t : RangeLockType) : Prop :=
  ∃ l ∈ G, (l.s ≤ x ∧ x < l.e) ∧ l.type_ = t

theorem cov_nil {x t} : cov [] x t ↔ False := by simp [cov]
theorem cov_cons {a G x t} : cov (a :: G) x t ↔ ((a.s ≤ x ∧ x < a.e) ∧ a.type_ = t) ∨ cov G x t := by
  simp [cov]
theorem cov_append {G H x t} : cov (G ++ H) x t ↔ cov G x t ∨ cov H x t := by
  simp [cov, or_and_right, exists_or]

theorem cov_lt {P c x t} (h : ∀ p ∈ P, bef p c) (hc : cov P x t) : x < c.s := by
  obtain ⟨l, hl, hx, _⟩ := hc
  have := (h l hl).1; omega
theorem cov_ge {R n x t} (h : ∀ r ∈ R, bef n r) (hc : cov R x t) : n.e ≤ x := by
  obtain ⟨l, hl, hx, _⟩ := hc
  have := (h l hl).1; omega

/-- Meaning of the final group: `lk` written over `G0`. -/
def Over (G0 : List RangeLock) (lk : RangeLock) (f : Nat → RangeLockType → Prop) : Prop :=
  ∀ x t, f x t ↔ ((lk.s ≤ x ∧ x < lk.e) ∧ lk.type_ = t) ∨ (¬(lk.s ≤ x ∧ x < lk.e) ∧ cov G0 x t)

/-- Invariant of the insertion loop on the group `P ++ cur :: R`. -/
structure InsI (o : RangeLockOwner) (G0 : List RangeLock) (lk : RangeLock)
    (P : List RangeLock) (cur : RangeLock) (R : List RangeLock) : Prop where
  grp : Grp o (P ++ R)
  bP : ∀ p ∈ P, bef p cur
  own : cur.owner = o
  wf : wf cur
  sem : Over G0 lk (fun x t => ((cur.s ≤ x ∧ x < cur.e) ∧ cur.type_ = t) ∨
    (¬(cur.s ≤ x ∧ x < cur.e) ∧ cov (P ++ R) x t))

section steps
variable {o : RangeLockOwner} {G0 : List RangeLock} {lk : RangeLock}
  {P R : List RangeLock} {cur n n' n1 n2 : RangeLock}

theorem InsI.init (h : Grp lk.owner G0) (hw : range_lock.wf lk) :
    InsI lk.owner G0 lk [] lk G0 := by
  constructor <;> simp_all [Over]

theorem Grp.split (h : Grp o (P ++ n :: R)) :
    Grp o P ∧ Grp o R ∧ n.owner = o ∧ range_lock.wf n ∧ (∀ p ∈ P, bef p n) ∧ (∀ r ∈ R, bef n r) ∧
    (∀ p ∈ P, ∀ r ∈ R, bef p r) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at h1 h2 h3
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem Grp.join (hP : Grp o P) (hR : Grp o R) (h : ∀ p ∈ P, ∀ r ∈ R, bef p r) :
    Grp o (P ++ R) := by
  obtain ⟨h1, h2, h3⟩ := hP
  obtain ⟨h4, h5, h6⟩ := hR
  constructor
  · grind
  · simp only [List.pairwise_append]; exact ⟨h2, h5, h⟩
  · grind

theorem Grp.cons (hn : n.owner = o) (hw : range_lock.wf n) (hR : Grp o R)
    (h : ∀ r ∈ R, bef n r) : Grp o (n :: R) := by
  obtain ⟨h4, h5, h6⟩ := hR
  constructor
  · grind
  · simp only [List.pairwise_cons]; exact ⟨h, h5⟩
  · grind

theorem InsI.merge (h : InsI o G0 lk P cur (n :: R)) (ht : n.type_ = cur.type_)
    (h1 : ¬ cur.e < n.s) (h2 : ¬ n.e < cur.s)
    (ho : n'.owner = n.owner) (ht' : n'.type_ = n.type_)
    (hs : n'.s = min n.s cur.s) (he : n'.e = max n.e cur.e) : InsI o G0 lk P n' R := by
  obtain ⟨hg, hb, hown, hw, hsem⟩ := h
  obtain ⟨gP, gR, no, nw, bPn, bnR, bPR⟩ := hg.split
  refine ⟨gP.join gR bPR, ?_, by simp_all, ?_, ?_⟩
  · intro p hp; have := hb p hp; have := bPn p hp; simp only [bef] at *; grind
  · simp only [range_lock.wf] at *; grind
  · intro x t
    rw [← hsem x t]
    have a1 := @cov_lt P cur x t hb
    have a2 := @cov_lt P n x t bPn
    have a3 := @cov_ge R n x t bnR
    simp only [cov_append, cov_cons, range_lock.wf] at *
    grind

theorem InsI.pass (h : InsI o G0 lk P cur (n :: R)) (hb' : bef n cur) :
    InsI o G0 lk (P ++ [n]) cur R := by
  obtain ⟨hg, hb, hown, hw, hsem⟩ := h
  refine ⟨by simpa using hg, by grind, hown, hw, by simpa using hsem⟩

theorem InsI.toRight (h : InsI o G0 lk P cur (n :: R)) (ht : n.type_ ≠ cur.type_)
    (h1 : n.s < cur.s) (h2 : n.e ≤ cur.e) (h3 : cur.s < n.e)
    (ho : n'.owner = n.owner) (ht' : n'.type_ = n.type_)
    (hs : n'.s = n.s) (he : n'.e = cur.s) : InsI o G0 lk (P ++ [n']) cur R := by
  obtain ⟨hg, hb, hown, hw, hsem⟩ := h
  obtain ⟨gP, gR, no, nw, bPn, bnR, bPR⟩ := hg.split
  have w' : range_lock.wf n' := by simp only [range_lock.wf] at *; grind
  have b1 : ∀ p ∈ P, bef p n' := by
    intro p hp; have := bPn p hp; simp only [bef] at *; grind
  have b2 : ∀ r ∈ R, bef n' r := by
    intro r hr; have := bnR r hr; simp only [bef] at *; grind
  have b3 : bef n' cur := by simp only [bef]; grind
  refine ⟨?_, by grind, hown, hw, ?_⟩
  · have := gP.join (Grp.cons (by simp_all) w' gR b2) (by grind)
    simpa using this
  · intro x t
    rw [← hsem x t]
    simp only [cov_append, cov_cons, cov_nil, range_lock.wf] at *
    grind

theorem InsI.includes (h : InsI o G0 lk P cur (n :: R))
    (h1 : cur.s ≤ n.s) (h2 : n.e ≤ cur.e) : InsI o G0 lk P cur R := by
  obtain ⟨hg, hb, hown, hw, hsem⟩ := h
  obtain ⟨gP, gR, no, nw, bPn, bnR, bPR⟩ := hg.split
  refine ⟨gP.join gR bPR, hb, hown, hw, ?_⟩
  intro x t
  rw [← hsem x t]
  simp only [cov_append, cov_cons] at *
  grind

/-- Result of `insert` on the group. -/
def Fin (o : RangeLockOwner) (G0 : List RangeLock) (lk : RangeLock) (G : List RangeLock) : Prop :=
  Grp o G ∧ Over G0 lk (cov G)

theorem InsI.stop (h : InsI o G0 lk P cur R) (hb' : ∀ r ∈ R, bef cur r) :
    Fin o G0 lk (P ++ cur :: R) := by
  obtain ⟨hg, hb, hown, hw, hsem⟩ := h
  have g := hg
  obtain ⟨h1, h2, h3⟩ := hg
  simp only [List.pairwise_append, List.mem_append] at h1 h2 h3
  have gP : Grp o P := ⟨by grind, h2.1, by grind⟩
  have gR : Grp o R := ⟨by grind, h2.2.1, by grind⟩
  refine ⟨gP.join (Grp.cons hown hw gR hb') (by grind), ?_⟩
  intro x t
  rw [← hsem x t]
  have a1 := @cov_lt P cur x t hb
  have a3 := @cov_ge R cur x t hb'
  simp only [cov_append, cov_cons] at *
  grind

theorem InsI.stopBefore (h : InsI o G0 lk P cur (n :: R)) (hb' : bef cur n) :
    Fin o G0 lk (P ++ cur :: n :: R) := by
  obtain ⟨gP, gR, no, nw, bPn, bnR, bPR⟩ := h.grp.split
  refine h.stop ?_
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact hb'
  · have := bnR r hr; simp only [bef, range_lock.wf] at *; grind

theorem InsI.toLeft (h : InsI o G0 lk P cur (n :: R)) (ht : n.type_ ≠ cur.type_)
    (h1 : cur.s ≤ n.s) (h2 : cur.e < n.e) (h3 : n.s < cur.e)
    (ho : n'.owner = n.owner) (ht' : n'.type_ = n.type_)
    (hs : n'.s = cur.e) (he : n'.e = n.e) : Fin o G0 lk (P ++ cur :: n' :: R) := by
  obtain ⟨hg, hb, hown, hw, hsem⟩ := h
  obtain ⟨gP, gR, no, nw, bPn, bnR, bPR⟩ := hg.split
  have w' : range_lock.wf n' := by simp only [range_lock.wf] at *; grind
  have b1 : ∀ p ∈ P, bef p n' := by
    intro p hp; have := hb p hp; have := bPn p hp; simp only [bef, range_lock.wf] at *; grind
  have b2 : ∀ r ∈ R, bef n' r := by
    intro r hr; have := bnR r hr; simp only [bef] at *; grind
  have b3 : bef cur n' := by simp only [bef]; grind
  have : InsI o G0 lk P cur (n' :: R) := by
    refine ⟨gP.join (Grp.cons (by simp_all) w' gR b2) (by grind), hb, hown, hw, ?_⟩
    intro x t
    rw [← hsem x t]
    simp only [cov_append, cov_cons] at *
    grind
  exact this.stopBefore b3

theorem InsI.inMiddle (h : InsI o G0 lk P cur (n :: R)) (ht : n.type_ ≠ cur.type_)
    (h1 : n.s < cur.s) (h2 : cur.e < n.e)
    (ho1 : n1.owner = n.owner) (ht1 : n1.type_ = n.type_) (hs1 : n1.s = n.s) (he1 : n1.e = cur.s)
    (ho2 : n2.owner = n.owner) (ht2 : n2.type_ = n.type_) (hs2 : n2.s = cur.e) (he2 : n2.e = n.e) :
    Fin o G0 lk (P ++ n1 :: cur :: n2 :: R) := by
  obtain ⟨hg, hb, hown, hw, hsem⟩ := h
  obtain ⟨gP, gR, no, nw, bPn, bnR, bPR⟩ := hg.split
  have w1 : range_lock.wf n1 := by simp only [range_lock.wf] at *; grind
  have w2 : range_lock.wf n2 := by simp only [range_lock.wf] at *; grind
  have b1 : ∀ p ∈ P, bef p n1 := by
    intro p hp; have := bPn p hp; simp only [bef] at *; grind
  have b1' : ∀ p ∈ P, bef p n2 := by
    intro p hp; have := bPn p hp; simp only [bef, range_lock.wf] at *; grind
  have b2 : ∀ r ∈ R, bef n2 r := by
    intro r hr; have := bnR r hr; simp only [bef] at *; grind
  have b2' : ∀ r ∈ R, bef n1 r := by
    intro r hr; have := bnR r hr; simp only [bef, range_lock.wf] at *; grind
  have b3 : bef cur n2 := by simp only [bef]; grind
  have b4 : bef n1 cur := by simp only [bef]; grind
  have b5 : bef n1 n2 := by simp only [bef, range_lock.wf] at *; grind
  have : InsI o G0 lk (P ++ [n1]) cur (n2 :: R) := by
    refine ⟨?_, by grind, hown, hw, ?_⟩
    · have := gP.join (Grp.cons (n := n1) (by simp_all) w1
        (Grp.cons (n := n2) (by simp_all) w2 gR b2) (by grind)) (by grind)
      simpa using this
    · intro x t
      rw [← hsem x t]
      simp only [cov_append, cov_cons, cov_nil, range_lock.wf] at *
      grind
  simpa using this.stopBefore b3

/-- Invariant of the unlock loop on the group `P ++ R`; `P` is done. -/
structure UnI (o : RangeLockOwner) (G0 : List RangeLock) (lk : RangeLock)
    (P R : List RangeLock) : Prop where
  grp : Grp o (P ++ R)
  done : ∀ x t, cov P x t → ¬(lk.s ≤ x ∧ x < lk.e)
  sem : ∀ x t, ¬(lk.s ≤ x ∧ x < lk.e) → (cov (P ++ R) x t ↔ cov G0 x t)

/-- Result of `unlock` on the group. -/
def FinU (o : RangeLockOwner) (G0 : List RangeLock) (lk : RangeLock) (G : List RangeLock) : Prop :=
  Grp o G ∧ ∀ x t, cov G x t ↔ ¬(lk.s ≤ x ∧ x < lk.e) ∧ cov G0 x t

theorem UnI.init (h : Grp o G0) : UnI o G0 lk [] G0 := by
  constructor <;> simp_all [cov_nil]

theorem UnI.stop (h : UnI o G0 lk P []) : FinU o G0 lk P := by
  obtain ⟨hg, hd, hs⟩ := h
  simp only [List.append_nil] at *
  refine ⟨hg, fun x t => ?_⟩
  have := hd x t; have := hs x t; grind

/-- One step that replaces the head `n` by a trimmed (or untouched) `n'`. -/
theorem UnI.trim (h : UnI o G0 lk P (n :: R)) (ho : n'.owner = n.owner)
    (ht : n'.type_ = n.type_) (hs : n.s ≤ n'.s) (he : n'.e ≤ n.e) (hne : n'.s < n'.e)
    (hc : ∀ x, (n'.s ≤ x ∧ x < n'.e) ↔ (n.s ≤ x ∧ x < n.e) ∧ ¬(lk.s ≤ x ∧ x < lk.e)) :
    UnI o G0 lk (P ++ [n']) R := by
  obtain ⟨hg, hd, hsem⟩ := h
  obtain ⟨gP, gR, no, nw, bPn, bnR, bPR⟩ := hg.split
  have w' : range_lock.wf n' := by simp only [range_lock.wf] at *; grind
  have b1 : ∀ p ∈ P, bef p n' := by
    intro p hp; have := bPn p hp; simp only [bef] at *; grind
  have b2 : ∀ r ∈ R, bef n' r := by
    intro r hr; have := bnR r hr; simp only [bef] at *; grind
  refine ⟨?_, ?_, ?_⟩
  · have := gP.join (Grp.cons (by simp_all) w' gR b2) (by grind)
    simpa using this
  · intro x t; have := hd x t; have := hc x
    simp only [cov_append, cov_cons, cov_nil] at *; grind
  · intro x t hx; have := hsem x t hx; have := hc x
    simp only [cov_append, cov_cons, cov_nil] at *; grind

theorem UnI.remove (h : UnI o G0 lk P (n :: R)) (h1 : lk.s ≤ n.s) (h2 : n.e ≤ lk.e) :
    UnI o G0 lk P R := by
  obtain ⟨hg, hd, hsem⟩ := h
  obtain ⟨gP, gR, no, nw, bPn, bnR, bPR⟩ := hg.split
  refine ⟨gP.join gR bPR, hd, ?_⟩
  intro x t hx; have := hsem x t hx
  simp only [cov_append, cov_cons] at *; grind

/-- Early exit: the rest of the group lies behind the unlocked range. -/
theorem UnI.finish (h : UnI o G0 lk P (n :: R)) (hn : lk.e ≤ n.s) :
    FinU o G0 lk (P ++ n :: R) := by
  obtain ⟨hg, hd, hsem⟩ := h
  refine ⟨hg, ?_⟩
  obtain ⟨gP, gR, no, nw, bPn, bnR, bPR⟩ := hg.split
  intro x t; have := hsem x t; have := hd x t
  have a3 := @cov_ge R n x t bnR
  simp only [cov_append, cov_cons, range_lock.wf] at *; grind

theorem UnI.toLeft (h : UnI o G0 lk P (n :: R)) (h1 : lk.s ≤ n.s) (h2 : lk.e < n.e)
    (h3 : n.s < lk.e) (ho : n'.owner = n.owner) (ht : n'.type_ = n.type_)
    (hs : n'.s = lk.e) (he : n'.e = n.e) : FinU o G0 lk (P ++ n' :: R) := by
  obtain ⟨hg, hd, hsem⟩ := h
  obtain ⟨gP, gR, no, nw, bPn, bnR, bPR⟩ := hg.split
  have w' : range_lock.wf n' := by simp only [range_lock.wf] at *; grind
  have b1 : ∀ p ∈ P, bef p n' := by
    intro p hp; have := bPn p hp; simp only [bef] at *; grind
  have b2 : ∀ r ∈ R, bef n' r := by
    intro r hr; have := bnR r hr; simp only [bef] at *; grind
  have : UnI o G0 lk P (n' :: R) := by
    refine ⟨gP.join (Grp.cons (by simp_all) w' gR b2) (by grind), hd, ?_⟩
    intro x t hx; have := hsem x t hx
    simp only [cov_append, cov_cons] at *; grind
  exact this.finish (by omega)

theorem UnI.inMiddle (h : UnI o G0 lk P (n :: R)) (hl : lk.s < lk.e)
    (h1 : n.s < lk.s) (h2 : lk.e < n.e)
    (ho1 : n1.owner = n.owner) (ht1 : n1.type_ = n.type_) (hs1 : n1.s = n.s) (he1 : n1.e = lk.s)
    (ho2 : n2.owner = n.owner) (ht2 : n2.type_ = n.type_) (hs2 : n2.s = lk.e) (he2 : n2.e = n.e) :
    FinU o G0 lk (P ++ n1 :: n2 :: R) := by
  obtain ⟨hg, hd, hsem⟩ := h
  obtain ⟨gP, gR, no, nw, bPn, bnR, bPR⟩ := hg.split
  have w1 : range_lock.wf n1 := by simp only [range_lock.wf] at *; grind
  have w2 : range_lock.wf n2 := by simp only [range_lock.wf] at *; grind
  have b1 : ∀ p ∈ P, bef p n1 := by
    intro p hp; have := bPn p hp; simp only [bef] at *; grind
  have b1' : ∀ p ∈ P, bef p n2 := by
    intro p hp; have := bPn p hp; simp only [bef] at *; grind
  have b2 : ∀ r ∈ R, bef n2 r := by
    intro r hr; have := bnR r hr; simp only [bef] at *; grind
  have b2' : ∀ r ∈ R, bef n1 r := by
    intro r hr; have := bnR r hr; simp only [bef] at *; grind
  have b5 : bef n1 n2 := by simp only [bef]; grind
  have : UnI o G0 lk (P ++ [n1]) (n2 :: R) := by
    refine ⟨?_, ?_, ?_⟩
    · have := gP.join (Grp.cons (n := n1) (by simp_all) w1
        (Grp.cons (n := n2) (by simp_all) w2 gR b2) (by grind)) (by grind)
      simpa using this
    · intro x t; have := hd x t
      simp only [cov_append, cov_cons, cov_nil] at *; grind
    · intro x t hx; have := hsem x t hx
      simp only [cov_append, cov_cons, cov_nil] at *; grind
  simpa using this.finish (by omega)
end steps

/-! ### From the whole list to one group and back -/

theorem inv.chain {L : List RangeLock} (h : inv L) (i j : Nat) (hij : i < j) (hj : j < L.length)
    (ho : L[i].owner = L[j].owner) : bef L[i] L[j] := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hc : i = j
    · subst hc; exact h.i3 i hj ho
    · have h2 := h.i2 i j (j+1) (by omega) (by omega) hj ho
      have a := ih (by omega) (by omega) h2.symm
      have b := h.i3 j hj (by simp_all)
      have c := h.i1 L[j] (List.getElem_mem _)
      simp only [bef, RangeLock.s, RangeLock.e] at *
      grind

theorem takeWhile_all {p : RangeLock → Bool} {L : List RangeLock} :
    ∀ l ∈ L.takeWhile p, p l = true := by
  induction L with
  | nil => simp
  | cons a L ih => intro l; simp only [List.takeWhile_cons]; split <;> grind

/-- The locks of `o` form one block `G`. -/
theorem inv.block {L : List RangeLock} (h : inv L) (o : RangeLockOwner) :
    ∃ A G B, L = A ++ G ++ B ∧ (∀ l ∈ A, l.owner ≠ o) ∧ (∀ l ∈ B, l.owner ≠ o) ∧
      Grp o G ∧ (G = [] → B = []) := by
  let A := L.takeWhile (fun l => decide (l.owner ≠ o))
  let M := L.dropWhile (fun l => decide (l.owner ≠ o))
  let G := M.takeWhile (fun l => decide (l.owner = o))
  let B := M.dropWhile (fun l => decide (l.owner = o))
  have e1 : A ++ M = L := List.takeWhile_append_dropWhile
  have e2 : G ++ B = M := List.takeWhile_append_dropWhile
  have hL : L = A ++ G ++ B := by rw [List.append_assoc, e2, e1]
  have hA : ∀ l ∈ A, l.owner ≠ o := by
    intro l hl; simpa using takeWhile_all l hl
  have hG : ∀ l ∈ G, l.owner = o := by
    intro l hl; simpa using takeWhile_all l hl
  have hM : ∀ hne : 0 < M.length, M[0].owner = o := by
    intro hne
    have := List.head_dropWhile_not (fun l : RangeLock => decide (l.owner ≠ o)) (l := L)
      (List.ne_nil_of_length_pos hne)
    have h' : ¬ (decide (M[0].owner ≠ o) = true) := by
      rw [List.head_eq_getElem] at this; simp only [M]; rw [this]; simp
    exact Classical.not_not.1 (by simpa only [decide_eq_true_eq] using h')
  have hB0 : ∀ hne : 0 < B.length, B[0].owner ≠ o := by
    intro hne
    have := List.head_dropWhile_not (fun l : RangeLock => decide (l.owner = o)) (l := M)
      (List.ne_nil_of_length_pos hne)
    simpa [List.head_eq_getElem] using this
  have hGB : G = [] → B = [] := by
    intro hg
    rcases hb : B with _ | ⟨b, B'⟩
    · rfl
    · exfalso
      have hBM : M = B := by rw [← e2, hg]; rfl
      have h1 := hM (by rw [hBM, hb]; simp)
      have h2 := hB0 (by rw [hb]; simp)
      simp only [hBM] at h1
      exact h2 h1
  refine ⟨A, G, B, hL, hA, ?_, ⟨hG, ?_, ?_⟩, hGB⟩
  · intro l hl hlo
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    have hGne : 0 < G.length := by
      rcases hg : G with _ | _
      · have := hGB hg; simp [this] at hk
      · simp
    have hk0 : 0 < k := by
      rcases k with _ | k
      · exact absurd hlo (hB0 (by omega))
      · omega
    have := h.i2 A.length (A.length + G.length) (A.length + G.length + k) (by omega) (by omega)
      (by rw [hL]; simp; omega)
    have g0 := hG G[0] (List.getElem_mem _)
    have b0 := hB0 (by omega)
    simp [hL, List.getElem_append, hGne] at this
    grind
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have := h.chain (A.length + i) (A.length + j) (by omega) (by rw [hL]; simp; omega)
    have oi := hG G[i] (List.getElem_mem _)
    have oj := hG G[j] (List.getElem_mem _)
    simp [hL, hi, hj] at this
    exact this (by rw [oi, oj])
  · intro l hl
    have hl' : l ∈ L := by rw [hL]; simp [hl]
    exact ⟨h.i1 l hl', h.i4 l hl'⟩

/-- Replacing the block of `o` by another well-formed one keeps `inv`. -/
theorem inv.replace {A G B G' : List RangeLock} {o : RangeLockOwner} (h : inv (A ++ G ++ B))
    (hA : ∀ l ∈ A, l.owner ≠ o) (hB : ∀ l ∈ B, l.owner ≠ o) (hG0 : ∀ l ∈ G, l.owner = o)
    (hG : Grp o G') (hne : G = [] → B = []) : inv (A ++ G' ++ B) := by
  have hall : ∀ l ∈ A ++ B, l ∈ A ++ G ++ B := by grind
  have hw : ∀ l ∈ A ++ G' ++ B, wf l := by
    intro l hl
    have : l ∈ G' ∨ l ∈ A ++ B := by grind
    rcases this with h1 | h1
    · exact hG.wf l h1
    · exact ⟨h.i1 l (hall l h1), h.i4 l (hall l h1)⟩
  have gA : ∀ i, (hi : i < A.length) → (A ++ G ++ B)[i]'(by simp; omega) = A[i] := by grind
  have gG : ∀ i, (hi : i < G.length) → (A ++ G ++ B)[A.length + i]'(by simp; omega) = G[i] := by
    grind
  have gB : ∀ i, (hi : i < B.length) →
      (A ++ G ++ B)[A.length + G.length + i]'(by simp; omega) = B[i] := by grind
  -- no owner has locks both in `A` and in `B`
  have hAB : ∀ i k, (hi : i < A.length) → (hk : k < B.length) → A[i].owner ≠ B[k].owner := by
    intro i k hi hk he
    have hGl : 0 < G.length := by
      rcases hg : G with _ | _
      · have := hne hg; simp [this] at hk
      · simp
    have := h.i2 i A.length (A.length + G.length + k) hi (by omega) (by simp; omega)
    have g0 := gG 0 hGl
    simp only [Nat.add_zero] at g0
    rw [gA i hi, g0, gB k hk] at this
    exact hA A[i] (List.getElem_mem _) (by rw [← this he, hG0 _ (List.getElem_mem _)])
  have hA2 : ∀ i j k, (_ : i < j) → (_ : j < k) → (hk : k < A.length) →
      A[i].owner = A[k].owner → A[j].owner = A[i].owner := by
    intro i j k h1 h2 h3 h4
    have := h.i2 i j k h1 h2 (by simp; omega)
    rw [gA i (by omega), gA j (by omega), gA k h3] at this
    exact this h4
  have hB2 : ∀ i j k, (_ : i < j) → (_ : j < k) → (hk : k < B.length) →
      B[i].owner = B[k].owner → B[j].owner = B[i].owner := by
    intro i j k h1 h2 h3 h4
    have := h.i2 (A.length + G.length + i) (A.length + G.length + j) (A.length + G.length + k)
      (by omega) (by omega) (by simp; omega)
    rw [gB i (by omega), gB j (by omega), gB k h3] at this
    exact this h4
  have hA3 : ∀ i, (hi : i + 1 < A.length) → A[i].owner = A[i+1].owner → bef A[i] A[i+1] := by
    intro i hi he
    have := h.i3 i (by simp; omega)
    rw [gA i (by omega), gA (i+1) hi] at this
    exact this he
  have hB3 : ∀ i, (hi : i + 1 < B.length) → B[i].owner = B[i+1].owner → bef B[i] B[i+1] := by
    intro i hi he
    have := h.chain (A.length + G.length + i) (A.length + G.length + (i + 1)) (by omega)
      (by simp; omega)
    rw [gB i (by omega), gB (i+1) hi] at this
    exact this he
  have oA : ∀ i, (hi : i < A.length) → A[i].owner ≠ o := fun i hi => hA _ (List.getElem_mem _)
  have oB : ∀ i, (hi : i < B.length) → B[i].owner ≠ o := fun i hi => hB _ (List.getElem_mem _)
  have oG : ∀ i, (hi : i < G'.length) → G'[i].owner = o := fun i hi => hG.own _ (List.getElem_mem _)
  have sG := List.pairwise_iff_getElem.1 hG.srt
  have cls : ∀ i, (hi : i < (A ++ G' ++ B).length) →
      (∃ h : i < A.length, (A ++ G' ++ B)[i] = A[i]) ∨
      (∃ i0, ∃ h : i0 < G'.length, i = A.length + i0 ∧ (A ++ G' ++ B)[i] = G'[i0]) ∨
      (∃ i0, ∃ h : i0 < B.length, i = A.length + G'.length + i0 ∧ (A ++ G' ++ B)[i] = B[i0]) := by
    intro i hi
    simp only [List.length_append] at hi
    by_cases h1 : i < A.length
    · exact .inl ⟨h1, by grind⟩
    by_cases h2 : i < A.length + G'.length
    · exact .inr (.inl ⟨i - A.length, by omega, by omega, by grind⟩)
    · exact .inr (.inr ⟨i - (A.length + G'.length), by omega, by omega, by grind⟩)
  refine ⟨fun l hl => (hw l hl).1, ?_, ?_, fun l hl => (hw l hl).2⟩
  · intro i j k hij hjk hk he
    rcases cls i (by omega) with ⟨a1, a2⟩ | ⟨i0, a1, a3, a2⟩ | ⟨i0, a1, a3, a2⟩ <;>
    rcases cls k hk with ⟨c1, c2⟩ | ⟨k0, c1, c3, c2⟩ | ⟨k0, c1, c3, c2⟩ <;>
    rcases cls j (by omega) with ⟨b1, b2⟩ | ⟨j0, b1, b3, b2⟩ | ⟨j0, b1, b3, b2⟩ <;>
    rw [a2, c2] at he <;> rw [a2, b2] <;> first
      | omega
      | exact hA2 _ _ _ hij hjk c1 he
      | exact hB2 _ _ _ (by omega) (by omega) c1 he
      | exact absurd he (hAB _ _ _ _)
      | rw [oG, oG]
      | exact absurd (he.trans (oG _ _)) (oA _ _)
      | exact absurd (he.symm.trans (oG _ _)) (oB _ _)
  · intro i hi he
    suffices bef (A ++ G' ++ B)[i] (A ++ G' ++ B)[i+1] from this
    rcases cls i (by omega) with ⟨a1, a2⟩ | ⟨i0, a1, a3, a2⟩ | ⟨i0, a1, a3, a2⟩ <;>
    rcases cls (i+1) hi with ⟨c1, c2⟩ | ⟨k0, c1, c3, c2⟩ | ⟨k0, c1, c3, c2⟩ <;>
    rw [a2, c2] at he <;> rw [a2, c2] <;> first
      | omega
      | exact hA3 _ c1 he
      | exact absurd he (hAB _ _ _ _)
      | exact absurd (he.trans (oG _ _)) (oA _ _)
      | exact absurd (he.symm.trans (oG _ _)) (oB _ _)
      | exact sG _ _ _ _ (by omega)
      | (obtain rfl : k0 = i0 + 1 := by omega
         exact hB3 _ c1 he)

theorem lockAt_grp {o : RangeLockOwner} {G : List RangeLock} (h : Grp o G) (x : Nat)
    (t : RangeLockType) : lockAt G o x = some t ↔ cov G x t := by
  induction G with
  | nil => simp [lockAt, cov]
  | cons a G ih =>
    have hs := h.split (P := [])
    obtain ⟨_, gR, no, nw, _, bnR, _⟩ := hs
    have a3 := @cov_ge G a x t bnR
    have ih := ih gR
    rw [cov_cons, ← ih]
    rw [← ih] at a3
    simp only [lockAt, List.find?_cons, covers, RangeLock.s, RangeLock.e, no, true_and] at *
    by_cases hc : a.range.start.val ≤ x ∧ x < a.range.end.val
    · simp only [hc, and_self, decide_true, Option.map_some, Option.some.injEq, true_and]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · have := a3 h; omega
    · simp [hc]

theorem lockAt_block {A G B : List RangeLock} {o : RangeLockOwner}
    (hA : ∀ l ∈ A, l.owner ≠ o) (hB : ∀ l ∈ B, l.owner ≠ o) (hG : ∀ l ∈ G, l.owner = o)
    (o' : RangeLockOwner) (x : Nat) :
    lockAt (A ++ G ++ B) o' x = if o' = o then lockAt G o x else lockAt (A ++ B) o' x := by
  have none_of : ∀ (M : List RangeLock) (p : RangeLockOwner), (∀ l ∈ M, l.owner ≠ p) →
      M.find? (fun lk => decide (lk.owner = p ∧ covers lk x)) = none := by
    intro M p hM; simp only [List.find?_eq_none]; grind
  simp only [lockAt, List.find?_append]
  split
  · subst o'
    rw [none_of A o hA, none_of B o hB]; simp
  · rename_i hn
    rw [none_of G o' (by grind)]; simp

theorem insert_done {A G B G' : List RangeLock} {lk : RangeLock} (h : inv (A ++ G ++ B))
    (hA : ∀ l ∈ A, l.owner ≠ lk.owner) (hB : ∀ l ∈ B, l.owner ≠ lk.owner) (hG : Grp lk.owner G)
    (hne : G = [] → B = []) (hf : Fin lk.owner G lk G') :
    inv (A ++ G' ++ B) ∧ ∀ o x, lockAt (A ++ G' ++ B) o x =
      if o = lk.owner ∧ covers lk x then some lk.type_ else lockAt (A ++ G ++ B) o x := by
  refine ⟨h.replace hA hB hG.own hf.1 hne, fun o x => ?_⟩
  rw [lockAt_block hA hB hf.1.own, lockAt_block hA hB hG.own]
  by_cases ho : o = lk.owner
  · subst ho
    simp only [↓reduceIte, true_and]
    ext t
    have := hf.2 x t
    rw [lockAt_grp hf.1, this, ← lockAt_grp hG]
    simp only [covers, RangeLock.s, RangeLock.e]
    split <;> simp_all
  · simp [ho]

theorem unlock_done {A G B G' : List RangeLock} {lk : RangeLock} (h : inv (A ++ G ++ B))
    (hA : ∀ l ∈ A, l.owner ≠ lk.owner) (hB : ∀ l ∈ B, l.owner ≠ lk.owner) (hG : Grp lk.owner G)
    (hne : G = [] → B = []) (hf : FinU lk.owner G lk G') :
    inv (A ++ G' ++ B) ∧ ∀ o x, lockAt (A ++ G' ++ B) o x =
      if o = lk.owner ∧ covers lk x then none else lockAt (A ++ G ++ B) o x := by
  refine ⟨h.replace hA hB hG.own hf.1 hne, fun o x => ?_⟩
  rw [lockAt_block hA hB hf.1.own, lockAt_block hA hB hG.own]
  by_cases ho : o = lk.owner
  · subst ho
    simp only [↓reduceIte, true_and]
    ext t
    have := hf.2 x t
    rw [lockAt_grp hf.1, this, ← lockAt_grp hG]
    simp only [covers, RangeLock.s, RangeLock.e]
    split <;> simp_all
  · simp [ho]

end range_lock
