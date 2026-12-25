prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Expected
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2.MemLawsCodec

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.V2Memory.Internal

abbrev u64 : MirTy := .int .i64 false

/-! ## Timestamps: `¬ b < a` is a total preorder -/

abbrev Le (a b : DenseTime) : Prop := DenseTime.lt b a = false

theorem ff {P : Prop} {b : Bool} (h : b = false) (e : b = true) : P := by
  rw [e] at h; cases h

theorem pos_irrefl : ∀ a, PosDyadic.lt a a = false
  | .mid => rfl
  | .left a => pos_irrefl a
  | .right a => pos_irrefl a

theorem pos_trans : ∀ a b c, PosDyadic.lt b a = false → PosDyadic.lt c b = false →
    PosDyadic.lt c a = false := by
  intro a
  induction a with
  | mid => intro b c h1 h2; cases b <;> cases c <;> first | rfl | exact ff h1 rfl | exact ff h2 rfl
  | left a ih =>
    intro b c h1 h2
    cases b <;> cases c <;> first | rfl | exact ih _ _ h1 h2 | exact ff h1 rfl | exact ff h2 rfl
  | right a ih =>
    intro b c h1 h2
    cases b <;> cases c <;> first | rfl | exact ih _ _ h1 h2 | exact ff h1 rfl | exact ff h2 rfl

theorem pos_asymm : ∀ a b, PosDyadic.lt a b = true → PosDyadic.lt b a = false := by
  intro a
  induction a with
  | mid => intro b h; cases b <;> first | rfl | cases h
  | left a ih => intro b h; cases b <;> first | rfl | exact ih _ h | cases h
  | right a ih => intro b h; cases b <;> first | rfl | exact ih _ h | cases h

theorem pos_total : ∀ a b, PosDyadic.lt b a = false →
    (PosDyadic.lt a b || PosDyadic.beq a b) = true := by
  intro a
  induction a with
  | mid => intro b h; cases b <;> first | rfl | cases h
  | left a ih => intro b h; cases b <;> first | rfl | exact ih _ h | cases h
  | right a ih => intro b h; cases b <;> first | rfl | exact ih _ h | cases h

theorem pos_step : ∀ a, PosDyadic.lt a (.right a) = true
  | .mid => rfl
  | .left _ => rfl
  | .right a => pos_step a

theorem le_refl : ∀ a, Le a a
  | .bot => rfl
  | .pos a => pos_irrefl a

theorem le_trans {a b c : DenseTime} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact pos_trans _ _ _ h1 h2 | cases h1 | cases h2

theorem le_of_lt {a b : DenseTime} (h : DenseTime.lt a b = true) : Le a b := by
  cases a <;> cases b <;> first | rfl | exact pos_asymm _ _ h | cases h

theorem bot_le : ∀ a, Le .bot a
  | .bot => rfl
  | .pos _ => rfl

theorem le_total {a b : DenseTime} (h : Le a b) : DenseTime.le a b = true := by
  cases a <;> cases b <;> first | rfl | exact pos_total _ _ h | cases h

theorem lt_step : ∀ a, DenseTime.lt a (DenseTime.stepRight a) = true
  | .bot => rfl
  | .pos a => pos_step a

theorem le_max_left (a b : DenseTime) : Le a (DenseTime.max a b) := by
  unfold DenseTime.max
  cases h : DenseTime.lt a b with
  | true => exact le_of_lt h
  | false => exact le_refl a

theorem le_max_right (a b : DenseTime) : Le b (DenseTime.max a b) := by
  unfold DenseTime.max
  cases h : DenseTime.lt a b with
  | true => exact le_refl b
  | false => exact h

theorem max_le {a b c : DenseTime} (ha : Le a c) (hb : Le b c) :
    Le (DenseTime.max a b) c := by
  unfold DenseTime.max
  cases DenseTime.lt a b with
  | true => exact hb
  | false => exact ha

theorem view_set {addr : AllocAddr} {t M : DenseTime} (ht : Le t M) :
    ∀ v : MoView, Le (moViewGet v addr) M → Le (moViewGet (moViewSet v addr t) addr) M
  | [], _ => by
    unfold moViewSet moViewGet moViewGet
    cases allocAddrBeq addr addr with
    | true => exact max_le ht (bot_le _)
    | false => exact bot_le _
  | (k, old) :: rest, h => by
    unfold moViewGet at h
    unfold moViewSet
    cases e : allocAddrBeq k addr with
    | true =>
      rw [e] at h
      change Le (DenseTime.max old (moViewGet rest addr)) M at h
      change Le (moViewGet ((k, DenseTime.max old t) :: moViewSet rest addr t) addr) M
      unfold moViewGet
      rw [e]
      exact max_le (max_le (le_trans (le_max_left _ _) h) ht)
        (view_set ht rest (le_trans (le_max_right _ _) h))
    | false =>
      rw [e] at h
      change Le (moViewGet ((k, old) :: moViewSet rest addr t) addr) M
      unfold moViewGet
      rw [e]
      exact view_set ht rest h

/-! ## The message pool -/

theorem le_pool : ∀ {ms : List AtomicMsgInterval} {m}, m ∈ ms → Le m.toTs (maxPoolToTs ms)
  | _ :: _, _, .head _ => le_max_left _ _
  | _ :: _, _, .tail _ h => le_trans (le_pool h) (le_max_right _ _)

theorem pool_le_append (n : AtomicMsgInterval) : ∀ ms,
    Le (maxPoolToTs ms) (maxPoolToTs (ms ++ [n]))
  | [] => bot_le _
  | _ :: ms => max_le (le_max_left _ _)
      (le_trans (pool_le_append n ms) (le_max_right _ _))

/-- Some message carries the largest timestamp of a nonempty pool. -/
theorem pool_top : ∀ ms : List AtomicMsgInterval, ms ≠ [] →
    ∃ i m, listGet? ms i = some m ∧ m.toTs = maxPoolToTs ms
  | [], h => absurd rfl h
  | m :: ms, _ => by
    cases e : DenseTime.lt m.toTs (maxPoolToTs ms) with
    | false =>
      refine ⟨0, m, rfl, ?_⟩
      change _ = if DenseTime.lt m.toTs (maxPoolToTs ms) then _ else _
      rw [e]; rfl
    | true =>
      have hne : ms ≠ [] := fun h => by
        rw [h] at e; cases h' : m.toTs <;> rw [h'] at e <;> cases e
      let ⟨i, m', h1, h2⟩ := pool_top ms hne
      refine ⟨i + 1, m', h1, ?_⟩
      change _ = if DenseTime.lt m.toTs (maxPoolToTs ms) then _ else _
      rw [e]; exact h2

theorem disjoint_top {ms : List AtomicMsgInterval} {t : DenseTime} :
    disjointFromPool (maxPoolToTs ms) t ms = true := by
  unfold disjointFromPool
  refine List.all_eq_true.mpr fun m hm => ?_
  unfold intervalsOverlap
  rw [show DenseTime.lt (maxPoolToTs ms) m.toTs = false from le_pool hm]; rfl

theorem get_mem : ∀ {α} {xs : List α} {i x}, listGet? xs i = some x → x ∈ xs
  | _, [], _, _, h => by cases h
  | _, _ :: _, 0, _, h => by cases h; exact .head _
  | _, _ :: _, _ + 1, _, h => .tail _ (get_mem h)

theorem get_set : ∀ {α} {xs : List α} {i j v x}, listGet? (Trusted.Concurrency.listSet xs i v) j = some x →
    x = v ∨ listGet? xs j = some x
  | _, [], _, _, _, _, h => by cases h
  | _, _ :: _, 0, 0, _, _, h => by cases h; exact .inl rfl
  | _, _ :: _, 0, _ + 1, _, _, h => .inr h
  | _, _ :: _, _ + 1, 0, _, _, h => .inr h
  | _, _ :: xs, i + 1, j + 1, _, _, h => get_set (xs := xs) h

/-! ## Race metadata of one allocation -/

/-- No non-atomic write or read is recorded on the byte, and every atomic
access used the same 8-byte frame. -/
def CellOk (off : Nat) (c : MemoryCellClocks) : Prop :=
  c.naWrite.2 = 0 ∧ c.naRead = [] ∧
    ∀ ao, c.atomicOps = some ao → sameAtomicFrame ao off 8 = true

theorem cell_get_set (E : AllocConcExtra) (b b' : Nat) (c : MemoryCellClocks) :
    getCellClock (setCellClock E b c) b' = if Nat.beq b b' then c else getCellClock E b' := by
  unfold getCellClock setCellClock
  dsimp only [List.find?]
  cases e : Nat.beq b b' with
  | true => rfl
  | false =>
    dsimp only
    rw [List.find?_filter]
    rw [show (fun a : Nat × MemoryCellClocks => decide ((!Nat.beq a.1 b) = true ∧ Nat.beq a.1 b' = true)) =
      (fun a => Nat.beq a.1 b') from funext fun a => by
        cases h : Nat.beq a.1 b' with
        | false => cases Nat.beq a.1 b <;> rfl
        | true =>
          cases h2 : Nat.beq a.1 b with
          | false => rfl
          | true => rw [← nat_eq_of_beq h2, h] at e; cases e]
    rfl

/-- One iteration of `applyAtomicWriteRange` for a read-modify-write. -/
noncomputable def W (tid : ThreadId) (hb : HbClock) (off b : Nat) :
    AllocConcExtra × Bool → Except FaultKind (AllocConcExtra × Bool) :=
  fun (ex, reframed) =>
    let cell := getCellClock ex b
    if !hbPairLe cell.naWrite hb || !hbLe cell.naRead hb then .error .undefined
    else
      let selfVec := hbSet [] tid (hbGet hb tid)
      let freshAo : AtomicOpsMeta :=
        { readVec := selfVec, writeVec := selfVec, byteSize := some 8, wordBase := off }
      match cell.atomicOps with
      | none => .ok (setCellClock ex b { cell with atomicOps := some freshAo }, reframed)
      | some ao =>
        if sameAtomicFrame ao off 8 then
          let ao' := { ao with
            readVec := hbSet ao.readVec tid (hbGet hb tid)
            writeVec := hbSet ao.writeVec tid (hbGet hb tid) }
          .ok (setCellClock ex b { cell with atomicOps := some ao' }, reframed)
        else if hbLe ao.writeVec hb && hbLe ao.readVec hb then
          .ok (setCellClock ex b { cell with atomicOps := some freshAo }, true)
        else .error .undefined

theorem W_ok {tid hb off b E r} (h : CellOk off (getCellClock E b)) :
    ∃ c, W tid hb off b (E, r) = .ok (setCellClock E b c, r) ∧ CellOk off c := by
  cases e : getCellClock E b with
  | mk nw nr ao =>
    rw [e] at h
    let ⟨h1, h2, h3⟩ := h
    cases nw with
    | mk t k =>
      dsimp only at h1 h2 h3
      subst h1; subst h2
      cases ao with
      | none =>
        refine ⟨_, by unfold W; dsimp only; rw [e]; rfl, rfl, rfl, fun ao h => ?_⟩
        cases h
        change (Nat.beq 8 8 && Nat.beq off off) = true
        rw [nat_beq_refl, nat_beq_refl]; rfl
      | some ao =>
        have hF := h3 ao rfl
        refine ⟨_, by unfold W; dsimp only; rw [e]; dsimp only; rw [hF]; rfl,
          rfl, rfl, fun ao h => ?_⟩
        cases h; exact hF

def CellsOk (off : Nat) (E : AllocConcExtra) : Prop :=
  ∀ b, off ≤ b → b < off + 8 → CellOk off (getCellClock E b)

theorem W_range {tid hb off} : ∀ n b E, off ≤ b → b + n ≤ off + 8 → CellsOk off E →
    ∃ E', natLoop (W tid hb off) b n (E, false) = .ok (E', false) ∧
      E'.allocId = E.allocId ∧ E'.atomicPools = E.atomicPools ∧ CellsOk off E'
  | 0, _, E, _, _, hC => ⟨E, rfl, rfl, rfl, hC⟩
  | n + 1, b, E, h1, h2, hC => by
    let ⟨c, hW, hc⟩ := W_ok (tid := tid) (hb := hb) (r := false)
      (hC b h1 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos n)) h2))
    have hC' : CellsOk off (setCellClock E b c) := fun x hx hx' => by
      rw [cell_get_set]
      cases Nat.beq b x with
      | true => exact hc
      | false => exact hC x hx hx'
    let ⟨E', hL, hA, hP, hC''⟩ := W_range (tid := tid) (hb := hb) n (b + 1) _
      (Nat.le_trans h1 (Nat.le_succ b))
      (by rw [Nat.add_assoc, Nat.add_comm 1 n]; exact h2) hC'
    refine ⟨E', ?_, hA, hP, hC''⟩
    unfold natLoop
    rw [hW]; exact hL

theorem bump_same (ts : DenseTime) : ∀ n b E,
    (bumpHighWaterRange E b n ts).allocId = E.allocId ∧
    (bumpHighWaterRange E b n ts).atomicPools = E.atomicPools ∧
    (bumpHighWaterRange E b n ts).cellClocks = E.cellClocks ∧
    (bumpHighWaterRange E b n ts).initCell = E.initCell
  | 0, _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | n + 1, b, E => bump_same ts n (b + 1) (bumpHighWaterByte E b ts)

theorem cells_congr {off E E'} (h1 : E'.cellClocks = E.cellClocks)
    (h2 : E'.initCell = E.initCell) (h : CellsOk off E) : CellsOk off E' :=
  fun b hb hb' => by
    unfold getCellClock
    rw [h1, h2]; exact h b hb hb'

/-- Eight bytes that hold a `u64`. -/
def Good (bs : List AllocByte) : Prop :=
  bs.length = 8 ∧ ∃ sv, checkValV2 (.scalar sv) u64 = true ∧
    decodeValV2 profileV2TargetEndian u64 bs = .ok (some (.scalar sv))

def PoolOk (off : Nat) (pl : AtomicPoolEntry) : Prop :=
  pl.off = off ∧ pl.size = 8 ∧ pl.msgs ≠ [] ∧ ∀ m ∈ pl.msgs, Good m.bytes

def ExtraOk (aid off : Nat) (E : AllocConcExtra) : Prop :=
  E.allocId = aid ∧ CellsOk off E ∧ ∀ pl, findPool E off 8 = some pl → PoolOk off pl

/-- Largest timestamp written to the counter so far. -/
noncomputable def top (off : Nat) (E : AllocConcExtra) : DenseTime :=
  match findPool E off 8 with
  | none => .bot
  | some pl => maxPoolToTs pl.msgs

theorem find_setPool {off ts} {E : AllocConcExtra} {pl : AtomicPoolEntry}
    (h1 : pl.off = off) (h2 : pl.size = 8) :
    findPool (bumpHighWaterRange (setPool E pl) off 8 ts) off 8 = some pl := by
  unfold findPool
  rw [(bump_same ts 8 off _).2.1]
  unfold setPool
  dsimp only [List.find?]
  rw [h1, h2, nat_beq_refl]; rfl

theorem setPool_ok {aid off ts} {E : AllocConcExtra} {pl : AtomicPoolEntry}
    (hA : E.allocId = aid) (hC : CellsOk off E) (hP : PoolOk off pl) :
    ExtraOk aid off (bumpHighWaterRange (setPool E pl) off 8 ts) :=
  let ⟨b1, _, b3, b4⟩ := bump_same ts 8 off (setPool E pl)
  ⟨b1.trans hA, cells_congr b3 b4 hC, fun pl' h => by
    rw [find_setPool hP.1 hP.2.1] at h; cases h; exact hP⟩

/-- The race check of an atomic read-modify-write succeeds and leaves a
nonempty message pool whose largest timestamp has not decreased. -/
theorem prepare {tid hb aid off E} {a : Allocation} (hE : ExtraOk aid off E)
    (hG : Good ((a.bytes.drop off).take 8)) :
    ∃ E1 E2 pl, applyAtomicWriteRange tid true hb off 8 E = .ok (E1, false) ∧
      prepareAtomicPool a E1 false off 8 = (E2, pl) ∧
      E2.allocId = aid ∧ CellsOk off E2 ∧ PoolOk off pl ∧
      Le (top off E) (maxPoolToTs pl.msgs) := by
  let ⟨E1, h1, hA, hP, hC⟩ := W_range (tid := tid) (hb := hb) 8 off E
    (Nat.le_refl _) (Nat.le_refl _) hE.2.1
  have hF : findPool E1 off 8 = findPool E off 8 := by unfold findPool; rw [hP]
  cases e : findPool E off 8 with
  | some pl =>
    refine ⟨E1, E1, pl, h1, ?_, hA.trans hE.1, hC, hE.2.2 pl e, ?_⟩
    · change ensureSeededPool a E1 off 8 = _
      unfold ensureSeededPool
      rw [hF, e]
    · unfold top; rw [e]; exact le_refl _
  | none =>
    let hw := maxHighWaterRange E1 off 8
    let pl : AtomicPoolEntry := { off := off, size := 8, msgs :=
      [{ fromTs := hw, toTs := DenseTime.stepRight hw
         bytes := (a.bytes.drop off).take 8, relMoView := [], relHbClock := [], sRel := [] }] }
    have hPl : PoolOk off pl := ⟨rfl, rfl, fun h => (by cases h), fun m hm => by
      cases hm with
      | head => exact hG
      | tail _ h => cases h⟩
    have hO := setPool_ok (ts := DenseTime.stepRight hw) (hA.trans hE.1) hC hPl
    refine ⟨E1, bumpHighWaterRange (setPool E1 pl) off 8 (DenseTime.stepRight hw), pl,
      h1, ?_, hO.1, hO.2.1, hPl, ?_⟩
    · change ensureSeededPool a E1 off 8 = _
      unfold ensureSeededPool
      rw [hF, e]
    · unfold top; rw [e]; exact bot_le _

/-! ## Memory -/

/-- What the threads need from memory: the counter is a live, aligned,
initialized 8-byte range. -/
def MemOk (aid off : Nat) (m : MemoryState) : Prop :=
  ∃ a, findAllocation aid m.allocations = some a ∧ a.live = true ∧
    off + 8 ≤ a.bytes.length ∧ isAligned a off 3 = true ∧
    Good ((a.bytes.drop off).take 8)

theorem find_map {aid} {f : Allocation → Allocation} (hf : ∀ a, (f a).allocId = a.allocId) :
    ∀ {xs a}, findAllocation aid xs = some a → findAllocation aid (xs.map f) = some (f a)
  | [], _, h => by cases h
  | x :: xs, a, h => by
    unfold findAllocation at h
    change (if Nat.beq (f x).allocId aid then some (f x) else findAllocation aid (xs.map f)) = _
    rw [hf]
    cases e : Nat.beq x.allocId aid with
    | true => rw [e] at h; cases h; rfl
    | false => rw [e] at h; exact find_map hf h

theorem find_id : ∀ {xs : List Allocation} {i : AllocId} {a : Allocation},
    findAllocation i xs = some a → a.allocId = i
  | [], _, _, h => by cases h
  | x :: xs, i, a, h => by
    unfold findAllocation at h
    cases e : Nat.beq x.allocId i with
    | true => rw [e] at h; cases h; exact nat_eq_of_beq e
    | false => rw [e] at h; exact find_id h

theorem update_ok {aid off m rep} (hM : MemOk aid off m) (hR : Good rep) :
    MemOk aid off (updateAllocBytes m aid off rep) := by
  let ⟨a, hF, hL, hB, hA, _⟩ := hM
  have hF' := find_map (f := fun a => if Nat.beq a.allocId aid then
    { a with bytes := spliceBytes a.bytes off rep } else a)
    (fun a => by cases Nat.beq a.allocId aid <;> rfl) hF
  rw [find_id hF, nat_beq_refl] at hF'
  have hT : (a.bytes.take off).length = off := by
    rw [List.length_take]; exact Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ 8) hB)
  have hS : ((spliceBytes a.bytes off rep).drop off).take 8 = rep := by
    unfold spliceBytes
    rw [List.append_assoc, List.drop_left' hT, List.take_left' hR.1]
  refine ⟨_, hF', hL, ?_, hA, ?_⟩
  · change off + 8 ≤ (spliceBytes a.bytes off rep).length
    unfold spliceBytes
    rw [List.length_append, List.length_append, hT, hR.1]
    exact Nat.le_add_right _ _
  · change Good (((spliceBytes a.bytes off rep).drop off).take 8)
    rw [hS]; exact hR

theorem extra_id (xs : List AllocConcExtra) (i : AllocId) : (getExtra xs i).allocId = i := by
  unfold getExtra
  cases e : xs.find? (fun e => Nat.beq e.allocId i) with
  | none => rfl
  | some x => have h := List.find?_some e; exact nat_eq_of_beq h

theorem extra_sync {m : MemoryState} {aid a} (xs : List AllocConcExtra)
    (hF : findAllocation aid m.allocations = some a) :
    getExtra (syncExtrasWithMem m xs) aid = getExtra xs aid := by
  suffices h : ∀ {as : List Allocation}, findAllocation aid as = some a →
      (as.map fun a => getExtra xs a.allocId).find? (fun e => Nat.beq e.allocId aid) =
        some (getExtra xs aid) by
    change (match List.find? (fun e => Nat.beq e.allocId aid) (syncExtrasWithMem m xs) with
      | some (e : AllocConcExtra) => e
      | none => AllocConcExtra.emptyFor aid) = _
    unfold syncExtrasWithMem
    rw [h hF]
  intro as
  induction as with
  | nil => intro h; cases h
  | cons x as ih =>
    intro h
    unfold findAllocation at h
    dsimp only [List.map, List.find?]
    rw [extra_id]
    cases e : Nat.beq x.allocId aid with
    | true => rw [nat_eq_of_beq e]
    | false => rw [e] at h; exact ih h

theorem extra_set (xs : List AllocConcExtra) (E : AllocConcExtra) :
    getExtra (setExtra xs E) E.allocId = E := by
  unfold getExtra setExtra
  dsimp only [List.find?]
  rw [nat_beq_refl]

/-! ## Adding one to eight good bytes -/

abbrev one : ScalarVal := ⟨.i64, false, BitVec.ofNat 128 1⟩

/-- The `computeNext` argument that `evalAtomicFetchRmwConc` builds. -/
noncomputable def addOne (bs : List AllocByte) : Except FaultKind (List AllocByte) :=
  match decodeValV2 profileV2TargetEndian u64 bs with
  | .error k => .error k
  | .ok none => .error .undefined
  | .ok (some (.scalar cur)) =>
    match evalAtomicRmwIntVal .add .i64 false cur one with
    | .error k => .error k
    | .ok next => encodeValV2 profileV2TargetEndian u64 (.scalar next)
  | .ok (some _) => .error .undefined

theorem addOne_ok {bs} (h : Good bs) : ∃ bs', addOne bs = .ok bs' ∧ Good bs' := by
  let ⟨_, sv, _, hD⟩ := h
  have hC := checkVal_scalar_truncateBits .i64 false
    (bvOfInt 128 (decodeScalar sv + decodeScalar one))
  let ⟨bs', hE, hL, hD'⟩ := Anneal.MirSymExec.V2.decodeValV2_encodeValV2_int
    (w := .i64) (s := false) hC
  refine ⟨bs', ?_, hL, _, hC, hD'⟩
  unfold addOne
  rw [hD]
  exact hE

theorem good_of_init {bs raw} (hL : bs.length = 8) (hI : initBytes? bs = some raw) :
    Good bs := by
  have hR : ∀ {bs raw}, initBytes? bs = some raw → raw.length = bs.length := by
    intro bs
    induction bs with
    | nil => intro raw h; cases h; rfl
    | cons b bs ih =>
      intro raw h
      cases b with
      | uninit => cases h
      | init b pr =>
        unfold initBytes? at h
        cases e : initBytes? bs with
        | none => rw [e] at h; cases h
        | some r => rw [e] at h; cases h; exact congrArg Nat.succ (ih e)
  have hLt : natOfLeBytes raw < 2 ^ 64 := by
    have h := natOfLeBytes_lt raw
    rw [hR hI, hL] at h; exact h
  have hT : truncateBits .i64 (BitVec.ofNat 128 (natOfLeBytes raw)) =
      BitVec.ofNat 128 (natOfLeBytes raw) :=
    truncateBits_i64_ofNat_lt hLt
  refine ⟨hL, ⟨.i64, false, BitVec.ofNat 128 (natOfLeBytes raw)⟩, ?_, ?_⟩
  · rw [← hT]; exact checkVal_scalar_truncateBits .i64 false _
  · change decodeVal profileV2TargetEndian u64 bs = _
    unfold decodeVal
    dsimp only [layoutOfTy]
    rw [hL, hI]
    change (match (if (truncateBits .i64 (BitVec.ofNat 128 (natOfLeBytes raw)) !=
          BitVec.ofNat 128 (natOfLeBytes raw)) then
          Except.error FaultKind.unsupported
        else Except.ok (Val.scalar ⟨.i64, false, truncateBits .i64
          (BitVec.ofNat 128 (natOfLeBytes raw))⟩)) with
      | Except.ok v => Except.ok (some v)
      | Except.error k => Except.error k) = _
    rw [hT, ite_bool_false (bne_self_eq_false _)]

/-! ## The atomic read-modify-write -/

section
variable {aid off : Nat} {tid : ThreadId} {s : ConcurrentState} {th : ConcThreadState}

theorem lookup_ok {m : MemoryState} (hM : MemOk aid off m) :
    ∃ a, lookupLiveAllocRange m aid off 8 = some a ∧ Good ((a.bytes.drop off).take 8) := by
  let ⟨a, hF, hL, hB, _, hG⟩ := hM
  refine ⟨a, ?_, hG⟩
  unfold lookupLiveAllocRange
  rw [hF]
  change (if (a.live && Nat.ble (off + 8) a.bytes.length) = true then some a else none) = _
  rw [hL, nat_ble_true hB]; rfl

/-- The effect of one enabled read-modify-write on everything the invariant
mentions. -/
structure RmwPost (aid off : Nat) (s : ConcurrentState) (th : ConcThreadState)
    (old : List AllocByte) (m : MemoryState) (E : AllocConcExtra)
    (th' : ConcThreadState) : Prop where
  old : Good old
  mem : MemOk aid off m
  extra : ExtraOk aid off E
  top : Le (top off (getExtra s.concExtras aid)) (top off E)
  cur : Le (moViewGet th.moCur (aid, off)) (Proof.top off (getExtra s.concExtras aid)) →
    Le (moViewGet th'.moCur (aid, off)) (Proof.top off E)
  fenced : th'.scFenced = th.scFenced
  status : th'.status = th.status

theorem rmw (idx : Nat) (toTs : DenseTime) (hM : MemOk aid off s.mem)
    (hE : ExtraOk aid off (getExtra s.concExtras aid)) :
    applyAtomicRmwOrc11 tid .relaxed aid off 8 idx toTs addOne s th = none ∨
    ∃ old m E th' g, applyAtomicRmwOrc11 tid .relaxed aid off 8 idx toTs addOne s th =
        some (.ok (old, m, setExtra s.concExtras E, th', g)) ∧
      RmwPost aid off s th old m E th' := by
  let ⟨a, hL, hG⟩ := lookup_ok hM
  let ⟨E1, E2, pl, h1, h2, hA, hC, hP, hT⟩ := prepare (tid := tid)
    (hb := th.hbClocks.hbCur) hE hG
  unfold applyAtomicRmwOrc11
  rw [hL]; dsimp only
  rw [h1]; dsimp only
  rw [h2]; dsimp only
  cases hi : listGet? pl.msgs idx with
  | none => exact .inl rfl
  | some msg =>
    dsimp only
    cases DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs with
    | false => exact .inl rfl
    | true =>
    cases DenseTime.lt msg.toTs toTs with
    | false => exact .inl rfl
    | true =>
    cases disjointFromPool msg.toTs toTs pl.msgs with
    | false => exact .inl rfl
    | true =>
    have hOld := hP.2.2.2 msg (get_mem hi)
    let ⟨nb, hN, hNG⟩ := addOne_ok hOld
    refine .inr ?_
    rw [hN]
    let new := (commitAtomicRmwMsg .relaxed aid off 8 toTs msg nb s.mem E2 pl s.sGlobalSc th)
    let n : AtomicMsgInterval :=
      { fromTs := msg.toTs, toTs := toTs, bytes := nb
        relMoView := moViewJoin msg.relMoView th.moRel
        relHbClock := hbJoin msg.relHbClock th.hbClocks.hbFenceRel
        sRel := moViewJoin msg.sRel th.sHbRel }
    let pl' : AtomicPoolEntry := { pl with msgs := pl.msgs ++ [n] }
    have hP' : PoolOk off pl' := by
      refine ⟨hP.1, hP.2.1, fun h => ?_, fun m hm => ?_⟩
      · cases (List.append_eq_nil_iff.mp h).2
      · cases List.mem_append.mp hm with
        | inl h => exact hP.2.2.2 m h
        | inr h =>
          cases h with
          | head => exact hNG
          | tail _ h => cases h
    have hTop : top off (bumpHighWaterRange (setPool E2 pl') off 8 toTs) =
        maxPoolToTs pl'.msgs := by
      unfold top; rw [find_setPool hP'.1 hP'.2.1]
    have hle : Le (top off (getExtra s.concExtras aid)) (maxPoolToTs pl'.msgs) :=
      le_trans hT (pool_le_append n pl.msgs)
    refine ⟨msg.bytes, new.1, bumpHighWaterRange (setPool E2 pl') off 8 toTs,
      new.2.2.1, new.2.2.2, ?_, hOld, ?_, setPool_ok hA hC hP', ?_, fun h => ?_, rfl, rfl⟩
    · change (if (!Nat.beq nb.length 8) = true then _ else _) = _
      rw [hNG.1]; rfl
    · change MemOk aid off (if DenseTime.lt (maxPoolToTs pl.msgs) toTs = true then
        updateAllocBytes s.mem aid off nb else s.mem)
      cases DenseTime.lt (maxPoolToTs pl.msgs) toTs with
      | true => exact update_ok hM hNG
      | false => exact hM
    · rw [hTop]; exact hle
    · rw [hTop]
      exact view_set (le_pool (m := n) (List.mem_append.mpr (.inr (.head _)))) _
        (le_trans h hle)

/-- An unblocked thread can always read the newest message. -/
theorem rmw_enabled (hM : MemOk aid off s.mem)
    (hE : ExtraOk aid off (getExtra s.concExtras aid))
    (hcur : Le (moViewGet th.moCur (aid, off)) (top off (getExtra s.concExtras aid))) :
    ∃ idx toTs, applyAtomicRmwOrc11 tid .relaxed aid off 8 idx toTs addOne s th ≠ none := by
  let ⟨a, hL, hG⟩ := lookup_ok hM
  let ⟨E1, E2, pl, h1, h2, _, _, hP, hT⟩ := prepare (tid := tid)
    (hb := th.hbClocks.hbCur) hE hG
  let ⟨i, msg, hi, hm⟩ := pool_top pl.msgs hP.2.2.1
  let ⟨nb, hN, hNG⟩ := addOne_ok (hP.2.2.2 msg (get_mem hi))
  refine ⟨i, DenseTime.stepRight msg.toTs, ?_⟩
  unfold applyAtomicRmwOrc11
  rw [hL]; dsimp only
  rw [h1]; dsimp only
  rw [h2]; dsimp only
  rw [hi]; dsimp only
  rw [hm, le_total (le_trans hcur hT), lt_step, disjoint_top]
  rw [hN]
  intro h
  change (if (!Nat.beq nb.length 8) = true then _ else some _) = none at h
  rw [hNG.1] at h
  cases h

end

/-! ## One thread's program points -/

noncomputable abbrev P : Program := Captured.program
abbrev at64 : MirTy := .atomic u64
abbrev D : LocalSlot := .dead
abbrev N : LocalSlot := .immediate none
abbrev S (v : Val) : LocalSlot := .immediate (some v)
abbrev U : LocalSlot := S .unit
abbrev E : LocalSlot := S (.enumVal
  { id := 3149635540, discrWidth := .isize, discrSigned := true
    tagRepr := .scalar .i8 false, discriminants := [0, 1, 2, 3, 4] } 0)

abbrev fr (b i : Nat) (l : List LocalSlot) : FrameState :=
  { defId := 0, blockIdx := b, stmtIdx := i, locals := l }

inductive PC (p : PtrVal) : FrameState → Prop
  | a0 : PC p (fr 0 0 [U, S (.ptr p), D, D, D])
  | a1 : PC p (fr 0 1 [U, S (.ptr p), N, D, D])
  | a2 : PC p (fr 0 2 [U, S (.ptr p), N, N, D])
  | a3 : PC p (fr 0 3 [U, S (.ptr p), N, S (.ptr p), D])
  | a4 : PC p (fr 0 4 [U, S (.ptr p), N, S (.ptr p), N])
  | a5 : PC p (fr 0 5 [U, S (.ptr p), N, S (.ptr p), E])
  | b0 (v) : PC p (fr 1 0 [U, S (.ptr p), S v, N, N])
  | b1 (v) : PC p (fr 1 1 [U, S (.ptr p), S v, N, D])
  | b2 (v) : PC p (fr 1 2 [U, S (.ptr p), S v, D, D])
  | b3 : PC p (fr 1 3 [U, S (.ptr p), D, D, D])
  | b4 : PC p (fr 1 4 [U, S (.ptr p), D, D, D])

/-- The state after a non-atomic step: only the thread's frames, status, and
own clock change. -/
noncomputable def next (s : ConcurrentState) (tid : Nat) (th : ConcThreadState)
    (fs : List FrameState) (st : ConcThreadStatus) : ConcurrentState :=
  { s with
    concExtras := syncExtrasWithMem s.mem s.concExtras
    threads := Trusted.Concurrency.listSet s.threads tid
      (tickThreadHb (settleWaitEpisode { th with frames := fs, status := st })) }

theorem ref_ok {aid m} {p : PtrVal} (hA : p.allocId = some aid)
    (hM : MemOk aid p.offsetBytes.toNat m) :
    refValidInMem m .shared at64 (.ptr p) = .ok () := by
  let ⟨a, hF, hL, hB, hAl, _⟩ := hM
  rw [refValidInMem_ptr_eq m .shared at64 p rfl]
  unfold refPtrBody
  dsimp only
  rw [show layoutOfTyV2 at64 = some ⟨8, 3⟩ from rfl, hA]
  dsimp only
  rw [hF]
  dsimp only
  rw [hL, show isInBounds a p.offsetBytes.toNat 8 = true from nat_ble_true hB, hAl]
  rfl

/-- The reference is a well-formed 64-bit pointer value. -/
abbrev PtrOk (p : PtrVal) : Prop := checkValV2 (.ptr p) (.ref .shared at64) = true

theorem write_local {l l' : List LocalSlot} {m id ty v old} (hC : checkValV2 v ty = true)
    (hG : Trusted.MirSemantics.getElem? l id = some (.immediate old))
    (hS : setElem? l id (.immediate (some v)) = some l') :
    writePlaceDestV2 l m (.local id) ty v = .ok (l', m) := by
  unfold writePlaceDestV2
  rw [hC]
  dsimp only
  rw [hG, hS]; rfl

theorem gate {α : Type} (mixed : Bool) (c : Option (Except FaultKind α)) :
    scGate mixed false c c = c := by
  unfold scGate
  rw [Bool.and_false]
  cases c <;> cases mixed <;> rfl

/-- Statement 2, `_3 = &(*_1)`: the only non-atomic step that looks at memory. -/
theorem step_ref {aid s tid th} {p : PtrVal} (hW : PtrOk p) (hA : p.allocId = some aid)
    (hM : MemOk aid p.offsetBytes.toNat s.mem) (hst : th.status = .active)
    (hf : th.frames = [fr 0 2 [U, S (.ptr p), N, N, D]]) :
    evalNonAtomicConcStepV2 P tid s th =
      .step (next s tid th [fr 0 3 [U, S (.ptr p), N, S (.ptr p), D]] .active) := by
  have hR := evalRefRvalueV2_deref_ok (bodyLocals := Captured.body_0.locals)
    (locals := [U, S (.ptr p), N, N, D]) (mem := s.mem) (lid := 1)
    (srcMut := .shared) (reqMut := .shared) (pt := at64) (v := .ptr p)
    (vtables := []) rfl rfl rfl (ref_ok hA hM)
  have hAcc : stepAccessesV2 P Captured.body_0 (fr 0 2 [U, S (.ptr p), N, N, D]) []
      s.mem = .ok [] := by
    change Except.ok ((([] ++ []) ++ (match evalRefRvalueV2 Captured.body_0.locals
      [U, S (.ptr p), N, N, D] s.mem (.ref .shared at64) .shared ⟨1, [.deref]⟩ with
      | .ok (v, _, mem1) => refValAccesses mem1 (.ref .shared at64) v
      | .error _ => [])) ++ []) = _
    rw [hR]; rfl
  have hStep := evalStepV2_assign_local (p := P) (body := Captured.body_0)
    (defId := 0) (b := 0) (i := 2) (l := [U, S (.ptr p), N, N, D])
    (cm := s.callerMem) (m := s.mem) (lid := 3) (ty := .ref .shared at64) (v := .ptr p)
    (l2 := [U, S (.ptr p), N, S (.ptr p), D]) (m2 := s.mem)
    rfl rfl rfl rfl hR (write_local hW rfl rfl)
  cases th
  cases hst; cases hf
  unfold evalNonAtomicConcStepV2
  dsimp only
  rw [show Trusted.MirSemantics.getElem? P.bodies 0 = some Captured.body_0 from rfl]
  dsimp only
  rw [hAcc]
  change (match evalStepV2 P (stateV2 (frameV2 0 0 2 [U, S (.ptr p), N, N, D])
    s.callerMem s.mem) with
    | .fault k => _
    | .done out => _
    | .step seqNext => _) = _
  rw [hStep]; rfl

/-- Every non-atomic step succeeds and moves to the next program point. -/
theorem step_na {aid s tid th f} {p : PtrVal} (hW : PtrOk p) (hA : p.allocId = some aid)
    (hM : MemOk aid p.offsetBytes.toNat s.mem) (hst : th.status = .active)
    (hf : th.frames = [f]) (hP : PC p f) :
    f = fr 0 5 [U, S (.ptr p), N, S (.ptr p), E] ∨
    (∃ f', PC p f' ∧
      evalNonAtomicConcStepV2 P tid s th = .step (next s tid th [f'] .active)) ∨
    ∃ o, evalNonAtomicConcStepV2 P tid s th = .step (next s tid th [] (.finished o)) := by
  cases hP with
  | a5 => exact .inl rfl
  | a2 => exact .inr (.inl ⟨_, .a3, step_ref hW hA hM hst hf⟩)
  | b4 => cases th; cases hst; cases hf; exact .inr (.inr ⟨_, rfl⟩)
  | a0 => cases th; cases hst; cases hf; exact .inr (.inl ⟨_, .a1, rfl⟩)
  | a1 => cases th; cases hst; cases hf; exact .inr (.inl ⟨_, .a2, rfl⟩)
  | a3 => cases th; cases hst; cases hf; exact .inr (.inl ⟨_, .a4, rfl⟩)
  | a4 => cases th; cases hst; cases hf; exact .inr (.inl ⟨_, .a5, rfl⟩)
  | b0 v => cases th; cases hst; cases hf; exact .inr (.inl ⟨_, .b1 v, rfl⟩)
  | b1 v => cases th; cases hst; cases hf; exact .inr (.inl ⟨_, .b2 v, rfl⟩)
  | b2 v => cases th; cases hst; cases hf; exact .inr (.inl ⟨_, .b3, rfl⟩)
  | b3 => cases th; cases hst; cases hf; exact .inr (.inl ⟨_, .b4, rfl⟩)

theorem try_atomic {s tid th act} {p : PtrVal} (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active)
    (hf : th.frames = [fr 0 5 [U, S (.ptr p), N, S (.ptr p), E]]) :
    tryConcStepV2 P s ⟨tid, act⟩ =
      evalAtomicFetchRmwConc .add tid Captured.body_0
        (fr 0 5 [U, S (.ptr p), N, S (.ptr p), E]) s th act
        [U, S (.ptr p), N, N, N] s.mem [] ⟨2, []⟩ (some 1) u64 u64 p u64 (.scalar one)
        (.enumVal { id := 3149635540, discrWidth := .isize, discrSigned := true
                    tagRepr := .scalar .i8 false, discriminants := [0, 1, 2, 3, 4] } 0) := by
  unfold tryConcStepV2
  rw [hth]; dsimp only
  rw [hst]; dsimp only
  rw [hf]; rfl

/-- The scheduler's attempt at the atomic step, in terms of the timestamped
memory operation. -/
theorem try_rmw {aid s tid th i t fts sp} {p : PtrVal} (hA : p.allocId = some aid)
    (hM : MemOk aid p.offsetBytes.toNat s.mem)
    (hth : listGet? s.threads tid = some th) (hst : th.status = .active)
    (hf : th.frames = [fr 0 5 [U, S (.ptr p), N, S (.ptr p), E]])
    (hF : (scAnyFenced s.threads || th.scFenced) = false) :
    (applyAtomicRmwOrc11 tid .relaxed aid p.offsetBytes.toNat 8 i t addOne s th = none →
      tryConcStepV2 P s ⟨tid, .atomicSelect i fts t sp⟩ = none) ∧
    ∀ old m ex th' g,
      applyAtomicRmwOrc11 tid .relaxed aid p.offsetBytes.toNat 8 i t addOne s th =
        some (.ok (old, m, ex, th', g)) → Good old →
      ∃ v, tryConcStepV2 P s ⟨tid, .atomicSelect i fts t sp⟩ = some (.step { s with
        mem := m
        concExtras := syncExtrasWithMem m ex
        threads := Trusted.Concurrency.listSet s.threads tid
          (tickThreadHb { th' with frames := [fr 1 0 [U, S (.ptr p), S v, N, N]] })
        sGlobalSc := g }) := by
  have hG : applyAtomicRmwGated tid .relaxed aid p.offsetBytes.toNat 8 i t addOne s th =
      applyAtomicRmwOrc11 tid .relaxed aid p.offsetBytes.toNat 8 i t addOne s th := by
    unfold applyAtomicRmwGated
    rw [hF]
    exact gate _ _
  have hE : tryConcStepV2 P s ⟨tid, .atomicSelect i fts t sp⟩ =
      (match applyAtomicRmwGated tid .relaxed aid p.offsetBytes.toNat 8 i t addOne s th with
      | none => none
      | some (.error k) => some (.fault k)
      | some (.ok (oldBs, mem2, ex2, th', sGlobalSc')) =>
        match decodeValV2 profileV2TargetEndian u64 oldBs with
        | .error k => some (.fault k)
        | .ok none => some (.fault .undefined)
        | .ok (some curVal) =>
          some (finishAtomicConcStepV2 tid Captured.body_0
            (fr 0 5 [U, S (.ptr p), N, S (.ptr p), E]) s th [U, S (.ptr p), N, N, N]
            [] ⟨2, []⟩ (some 1) curVal mem2 ex2 th' sGlobalSc')) := by
    rw [try_atomic hth hst hf]
    unfold evalAtomicFetchRmwConc
    change (match refValidInMem s.mem .shared at64 (.ptr p), p.allocId, some (⟨8, 3⟩ : LayoutData) with
      | .error k, _, _ => _
      | .ok (), none, _ => _
      | .ok (), _, none => _
      | .ok (), some aid, some lay => _) = _
    rw [ref_ok hA hM, hA]; rfl
  rw [hE, hG]
  refine ⟨fun h => by rw [h], fun old m ex th' g h hOld => ?_⟩
  let ⟨_, sv, hC, hD⟩ := hOld
  refine ⟨.scalar sv, ?_⟩
  rw [h]; dsimp only
  rw [hD]; dsimp only
  have hW : writeCallResultV2 Captured.body_0 (fr 0 5 [U, S (.ptr p), N, S (.ptr p), E]) m
      [U, S (.ptr p), N, N, N] ⟨2, []⟩ (.scalar sv) (some 1) =
      .ok (fr 1 0 [U, S (.ptr p), S (.scalar sv), N, N], m, []) := by
    have h : writePlaceDestV2 [U, S (.ptr p), N, N, N] m (.local 2) u64 (.scalar sv) =
        .ok ([U, S (.ptr p), S (.scalar sv), N, N], m) := write_local hC rfl rfl
    change (match writePlaceDestV2 [U, S (.ptr p), N, N, N] m (.local 2) u64 (.scalar sv) with
      | .error k => _
      | .ok (locals2, mem2) => _) = _
    rw [h]; rfl
  unfold finishAtomicConcStepV2
  dsimp only [applyMemAccesses]
  rw [hW, hf]; rfl

/-! ## The invariant, for any number of threads -/

/-- A thread is at a known program point or finished, never ran a `SeqCst`
fence, and has not observed a timestamp beyond the newest message `M`. -/
def ThreadOk (p : PtrVal) (addr : AllocAddr) (M : DenseTime) (t : ConcThreadState) : Prop :=
  t.scFenced = false ∧ Le (moViewGet t.moCur addr) M ∧
    ((t.status = .active ∧ ∃ f, t.frames = [f] ∧ PC p f) ∨ ∃ o, t.status = .finished o)

structure Inv (p : PtrVal) (aid : AllocId) (s : ConcurrentState) : Prop where
  mem : MemOk aid p.offsetBytes.toNat s.mem
  extra : ExtraOk aid p.offsetBytes.toNat (getExtra s.concExtras aid)
  threads : ∀ j t, listGet? s.threads j = some t →
    ThreadOk p (aid, p.offsetBytes.toNat)
      (top p.offsetBytes.toNat (getExtra s.concExtras aid)) t

theorem settle_same (th : ConcThreadState) :
    (settleWaitEpisode th).scFenced = th.scFenced ∧
    (settleWaitEpisode th).moCur = th.moCur ∧
    (settleWaitEpisode th).status = th.status ∧
    (settleWaitEpisode th).frames = th.frames := by
  unfold settleWaitEpisode
  cases th.waitEpisodeDepth with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some d =>
    dsimp only
    cases Nat.blt th.frames.length d <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem mem_get : ∀ {α} {xs : List α} {x}, x ∈ xs → ∃ i, listGet? xs i = some x
  | _, _ :: _, _, .head _ => ⟨0, rfl⟩
  | _, _ :: _, _, .tail _ h => let ⟨i, hi⟩ := mem_get h; ⟨i + 1, hi⟩

section
variable {p : PtrVal} {aid : AllocId} {s : ConcurrentState}

theorem Inv.unfenced (I : Inv p aid s) : scAnyFenced s.threads = false :=
  List.any_eq_false.mpr fun x hx h => by
    let ⟨i, hi⟩ := mem_get hx
    rw [(I.threads i x hi).1] at h; cases h

theorem Inv.next (I : Inv p aid s) {tid th fs st} (hth : listGet? s.threads tid = some th)
    (h : (st = .active ∧ ∃ f, fs = [f] ∧ PC p f) ∨ ∃ o, st = .finished o) :
    Inv p aid (next s tid th fs st) := by
  let ⟨a, hF, _⟩ := I.mem
  have hX : getExtra (Proof.next s tid th fs st).concExtras aid = getExtra s.concExtras aid :=
    extra_sync _ hF
  refine ⟨I.mem, by rw [hX]; exact I.extra, fun j t ht => ?_⟩
  rw [hX]
  cases get_set ht with
  | inr ht => exact I.threads j t ht
  | inl ht =>
    subst ht
    let ⟨h1, h2, _⟩ := I.threads tid th hth
    let ⟨e1, e2, e3, e4⟩ := settle_same { th with frames := fs, status := st }
    refine ⟨e1.trans h1, ?_, ?_⟩
    · change Le (moViewGet (settleWaitEpisode _).moCur _) _
      rw [e2]; exact h2
    · change ((settleWaitEpisode _).status = _ ∧ ∃ f, (settleWaitEpisode _).frames = _ ∧ _) ∨
        ∃ o, (settleWaitEpisode _).status = _
      rw [e3, e4]; exact h

/-- At a non-atomic program point, exactly the `stepNormal` choice is enabled. -/
theorem try_na {tid th f} (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active) (hf : th.frames = [f]) (hP : PC p f)
    (hne : f ≠ fr 0 5 [U, S (.ptr p), N, S (.ptr p), E]) (act : ConcThreadAction) :
    tryConcStepV2 P s ⟨tid, act⟩ = match act with
      | .stepNormal => some (evalNonAtomicConcStepV2 P tid s th)
      | .atomicSelect _ _ _ _ => none := by
  unfold tryConcStepV2
  rw [hth]; dsimp only
  rw [hst]; dsimp only
  rw [hf]
  cases hP <;> first
    | exact absurd rfl hne
    | (cases act <;> rfl)

theorem try_sound (I : Inv p aid s) (hW : PtrOk p) (hA : p.allocId = some aid)
    {tid act r} (h : tryConcStepV2 P s ⟨tid, act⟩ = some r) :
    ∃ s', r = .step s' ∧ Inv p aid s' := by
  cases hth : listGet? s.threads tid with
  | none => unfold tryConcStepV2 at h; rw [hth] at h; cases h
  | some th =>
    let ⟨h1, h2, h3⟩ := I.threads tid th hth
    cases h3 with
    | inr h3 =>
      let ⟨o, ho⟩ := h3
      unfold tryConcStepV2 at h; rw [hth] at h; dsimp only at h; rw [ho] at h; cases h
    | inl h3 =>
    let ⟨hst, f, hf, hP⟩ := h3
    cases step_na (tid := tid) hW hA I.mem hst hf hP with
    | inr hs =>
      have hne : f ≠ fr 0 5 [U, S (.ptr p), N, S (.ptr p), E] := by
        intro e; subst e
        cases hs with
        | inl hs => let ⟨_, _, e⟩ := hs; cases th; cases hst; cases hf; cases e
        | inr hs => let ⟨_, e⟩ := hs; cases th; cases hst; cases hf; cases e
      rw [try_na hth hst hf hP hne] at h
      cases act with
      | atomicSelect _ _ _ _ => cases h
      | stepNormal =>
        cases h
        cases hs with
        | inl hs => let ⟨f', hP', e⟩ := hs; exact ⟨_, e, I.next hth (.inl ⟨rfl, f', rfl, hP'⟩)⟩
        | inr hs => let ⟨o, e⟩ := hs; exact ⟨_, e, I.next hth (.inr ⟨o, rfl⟩)⟩
    | inl hs =>
      subst hs
      cases act with
      | stepNormal =>
        rw [try_atomic hth hst hf] at h
        unfold evalAtomicFetchRmwConc at h
        change (match refValidInMem s.mem .shared at64 (.ptr p), p.allocId,
            some (⟨8, 3⟩ : LayoutData) with
          | .error k, _, _ => _
          | .ok (), none, _ => _
          | .ok (), _, none => _
          | .ok (), some aid, some lay => _) = _ at h
        rw [ref_ok hA I.mem, hA] at h; cases h
      | atomicSelect i fts t sp =>
        have hF : (scAnyFenced s.threads || th.scFenced) = false := by
          rw [I.unfenced, h1]; rfl
        let ⟨hN, hS⟩ := try_rmw (i := i) (t := t) (fts := fts) (sp := sp) hA I.mem hth hst hf hF
        cases rmw (tid := tid) (th := th) i t I.mem I.extra with
        | inl e => rw [hN e] at h; cases h
        | inr e =>
          let ⟨old, m, X, th', g, e, R⟩ := e
          let ⟨v, hv⟩ := hS old m _ th' g e R.old
          rw [hv] at h; cases h
          refine ⟨_, rfl, ?_⟩
          let ⟨a, hFa, _⟩ := R.mem
          have hX : getExtra (syncExtrasWithMem m (setExtra s.concExtras X)) aid = X := by
            rw [extra_sync _ hFa]
            have h := extra_set s.concExtras X
            rw [R.extra.1] at h; exact h
          refine ⟨R.mem, by dsimp only; rw [hX]; exact R.extra, fun j u hu => ?_⟩
          dsimp only
          rw [hX]
          cases get_set hu with
          | inr hu =>
            let ⟨k1, k2, k3⟩ := I.threads j u hu
            exact ⟨k1, le_trans k2 R.top, k3⟩
          | inl hu =>
            subst hu
            exact ⟨R.fenced.trans h1, R.cur h2, .inl ⟨R.status.trans hst, _, rfl, .b0 v⟩⟩

/-- No active thread is ever stuck. -/
theorem enabled (I : Inv p aid s) (hA : p.allocId = some aid)
    {tid th} (hth : listGet? s.threads tid = some th) (hst : th.status = .active) :
    HasEnabledConcAction (tryConcStepV2 P) s tid := by
  let ⟨h1, h2, h3⟩ := I.threads tid th hth
  cases h3 with
  | inr h3 => let ⟨o, ho⟩ := h3; rw [hst] at ho; cases ho
  | inl h3 =>
  let ⟨_, f, hf, hP⟩ := h3
  by_cases hne : f = fr 0 5 [U, S (.ptr p), N, S (.ptr p), E]
  · subst hne
    have hF : (scAnyFenced s.threads || th.scFenced) = false := by
      rw [I.unfenced, h1]; rfl
    let ⟨i, t, hn⟩ := rmw_enabled (tid := tid) (th := th) I.mem I.extra h2
    cases rmw (tid := tid) (th := th) i t I.mem I.extra with
    | inl e => exact absurd e hn
    | inr e =>
      let ⟨old, m, X, th', g, e, R⟩ := e
      let ⟨v, hv⟩ := (try_rmw (i := i) (t := t) (fts := .bot) (sp := false)
        hA I.mem hth hst hf hF).2 old m _ th' g e R.old
      exact ⟨.atomicSelect i .bot t false, by rw [hv]; rfl⟩
  · exact ⟨.stepNormal, by rw [try_na hth hst hf hP hne]; rfl⟩

theorem wellFormed (I : Inv p aid s) (hW : PtrOk p) (hA : p.allocId = some aid) :
    ConcWellFormedFromV2 P s := by
  have step : ∀ {s r}, Inv p aid s → ConcStepV2 P s r → ∃ s', r = .step s' ∧ Inv p aid s' := by
    intro s r I h
    let ⟨⟨tid, act⟩, hV, hE⟩ := h
    cases hV with
    | inr hV =>
      let ⟨th, hth, hst, hn, _⟩ := hV
      exact absurd (enabled I hA hth hst) hn
    | inl hV =>
      cases e : tryConcStepV2 P s ⟨tid, act⟩ with
      | none => rw [e] at hV; cases hV
      | some r' =>
        unfold evalConcChoiceCore at hE
        rw [e] at hE; cases hE
        exact try_sound I hW hA e
  have reach : ∀ {s'}, ConcReachesV2 P s s' → Inv p aid s' := by
    intro s' hR
    induction hR with
    | refl => exact I
    | tail _ h ih => let ⟨_, e, I'⟩ := step ih h; cases e; exact I'
  intro s' hR k hk
  let ⟨_, e, _⟩ := step (reach hR) hk
  cases e

end

/-! ## The claim -/

noncomputable abbrev ent (p : PtrVal) : ConcThreadEntry := ⟨0, Captured.body_0, [.ptr p]⟩

theorem resolve (p : PtrVal) : ∀ n tid,
    resolveConcEntries P (fun _ => 0) tid (List.replicate n [.ptr p]) =
      some (List.replicate n (ent p))
  | 0, _ => rfl
  | n + 1, tid => by
    change (match resolveConcEntries P (fun _ => 0) (tid + 1) (List.replicate n [.ptr p]) with
      | none => none
      | some tl => some (ent p :: tl)) = _
    rw [resolve p n]; rfl

theorem admitted (p : PtrVal) : ∀ n, concEntriesAdmittedV2 P (List.replicate n (ent p)) = true
  | 0 => rfl
  | n + 1 => by
    change (concEntryBodyAdmittedV2 P Captured.body_0 && concEntriesAdmittedV2 P _) = true
    rw [admitted p n]; rfl

theorem init_thread (p : PtrVal) : ∀ n tid j t,
    listGet? (initConcThreadsAux tid (concEntryFrames (List.replicate n (ent p)))) j = some t →
    ∃ i, t = initConcThreadState i [fr 0 0 [U, S (.ptr p), D, D, D]]
  | 0, _, _, _, h => by cases h
  | _ + 1, tid, 0, _, h => by cases h; exact ⟨tid, rfl⟩
  | n + 1, tid, j + 1, t, h => init_thread p n (tid + 1) j t h

theorem mem_init {cm : CallerMemory} {p : PtrVal} (hI : Spec.Initialized cm p)
    (hR : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared at64) (.ptr p) = true) :
    ∃ aid, p.allocId = some aid ∧ MemOk aid p.offsetBytes.toNat (entryMemoryWithCaller cm) := by
  let ⟨aid, a, raw, hA, hF, hraw⟩ := hI
  change (match refValidInMem (entryMemoryWithCaller cm) .shared at64 (.ptr p) with
    | .ok () => true | .error _ => false) = true at hR
  rw [refValidInMem_ptr_eq _ .shared at64 p rfl] at hR
  unfold refPtrBody at hR
  dsimp only at hR
  rw [show layoutOfTyV2 at64 = some ⟨8, 3⟩ from rfl, hA] at hR
  dsimp only at hR
  rw [show findAllocation aid (entryMemoryWithCaller cm).allocations = some a from hF] at hR
  dsimp only at hR
  cases hL : a.live with
  | false => rw [hL] at hR; cases hR
  | true =>
  cases hB : isInBounds a p.offsetBytes.toNat 8 with
  | false => rw [hL, hB] at hR; cases hR
  | true =>
  cases hAl : isAligned a p.offsetBytes.toNat 3 with
  | false => rw [hL, hB, hAl] at hR; cases hR
  | true =>
  have hB' : p.offsetBytes.toNat + 8 ≤ a.bytes.length := Nat.le_of_ble_eq_true hB
  refine ⟨aid, hA, a, hF, hL, hB', hAl, good_of_init ?_ hraw⟩
  rw [List.length_take, List.length_drop]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hB'))

theorem verify : Expected.claim := by
  refine ⟨⟨rfl, .head _⟩, rfl, fun n hn cm argss _ hpre => ?_, ?_⟩
  · let ⟨p, hargs, hI⟩ := hpre
    subst hargs
    refine ⟨List.replicate n (ent p), resolve p n 0, admitted p n, fun hv => ?_⟩
    have hv := hv.2
    dsimp only [Spec.specs] at hv
    rw [resolve p n 0] at hv
    let ⟨hCM, hMatch, _, _, hRefs, _⟩ := hv
    cases n with
    | zero => cases hn
    | succ n =>
    have hW : PtrOk p := Anneal.InitLemmas.bool_and_left
      (Anneal.InitLemmas.bool_and_left hMatch)
    let ⟨aid, hA, hM⟩ := mem_init hI (Anneal.InitLemmas.bool_and_left hRefs)
    let ⟨a, hF, _⟩ := hM
    have hX : getExtra (syncExtrasWithMem (entryMemoryWithCaller cm) []) aid =
      AllocConcExtra.emptyFor aid := extra_sync [] hF
    refine ⟨_, ?_, wellFormed (p := p) (aid := aid) (s :=
      { mem := entryMemoryWithCaller cm, callerMem := cm
        concExtras := syncExtrasWithMem (entryMemoryWithCaller cm) []
        threads := initConcThreadsAux 0 (concEntryFrames (List.replicate (n + 1) (ent p)))
        sGlobalSc := [], futexTable := [] }) ⟨hM, ?_, fun j t ht => ?_⟩ hW hA⟩
    · unfold initConcStateV2 initConcStateCore
      rw [hCM]; rfl
    · dsimp only
      rw [hX]
      exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, fun _ h => by cases h⟩, fun _ h => by cases h⟩
    · let ⟨i, hi⟩ := init_thread p _ _ _ _ ht
      subst hi
      exact ⟨rfl, bot_le _, .inl ⟨rfl, _, rfl, .a0⟩⟩
  · let cm : CallerMemory := ⟨[{ allocId := 2, alignLog2 := 3, mutability := .mut
                                 bytes := List.replicate 8 (.init 0) }]⟩
    let p : PtrVal := ⟨some 2, 0, .isize⟩
    exact ⟨1, Nat.le_refl 1, cm, [[.ptr p]], ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      p, rfl, 2, _, _, rfl, rfl, rfl⟩

/-! ## `Spec.Initialized` cannot be dropped -/

/-- Fault reached by thread 0 on the choices `acts`, if any. -/
noncomputable def run : List ConcThreadAction → ConcurrentState → Option FaultKind
  | [], _ => none
  | a :: as, s =>
    match tryConcStepV2 P s ⟨0, a⟩ with
    | some (.step s') => run as s'
    | some (.fault k) => some k
    | _ => none

/-- A valid `&AtomicU64` may point to uninitialized bytes in this semantics,
and one thread that calls `inc_count` on it reaches undefined behavior. -/
theorem uninit_faults : ∃ cm p s,
    ValidConcurrentEntryArgsV2 P (Spec.specs.harness 1 (Nat.le_refl 1)) cm [[.ptr p]] ∧
      initConcStateV2 cm [ent p] = .ok s ∧
      run [.stepNormal, .stepNormal, .stepNormal, .stepNormal, .stepNormal,
        .atomicSelect 0 .bot (.pos (.right .mid)) false] s = some .undefined :=
  ⟨⟨[{ allocId := 2, alignLog2 := 3, mutability := .mut
       bytes := List.replicate 8 .uninit }]⟩, ⟨some 2, 0, .isize⟩, _,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

end Proof
