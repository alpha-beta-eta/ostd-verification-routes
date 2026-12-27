-- External functions (trusted models), filled in from FunsExternal_Template.lean.
module
public import Aeneas
public import RangeLock.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
open range_lock

/-- One step of `position`: call `next`; on an item for which the predicate
    holds return the counter, otherwise add 1 (checked) and go on. -/
def positionBody
  {Self : Type _} {P : Type _} {Item : Type _}
  (inst : core.iter.traits.iterator.Iterator Self Item)
  (f : core.ops.function.FnMut P Item Bool) :
  Self × P × Std.Usize →
  Result (ControlFlow (Self × P × Std.Usize) ((Option Std.Usize) × Self)) :=
  fun (it, p, i) => do
    let (o, it1) ← inst.next it
    match o with
    | none => ok (done (none, it1))
    | some x =>
      let (b, p1) ← f.call_mut p x
      if b then ok (done (some i, it1))
      else
        let i1 ← i + 1#usize
        ok (cont (it1, p1, i1))

/-- `Iterator::position` (default). -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::position"]
def core.iter.traits.iterator.Iterator.position.default
  {Self : Type _} {P : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutPTupleClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) (self : Self) (p : P) :
  Result ((Option Std.Usize) × Self) :=
  loop (positionBody IteratorInst opsfunctionFnMutPTupleClause0_ItemBoolInst)
    (self, p, 0#usize)

/-- `Iterator::skip`: `Skip::new(self, n)`. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::skip"]
def core.iter.traits.iterator.Iterator.skip.default
  {Self : Type _} {Clause0_Item : Type _} (_IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (self : Self) (n : Std.Usize) : Result (core.iter.adapters.skip.Skip Self) :=
  ok { iter := self, n }

/-- `Iterator::nth`: drop `n` items (stop at the first `None`), then `next`. -/
def core.iter.traits.iterator.Iterator.nth_model
  {I : Type _} {Item : Type _} (inst : core.iter.traits.iterator.Iterator I Item)
  (it : I) : Nat → Result ((Option Item) × I)
  | 0 => inst.next it
  | n + 1 => do
    let (o, it) ← inst.next it
    match o with
    | none => ok (none, it)
    | some _ => core.iter.traits.iterator.Iterator.nth_model inst it n

/-- `Skip::next`: `if n > 0 { iter.nth(take(&mut n)) } else { iter.next() }`. -/
@[rust_fun
  "core::iter::adapters::skip::{core::iter::traits::iterator::Iterator<core::iter::adapters::skip::Skip<@I>, @Clause0_Item>}::next"]
def core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next
  {I : Type _} {Clause0_Item : Type _} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator I Clause0_Item)
  (self : core.iter.adapters.skip.Skip I) :
  Result ((Option Clause0_Item) × (core.iter.adapters.skip.Skip I)) := do
  let (o, iter) ← core.iter.traits.iterator.Iterator.nth_model
    traitsiteratorIteratorInst self.iter self.n.val
  ok (o, { iter, n := 0#usize })

/-- `slice::Iter::position`: same loop as the default method. -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::position"]
def
  core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
  {T : Type _} {P : Type _} (opsfunctionFnMutPTupleSharedATBoolInst :
  core.ops.function.FnMut P T Bool) (self : core.slice.iter.Iter T) (p : P) :
  Result ((Option Std.Usize) × (core.slice.iter.Iter T)) :=
  core.iter.traits.iterator.Iterator.position.default
    (core.iter.traits.iterator.IteratorSliceIter T)
    opsfunctionFnMutPTupleSharedATBoolInst self p

/-- `Vec::remove`: panics if `index >= len`, otherwise returns the element and
    shifts the tail left by one. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::remove"]
def alloc.vec.Vec.remove
  {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) (i : Std.Usize) :
  Result (T × (alloc.vec.Vec T)) :=
  if h : i.val < v.val.length then
    ok (v.val[i.val], alloc.vec.Vec.from (v.val.eraseIdx i.val)
      (by have := v.property; have := List.length_eraseIdx_le v.val i.val; omega))
  else fail .panic
