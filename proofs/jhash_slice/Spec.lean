prelude
import Init.Data.BitVec.Basic
import Init.Data.List.BasicAux
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-! `+`, `-`, `^^^`, `<<<` on `BitVec 32` are the wrapping operations on `u32`. -/

/-- `jhash_mix`. -/
def jhashMix (a b c : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := (a - c) ^^^ c.rotateLeft 4
  let c := c + b
  let b := (b - a) ^^^ a.rotateLeft 6
  let a := a + c
  let c := (c - b) ^^^ b.rotateLeft 8
  let b := b + a
  let a := (a - c) ^^^ c.rotateLeft 16
  let c := c + b
  let b := (b - a) ^^^ a.rotateLeft 19
  let a := a + c
  let c := (c - b) ^^^ b.rotateLeft 4
  let b := b + a
  (a, b, c)

/-- `jhash_final`. -/
def jhashFinal (a b c : BitVec 32) : BitVec 32 :=
  let c := (c ^^^ b) - b.rotateLeft 14
  let a := (a ^^^ c) - c.rotateLeft 11
  let b := (b ^^^ a) - a.rotateLeft 25
  let c := (c ^^^ b) - b.rotateLeft 16
  let a := (a ^^^ c) - c.rotateLeft 4
  let b := (b ^^^ a) - a.rotateLeft 14
  (c ^^^ b) - b.rotateLeft 24

/-- Byte `i` of `s`. (The default 0 is never used: every `i` below is in bounds.) -/
def byte (s : List UInt8) (i : Nat) : Nat := (s.getD i 0).toNat

/-- The little-endian `u32` at position `i`. -/
def le32 (s : List UInt8) (i : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (byte s i + 2 ^ 8 * byte s (i + 1) + 2 ^ 16 * byte s (i + 2) +
    2 ^ 24 * byte s (i + 3))

/-- What byte `j` of the last `n` bytes, which start at `i`, adds to its word:
the byte shifted left by `sh`, or nothing if there are at most `j` bytes. -/
def last (s : List UInt8) (i n j sh : Nat) : BitVec 32 :=
  if j < n then BitVec.ofNat 32 (byte s (i + j)) <<< sh else 0#32

/-- The code after the loop: the last `n ≤ 12` bytes, which start at `i`. -/
def tail (s : List UInt8) (i n : Nat) (a b c : BitVec 32) : BitVec 32 :=
  let c := c + last s i n 11 24 + last s i n 10 16 + last s i n 9 8 + last s i n 8 0
  let b := b + last s i n 7 24 + last s i n 6 16 + last s i n 5 8 + last s i n 4 0
  let a := a + last s i n 3 24 + last s i n 2 16 + last s i n 1 8 + last s i n 0 0
  if 0 < n then jhashFinal a b c else c

/-- `while n > 12 { .. }` and then `tail`; `n` bytes remain, starting at `i`.
`fuel` only makes the recursion structural: `n` rounds are always enough. -/
def rounds (s : List UInt8) : (fuel i n : Nat) → (a b c : BitVec 32) → BitVec 32
  | 0, i, n, a, b, c => tail s i n a b c
  | fuel + 1, i, n, a, b, c =>
    if 12 < n then
      let (a, b, c) :=
        jhashMix (a + le32 s i) (b + le32 s (i + 4)) (c + le32 s (i + 8))
      rounds s fuel (i + 12) (n - 12) a b c
    else tail s i n a b c

/-- `jhash_slice` of the bytes `s`; `n` is `slice.len() as u32`. -/
def jhash (s : List UInt8) (initval : BitVec 32) : BitVec 32 :=
  let n := s.length % 2 ^ 32
  let a := 0xdeadbeef#32 + BitVec.ofNat 32 n + initval
  rounds s n 0 n a a a

/-- Byte `k` of the slice that starts at `p`, in the caller's memory. -/
noncomputable def byteAt (cm : CallerMemory) (p : PtrVal) (k : Nat) : Option AllocByte :=
  match p.allocId with
  | none => none
  | some aid =>
    match findAllocation aid cm.allocations with
    | none => none
    | some a => Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + k)

/-- The slice at `p` of length `len` contains exactly the bytes `s`. -/
def Contains (cm : CallerMemory) (p : PtrVal) (len : Nat) (s : List UInt8) : Prop :=
  s.length = len ∧ ∀ k, k < len → ∃ prov, byteAt cm p k = some (.init (s.getD k 0) prov)

/-- The `u32` value `x`. -/
def u32 (x : BitVec 32) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 x.toNat⟩

/-- For every valid slice and every `initval`, `jhash_slice` terminates, returns
`jhash` of the bytes of the slice, and leaves the caller's memory unchanged. -/
def correct (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body =>
    ∀ (cm : CallerMemory) (p : PtrVal) (len : UInt64) (initval : BitVec 32),
      let call : Query := ⟨[.slicePtr p len, u32 initval], cm⟩
      ValidEntryArgsV2 body call →
      SatisfiesPostV2 (entryProgForBody program 0) call (fun out =>
        ∃ s, Contains cm p len.toNat s ∧ out = .returned ⟨u32 (jhash s initval), cm⟩) ∧
      ¬ DivergesV2 (entryProgForBody program 0) call

/-- A safe function: no precondition beyond validity of the arguments. -/
def specs : SpecsV2 := ⟨fun _ _ => True, correct⟩

end Spec
