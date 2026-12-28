prelude
import Init.Data.List.Lemmas
import Captured
import Trusted.Concurrency

/-! Two calls of `bump` on one lock, one after the other, on the concurrent
machine: thread 0 runs to its end, then thread 1. -/

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
noncomputable section

inductive End where
  | fault (tid : ThreadId) (k : FaultKind)
  | finished (data : List AllocByte)
  | other

def cm : CallerMemory := ⟨[{ allocId := 2, alignLog2 := 3, mutability := .mut
                             bytes := List.replicate 16 (.init 0) }]⟩
def p : PtrVal := ⟨some 2, 0, .isize⟩

/-- Timestamp number `n` above the seed message. -/
def ts : Nat → PosDyadic
  | 0 => .mid
  | n + 1 => .right (ts n)

/-- Run thread `tid`. Its atomic operations take the messages in order: each
reads message `k` and writes the interval after it. -/
def go : Nat → ThreadId → Nat → ConcurrentState → End
  | 0, _, _, _ => .other
  | n + 1, tid, k, s =>
    match tryConcStepV2 Captured.program s ⟨tid, .stepNormal⟩ with
    | some (.step s') => go n tid k s'
    | some (.fault f) => .fault tid f
    | some (.done _) => .other
    | none =>
      match tryConcStepV2 Captured.program s
        ⟨tid, .atomicSelect k (.pos (ts k)) (.pos (ts (k + 1))) false⟩ with
      | some (.step s') => go n tid (k + 1) s'
      | some (.fault f) => .fault tid f
      | some (.done _) => .other
      | none =>
        match tid, findAllocation 2 s.mem.allocations with
        | 0, _ => go n 1 k s
        | _, some a => .finished (a.bytes.drop 8)
        | _, none => .other

def result : End :=
  match initConcStateV2 cm [⟨0, Captured.body_0, [.ptr p]⟩, ⟨0, Captured.body_0, [.ptr p]⟩] with
  | .ok s => go 200 0 0 s
  | _ => .other

/-- The run ends without a fault and the data has gone from 0 to 2. -/
def isTwo : End → Bool
  | .finished [.init 2 _, .init 0 _, .init 0 _, .init 0 _, .init 0 _, .init 0 _, .init 0 _,
      .init 0 _] => true
  | _ => false

/-- Thread 1 reaches undefined behavior. -/
def isRace : End → Bool
  | .fault 1 .undefined => true
  | _ => false
