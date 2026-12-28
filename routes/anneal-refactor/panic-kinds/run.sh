#!/bin/bash
# How each kind of panic ends in the model of Anneal 67c96c46a under panic=unwind. Needs the compiled library in
# $ANNEAL_EVAL/devlib. Run in WSL: bash run.sh
S=$(cd "$(dirname "$0")" && pwd); W=${ANNEAL_EVAL:-$HOME/anneal-eval}; L=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
for f in "f_assert:.scalar ⟨.isize, false, BitVec.ofNat 128 9⟩" "f_assert_msg:.scalar ⟨.isize, false, BitVec.ofNat 128 9⟩" "f_panic:" "f_unwrap:.optionVal none" "f_div:.scalar ⟨.isize, false, BitVec.ofNat 128 9⟩, .scalar ⟨.isize, false, BitVec.ofNat 128 0⟩"; do n=${f%%:*}; a=${f#*:}
D=$(mktemp -d); O=$(mktemp -d)/c
$W/target/debug/anneal-rustc-capture capture --crate-root $S/lib.rs --source-file $S/lib.rs --crate-name pan --panic unwind --sysroot $W/rustup/toolchains/nightly-2026-05-31-x86_64-unknown-linux-gnu --target x86_64-unknown-linux-gnu --out-dir $O --select $n > $D/cap 2>&1; cp $O/Captured.lean $D/ 2>/dev/null || { echo "$n: $(grep -oE '"reason":"[^"]{0,160}' $D/cap | head -1)"; continue; }
cd $D; export LEAN_PATH=$D:$W/devlib; $L -M 4096 -o Captured.olean Captured.lean
{ echo 'prelude
import Captured
import Anneal.MirWp.V2Memory
import Anneal.MirSymExec.V2
open Trusted.MirAst Trusted.MirSemantics
noncomputable abbrev P : Program := entryProgForBody Captured.program 0
noncomputable def run : Nat → State → List (Sum FaultKind TerminalOut)
  | 0, _ => []
  | n + 1, s => match evalStepV2 P s with
    | .step s2 => run n s2
    | .done o => [.inr o]
    | .fault k => [.inl k]
set_option maxRecDepth 100000'; echo "#reduce (proofs := false) match initStateV2 P ⟨[$a], ⟨[]⟩⟩ with | .ok s0 => run 20 s0 | .error k => [.inl k]"; } > T.lean
timeout 60 $L -M 4096 T.lean > r.log 2>&1; echo "$n: $(grep -c 'unsupported' Captured.lean) unsupported in MIR; outcome: $(tr '\n' ' ' < r.log | head -c 250)"; done
