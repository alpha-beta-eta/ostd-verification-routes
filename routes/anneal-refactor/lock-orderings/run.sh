#!/bin/bash
# Whether proofs/spin_bump depends on the memory orderings of the lock. Captures bump three times (unmodified, unlock
# with Relaxed, lock with Relaxed) and lets the Lean kernel run two calls one after the other on each.
# Needs the compiled library in $ANNEAL_EVAL/devlib. Run in WSL: bash run.sh
S=$(cd "$(dirname "$0")" && pwd); W=${ANNEAL_EVAL:-$HOME/anneal-eval}; L=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
src=$S/../../../proofs/spin_bump/lib.rs; bad=0
for c in "unmodified|two_calls|isTwo|" \
         "relaxed-unlock|race|isRace|s/store(false, Ordering::Release)/store(false, Ordering::Relaxed)/" \
         "relaxed-lock|race|isRace|s/Ordering::Acquire, Ordering::Relaxed/Ordering::Relaxed, Ordering::Relaxed/"; do
  IFS='|' read -r n thm test ed <<< "$c"; D=$(mktemp -d); sed "$ed" "$src" > $D/lib.rs
  [ -n "$ed" ] && cmp -s $D/lib.rs "$src" && { echo "$n: edit did not apply"; bad=1; continue; }
  $W/target/debug/anneal-rustc-capture capture --crate-root $D/lib.rs --source-file $D/lib.rs --crate-name spin --panic unwind --sysroot $W/rustup/toolchains/nightly-2026-05-31-x86_64-unknown-linux-gnu --target x86_64-unknown-linux-gnu --out-dir $D/out --concurrent --select bump > $D/cap 2>&1
  cp $D/out/Captured.lean $D/ 2>/dev/null || { echo "$n: not captured"; bad=1; continue; }
  { cat $S/Run.lean; echo "theorem $thm : $test result = true := by decide +kernel"; } > $D/Run.lean
  cd $D; export LEAN_PATH=$D:$W/devlib
  if $L -M 3000 -o Captured.olean Captured.lean && timeout 100 $L -M 4000 Run.lean > r.log 2>&1; then echo "$n: $thm holds"
  else echo "$n: $thm FAILED"; head -c 600 r.log; bad=1; fi
done; exit $bad
