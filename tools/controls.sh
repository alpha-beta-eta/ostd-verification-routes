#!/usr/bin/env bash
# Run the paddr_to_vaddr proof and three mutants that must all be rejected.
# A rejected mutant shows that the proof does not go through for it; it is not
# by itself a disproof of the mutated claim. Exit 0 only if all outcomes match.
W=${ANNEAL_EVAL:-$HOME/anneal-eval}; R=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d "$W/controls-XXXX"); S=$R/proofs/paddr_to_vaddr
mutate() { # name file sed-expression
  cp -r "$S" "$T/$1"
  if [ -n "$2" ]; then
    sed -i "$3" "$T/$1/$2"
    cmp -s "$S/$2" "$T/$1/$2" && { echo "mutation $1 changed nothing"; exit 2; }
  fi
}
mutate original
mutate code-shift lib.rs 's/48 - 39/48 - 40/'
mutate spec-base Spec.lean 's/18446603336221196288/18446603336221196289/'
mutate spec-bound Spec.lean 's/Nat := 70368744177664/Nat := 281474976710656/'
for n in original code-shift spec-base spec-bound; do
  ( timeout "${LIMIT:-280}" bash "$R/tools/verify.sh" "$T/$n" >"$T/$n.out" 2>"$T/$n.err"; echo $? >"$T/$n.rc" ) &
done
wait; bad=0
for n in original code-shift spec-base spec-bound; do
  rc=$(cat "$T/$n.rc"); ok=mismatch
  if [ $n = original ]; then [ "$rc" = 0 ] && ok=ok; else [ "$rc" != 0 ] && [ "$rc" != 124 ] && ok=ok; fi
  [ $ok = ok ] || bad=1
  echo "$n rc=$rc $ok"
done
echo "logs: $T"; exit $bad
