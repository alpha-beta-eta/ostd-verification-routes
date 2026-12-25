#!/usr/bin/env bash
# Run one proof and three mutants of its code or specification that must all be
# rejected. Usage: controls.sh <paddr_to_vaddr|next_free|write_pte_ptr|inc_count|cpu_id>
# A rejected mutant shows that the proof does not go through for it; it is not
# by itself a disproof of the mutated claim. Exit 0 only if all outcomes match.
W=${ANNEAL_EVAL:-$HOME/anneal-eval}; R=$(cd "$(dirname "$0")/.." && pwd)
P=${1:-paddr_to_vaddr}; S=$R/proofs/$P; T=$(mktemp -d "$W/controls-XXXX"); N=(original)
cp -r "$S" "$T/original" || exit 2
mutate() { # name file sed-expression
  cp -r "$S" "$T/$1"; N+=("$1")
  sed -i "$3" "$T/$1/$2"
  cmp -s "$S/$2" "$T/$1/$2" && { echo "mutation $1 changed nothing"; exit 2; }
}
case $P in
  paddr_to_vaddr)
    mutate code-shift lib.rs 's/48 - 39/48 - 40/'
    mutate spec-base Spec.lean 's/18446603336221196288/18446603336221196289/'
    mutate spec-bound Spec.lean 's/Nat := 70368744177664/Nat := 281474976710656/' ;;
  next_free)
    mutate code-bound lib.rs 's/i < used.len()/i <= used.len()/'
    mutate code-test lib.rs 's/!= 0/== 0/'
    mutate spec-strict Spec.lean 's/start ≤ r ∧/start < r ∧/' ;;
  write_pte_ptr)
    mutate code-index lib.rs 's/ptr.add(idx)/ptr.add(idx).add(1)/'
    mutate spec-bound Spec.lean 's/off p idx + 8 ≤/off p idx ≤/'
    mutate spec-align Spec.lean 's/isAligned a (off p idx) 3 = true/True/' ;;
  inc_count)
    mutate code-race lib.rs 's/^    count.fetch_add.*/    unsafe { *count.as_ptr() += 1 }/'
    mutate spec-uninit Spec.lean 's/ ∧ Initialized cm p }/ }/'
    mutate spec-gap Spec.lean 's/gaps := .*/gaps := []/' ;;
  cpu_id)
    mutate code-check lib.rs 's/raw_id < NR_CPUS/raw_id <= NR_CPUS/'
    mutate spec-weak Spec.lean 's/id.toNat < 4/id.toNat < 5/'
    mutate spec-none Spec.lean 's/| \[_, c\] => Inv c/| [_, _] => True/' ;;
  *) echo "no controls for $P"; exit 2 ;;
esac
for n in "${N[@]}"; do
  ( timeout "${LIMIT:-280}" bash "$R/tools/verify.sh" "$T/$n" >"$T/$n.out" 2>"$T/$n.err"; echo $? >"$T/$n.rc" ) &
done
wait; bad=0
for n in "${N[@]}"; do
  rc=$(cat "$T/$n.rc"); ok=mismatch
  if [ "$n" = original ]; then [ "$rc" = 0 ] && ok=ok; else [ "$rc" != 0 ] && [ "$rc" != 124 ] && ok=ok; fi
  [ $ok = ok ] || bad=1
  echo "$P/$n rc=$rc $ok"
done
echo "logs: $T"; exit $bad
