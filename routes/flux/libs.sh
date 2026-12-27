#!/bin/bash
# Zero-annotation runs on verbatim Asterinas crates (2912c5390). Output in libs-out/.
S=~/routes/asterinas/kernel/libs; T=~/routes/night/flux-libs; O=/mnt/d/anneal-ostd-eval/routes/flux/libs-out
mkdir -p $T $O
for c in jhash sparse-id-alloc keyable-arc; do
  mkdir -p $T/$c; cp -r $S/$c/. $T/$c/; cd $T/$c
  i=0
  for extra in "" "-Fstd-extern-specs" "-Fstd-extern-specs -Fno-panic"; do
    bash /mnt/d/anneal-ostd-eval/routes/flux/fx.sh strict src/lib.rs --crate-name=${c//-/_} -Fcatch-bugs $extra > $O/$c.$i.txt 2>&1; i=$((i+1))
  done
done
cd $O; for f in *.txt; do echo "== $f"; grep "^error" $f | sort | uniq -c; grep "^summary\|wall" $f; done
