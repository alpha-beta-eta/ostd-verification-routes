#!/bin/bash
# usage: fx.sh <mode> <file> [extra flags]; mode is the -Fcheck-overflow value. Logs one line per run.
mode=$1; f=$2; shift 2
D=/mnt/d/anneal-ostd-eval/routes/flux
o=$(mktemp -d); s=$(date +%s.%N)
timeout 120 flux "$f" --crate-type=lib --edition=2024 --out-dir=$o -Flog-dir=$o -Fcheck-overflow=$mode "$@" > $o/out 2>&1
rc=$?; e=$(date +%s.%N)
sed 's/\x1b\[[0-9;]*m//g' $o/out
t=$(echo "$e - $s" | bc)
n=$(grep -c '^error' $o/out)
echo "$(date +%T) mode=$mode rc=$rc wall=${t}s $(basename $f) $* errlines=$n" | tee -a $D/runs.log
