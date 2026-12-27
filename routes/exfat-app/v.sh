#!/bin/bash
# usage: v.sh <dir> <file> [args]; one Verus run, logged and timed
d=$1; f=$2; shift 2
cd /mnt/d/anneal-ostd-eval/routes/exfat-app/$d || exit 1
s=$(date +%s.%N); timeout 300 ~/routes/verus-7c69201/verus-x86-linux/verus --crate-type=lib "$f" "$@" 2>&1; r=$?
echo "exit=$r wall=$(echo "$(date +%s.%N) - $s" | bc)"
echo "$(date +%T) $f $* exit=$r" >> runs.log
