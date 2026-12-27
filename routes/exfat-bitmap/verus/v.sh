#!/bin/bash
# usage: v.sh file [args]; one Verus run, logged and timed
f=$1; shift
cd /mnt/d/anneal-ostd-eval/routes/exfat-bitmap/verus
s=$(date +%s.%N)
timeout 120 ~/routes/verus-7c69201/verus-x86-linux/verus --crate-type=lib "$f" "$@" 2>&1
r=$?
e=$(date +%s.%N)
echo "exit=$r wall=$(echo "$e - $s" | bc)"
echo "$(date +%T) $f $* exit=$r" >> runs.log
