#!/bin/bash
# usage: v-in.sh [module]: verify vostd's ostd in the experiment's own copy; without a module, the whole crate
cd ~/routes/night/vh/in || exit 1
s=$(date +%s.%N)
if [ -n "$1" ]; then timeout 580 cargo dv focus --package ostd -- --verify-only-module "$1" 2>&1
else timeout 580 cargo dv verify --package ostd 2>&1; fi
r=$?; echo "exit=$r wall=$(echo "$(date +%s.%N) - $s" | bc)"
echo "$(date +%T) ${1:-ALL} exit=$r" >> ../runs.log
