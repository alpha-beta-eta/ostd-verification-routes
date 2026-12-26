#!/bin/bash
# usage: run.sh file.rs [extra verus args]
# Runs Verus on a file in this directory and appends the result line to runs.log.
cd "$(dirname "$0")"
V=${VERUS:-verus}
f=$1; shift
out=$(timeout 600 $V "$f" --crate-type lib "$@" 2>&1)
last=$(echo "$out" | grep -E "verification results|^error" | tail -1)
[ -z "$last" ] && last=$(echo "$out" | tail -1)
echo "$(date -Is) | verus $f --crate-type lib $* | $last" >> runs.log
echo "$out" | grep -v "rust_verify/src/verifier.rs" | tail -${TAILN:-60}
