#!/bin/bash
# Which features does this Verus accept? One small file per feature.
cd "$(dirname "$0")"; V=~/routes/verus-7c69201/verus-x86-linux/verus; $V --version | head -3
for f in *.rs; do ( timeout 100 $V --crate-type=lib $f > /tmp/vf-$f.log 2>&1; { echo "== $f exit=$?"; grep -E "^error|verification results" /tmp/vf-$f.log | head -4; } > /tmp/vf-$f.sum ) & done; wait
for f in *.rs; do cat /tmp/vf-$f.sum; done
