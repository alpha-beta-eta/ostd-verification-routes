#!/bin/bash
# usage: v.sh <vostd checkout at d31b644c7 with irq.patch applied> [module]: verify one module, or the whole crate
cd "$1" || exit 1
if [ -n "$2" ]; then cargo dv focus --package ostd -- --verify-only-module "$2" 2>&1 | grep -aE "^error|verification results"
else cargo dv verify --package ostd 2>&1 | grep -aE "^error|verification results"; fi
