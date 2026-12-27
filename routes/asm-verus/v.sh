#!/bin/bash
# v.sh [verus args]: verify the whole crate.
# v.sh --one <mod> [verus args]: verify one module, compiled with only the modules it uses.
cd "$(dirname "$0")"; V=~/routes/verus-7c69201/verus-x86-linux/verus
if [ "$1" = --one ]; then
  m=$2; shift 2; d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
  add() { [ -f "$d/$1.rs" ] && return; cp "$1.rs" "$d/"; echo "pub mod $1;" >> "$d/mods"; for u in $(grep -oP '^use crate::\K\w+' "$1.rs"); do add "$u"; done; }
  add "$m"; { echo '#![allow(unused, non_snake_case)]'; cat "$d/mods"; } > "$d/lib.rs"; cd "$d"
  timeout ${T:-300} $V --crate-type=lib lib.rs --num-threads ${N:-6} --verify-only-module "$m" "$@"; exit
fi
exec timeout ${T:-300} $V --crate-type=lib lib.rs --num-threads ${N:-8} "$@"
