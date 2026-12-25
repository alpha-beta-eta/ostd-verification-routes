#!/usr/bin/env bash
# Verify a proof project end to end. Usage: verify.sh <dir with request.json> [cargo-anneal flags]
# Flags the project needs are read from its optional file `flags`.
W=${ANNEAL_EVAL:-$HOME/anneal-eval}; D=$(realpath "${1:?project dir}"); shift
F=(); [ -f "$D/flags" ] && read -ra F < "$D/flags"
export XDG_CACHE_HOME=$W/cache RUSTUP_HOME=$W/rustup; mkdir -p "$XDG_CACHE_HOME"; cd "$W/anneal" || exit 2
exec "$W/target-ca/debug/cargo-anneal" anneal verify --request "$D/request.json" \
  --capture "$W/target/debug/anneal-rustc-capture" \
  --sysroot "$W/rustup/toolchains/nightly-2026-05-31-x86_64-unknown-linux-gnu" \
  --lean "$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean" --format json "${F[@]}" "$@"
