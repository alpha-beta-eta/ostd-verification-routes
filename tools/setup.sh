#!/usr/bin/env bash
# Build the pinned Anneal tools inside $W (Linux/WSL). Usage: setup.sh <anneal checkout>
set -euo pipefail
SRC=${1:?path to an Anneal checkout}; W=${ANNEAL_EVAL:-$HOME/anneal-eval}; REV=67c96c46a; TC=nightly-2026-05-31
export PATH=$HOME/.cargo/bin:$PATH RUSTUP_HOME=$W/rustup; mkdir -p "$W"
[ -d "$W/anneal" ] || git clone -q "$SRC" "$W/anneal"
git -C "$W/anneal" checkout -q $REV
rustup toolchain install $TC --profile minimal -c rustc-dev,llvm-tools,rust-src --no-self-update
S=$(rustup run $TC rustc --print sysroot); cd "$W/anneal"
CARGO_TARGET_DIR=$W/target RUSTFLAGS="-Clink-arg=-Wl,-rpath,$S/lib" rustup run $TC cargo build --locked -p anneal-rustc-capture
CARGO_TARGET_DIR=$W/target-ca rustup run $TC cargo build --locked -p cargo-anneal --no-default-features
