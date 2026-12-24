#!/usr/bin/env bash
# Run OSTD's RISC-V assembly in an emulator.
# usage: run_riscv.sh <Asterinas checkout>
# Needs the Python package `unicorn`; PYTHON selects the interpreter.
set -e
W=${ANNEAL_EVAL:-$HOME/anneal-eval}; R=$(cd "$(dirname "$0")/.." && pwd)
OSTD_RISCV=$(cd "$1/ostd/src/arch/riscv" && pwd)
export OSTD_RISCV PATH=$HOME/.cargo/bin:$PATH RUSTUP_HOME=$W/rustup
target=riscv64imac-unknown-none-elf
rustup target add $target --toolchain nightly-2026-05-31 2>/dev/null
T=$(mktemp -d "$W/riscv-XXXX")
rustup run nightly-2026-05-31 rustc -Copt-level=2 --target $target \
  -Clink-arg=-Ttext=0x100000 -Clink-arg=--no-gc-sections -Clink-arg=-e0 \
  "$R/asm/riscv/harness.rs" -o "$T/harness.elf"
"${PYTHON:-python3}" "$R/asm/riscv/run.py" "$T/harness.elf"
