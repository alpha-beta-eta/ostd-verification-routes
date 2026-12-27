#!/bin/bash
# Check the transcribed source lines, then run the model; about a second.
set -eu
cd "$(dirname "$0")"; export PYTHONDONTWRITEBYTECODE=1
A=${1:-$HOME/routes/asterinas}
C=$(ls -d "$HOME"/.cargo/registry/src/*/tdx-guest-0.5.0 | head -1)
{ python3 check_src.py "$A" "$(dirname "$C")" && timeout 60 python3 model.py 4; } > result.jsonl
head -1 result.jsonl; tail -1 result.jsonl
