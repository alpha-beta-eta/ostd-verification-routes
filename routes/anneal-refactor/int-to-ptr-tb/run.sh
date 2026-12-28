#!/bin/bash
# Checks that peek (../int-to-ptr/lib.rs) is undefined behavior on every call in the alias mode of Anneal 67c96c46a
# (--experimental-tree-borrows). cargo-anneal gives no receipt for this: a profile v3 claim needs a spec closure, and
# with one it rejects a safety precondition that nothing satisfies. So Lean checks the claim here, with the axioms.
# Needs the compiled library, with Trusted.Framework.Bridge, in $ANNEAL_EVAL/devlib. Run in WSL: bash run.sh
S=$(cd "$(dirname "$0")" && pwd); W=${ANNEAL_EVAL:-$HOME/anneal-eval}; L=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
D=$(mktemp -d); R=$S/../int-to-ptr/lib.rs
$W/target/debug/anneal-rustc-capture capture --crate-root $R --source-file $R --crate-name peek --panic unwind --sysroot $W/rustup/toolchains/nightly-2026-05-31-x86_64-unknown-linux-gnu --target x86_64-unknown-linux-gnu --out-dir $D/cap --experimental-tree-borrows --select peek > $D/cap.log 2>&1 || { tail -c 500 $D/cap.log; exit 1; }
cp $D/cap/Captured.lean $S/Spec.lean $D/; cd $D
echo 'prelude
import Trusted.MirSemantics
import Trusted.Framework.Bridge
import Captured
import Spec
namespace Expected
def claim : Prop := Trusted.Framework.UnitMirEnvelopeTheorem (Trusted.Framework.MirEnvelope.mk Captured.program Spec.specs)
end Expected' > Expected.lean
{ cat $S/Proof.lean; echo '#print axioms Proof.verify'; } > Proof.lean
export LEAN_PATH=$D:$W/devlib
for m in Captured Spec Expected Proof; do $L -M 4096 -o $m.olean $m.lean || exit 1; done; echo checked
