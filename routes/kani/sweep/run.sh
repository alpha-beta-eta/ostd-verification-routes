#!/bin/bash
# Kani automatic harnesses over an asterinas worktree (2912c5390). Run in WSL.
#   run.sh prepare  <asterinas> <x86_64 0.15.5 patched copy> <work>   make <work>/tree with the machine model
#   run.sh ostd     <work>                                            sweep ostd
#   run.sh crate    <work> <dir under kernel/, e.g. libs/aster-util>  sweep one kernel crate
#   run.sh core     <work> <name> <regex>                             sweep part of aster-core, e.g. vm '(^|<|aster_core::)vm::'
# Then: python3 triage.py <work>/out/<name>.json out.jsonl
# Memory: compiling all of aster-core without a filter exceeded 12 GB; with a filter it takes about a minute,
# but a large module can still pass 20 GB, so split it further and run one compile at a time.
set -e; H=$(cd $(dirname $0); pwd); W=$(realpath -m ${@: -1}); case $1 in crate) W=$(realpath $2);; core) W=$(realpath $2);; esac
export RUSTFLAGS="-C debug-assertions=off" VDSO_LIBRARY_DIR=$W/vdso
K="cargo kani autoharness -Z autoharness -Z unstable-options -Z export-json --ignore-global-asm --bounded-arguments --constructor-args --exclude-pattern ::_::"
# kernel runs skip derived functions
D='::(fmt|clone|eq|ne|cmp|partial_cmp|hash|default|assert_receiver_is_total_eq|assert_fields_are_eq)$'
case $1 in
prepare)
  A=$(realpath $2); X=$(realpath $3); mkdir -p $W/out $W/vdso; head -c 8192 /dev/zero > $W/vdso/vdso_x86_64.so
  git -C $A worktree add -f --detach $W/tree 2912c5390; cp -r $X $W/x86_64-model; cd $W/tree
  git apply $H/../ostd/host-target.patch
  sed -i -E "s#(x86_64 = \{ path = \")[^\"]*#\1$W/x86_64-model#" Cargo.toml
  sed -i 's/\[target.x86_64-unknown-none.dependencies\]/[target.x86_64-unknown-linux-gnu.dependencies]/' ostd/Cargo.toml kernel/Cargo.toml \
    kernel/core/Cargo.toml kernel/core/comps/{time,virtio}/Cargo.toml kernel/comps/i8042/Cargo.toml
  python3 $H/model.py . ../x86_64-model;;   # skip this line for the sweep without the model
ostd)  cd $W/tree/ostd; $K --harness-timeout 20s -j ${J:-8} --export-json $W/out/ostd.json > $W/out/ostd.log 2>&1;;
crate) cd $W/tree/kernel/$3; $K --exclude-pattern "$D" --harness-timeout 15s -j ${J:-8} --export-json $W/out/$(basename $3).json > $W/out/$(basename $3).log 2>&1;;
core)  cd $W/tree/kernel/core; $K --exclude-pattern "$D" --include-pattern "$4" --harness-timeout 10s -j ${J:-12} --export-json $W/out/core-$3.json > $W/out/core-$3.log 2>&1;;
esac
