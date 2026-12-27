#!/bin/bash
# usage: build.sh [lean project dir]   (WSL) sync the hand-written files and build
P=${1:-~/routes/night/rl-aeneas/proj}; D=/mnt/d/anneal-ostd-eval/routes/range-lock/aeneas/lean
mkdir -p $P/RangeLock $P/.lake; cp $D/lakefile.lean $D/lean-toolchain $P/
for f in TypesExternal FunsExternal Spec Pure Proofs Main Sanity; do [ -f $D/RangeLock/$f.lean ] && tr -d '\r' < $D/RangeLock/$f.lean > $P/RangeLock/$f.lean; done
[ -e $P/.lake/packages ] || ln -s ~/routes/night/rl-aeneas/aeneas-lean/.lake/packages $P/.lake/packages
cd $P; [ -f lake-manifest.json ] || python3 - <<'Q'
import json,os
m=json.load(open(os.path.expanduser('~/routes/night/rl-aeneas/aeneas-lean/lake-manifest.json')))
for p in m['packages']: p['inherited']=True
m['name']='rangelock'
m['packages'].insert(0,{"type":"path","scope":"","name":"aeneas","manifestFile":"lake-manifest.json","inherited":False,"dir":"../aeneas-lean","configFile":"lakefile.lean"})
json.dump(m,open('lake-manifest.json','w'),indent=1)
Q
echo "$(date +%T) $P" >> ~/routes/night/rl-aeneas/runs.log
export LEAN_NUM_THREADS=6
time timeout 900 lake build 2>&1 | grep -v "^✔"
