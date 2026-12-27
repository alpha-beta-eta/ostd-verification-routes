#!/bin/bash
# usage: translate.sh <crate dir> <lean project dir>  (run in WSL)
# Charon + Aeneas, then drop two fields from the generated Iterator instance for
# Skip: the Aeneas library structure Iterator has no `skip`/`position` field.
set -e
C=$1; L=$2
cd $C && ~/routes/charon/bin/charon cargo --preset=aeneas --dest-file range_lock.llbc
rm -rf out && ~/routes/aeneas/bin/aeneas -backend lean -dest out -split-files range_lock.llbc
mkdir -p $L/RangeLock; G=$(dirname $(find out -name Types.lean))
cp $G/Types.lean $L/RangeLock/
python3 - $G/Funs.lean $L/RangeLock/Funs.lean <<'P'
import sys,re
s=open(sys.argv[1]).read()
a='  skip := core.iter.traits.iterator.Iterator.skip.default'
b='  position := fun'
assert s.count(a)==1 and s.count(b)==1
i=s.index(a); j=s.index('\n}',i); assert i<s.index(b)<j
open(sys.argv[2],'w').write(s[:i].rstrip('\n')+s[j:])
P
