#!/bin/bash
# Mutants: patch the Rust, confirm natively, re-translate, rebuild the unchanged proofs.
D=/mnt/d/anneal-ostd-eval/routes/range-lock/aeneas; N=~/routes/night/rl-aeneas; cd $N
python3 - $D/rust/src/lib.rs $N <<'P'
import sys,os,shutil
src=open(sys.argv[1]).read(); N=sys.argv[2]
def sub(a,b,n=0):
    p=src.split(a); assert len(p)>n+1,(a,len(p)); return a.join(p[:n+1])+b+a.join(p[n+1:])
M={
'm1_merge_test_le':sub("if pre_lock.end() < next_lock.start()","if pre_lock.end() <= next_lock.start()"),
'm2_split_bound':sub("r_lk.set_start(pre_lock.end());","r_lk.set_start(pre_lock.start());"),
'm3_no_remove':sub("list.remove(next_idx);",""),
'm4_difftype_lt':sub("if pre_lock.end() <= next_lock.start()","if pre_lock.end() < next_lock.start()"),
'm5_unlock_skip':sub("skipped = idx;","skipped = idx + 1;"),
'm6_unlock_start':sub("existing_lock.set_start(lock.end());","existing_lock.set_start(lock.start());"),
}
for k,v in M.items():
    assert v!=src
    d=f"{N}/{k}"; shutil.rmtree(d,True); os.makedirs(d+"/src"); open(d+"/src/lib.rs","w").write(v)
    shutil.copy(f"{N}/base/Cargo.toml",d)
P
for m in base m1_merge_test_le m2_split_bound m3_no_remove m4_difftype_lt m5_unlock_skip m6_unlock_start; do
 echo "=== $m"; diff base/src/lib.rs $m/src/lib.rs
 RL_SRC=$N/$m/src/lib.rs rustc +1.100.1 -A warnings -O -C overflow-checks=on -o $m/native $D/mutants/native.rs
 (ulimit -v 4000000; timeout 20 $m/native; echo "native exit $?")
 [ $m = base ] && continue
 rm -rf mproj/RangeLock; mkdir -p mproj/RangeLock
 bash $D/translate.sh $N/$m $N/mproj > $m/translate.log 2>&1 || echo TRANSLATE FAIL
 bash $D/build.sh $N/mproj > $m/build.log 2>&1
 grep "^error: RangeLock\|Build completed" $m/build.log | cut -c1-110
done
