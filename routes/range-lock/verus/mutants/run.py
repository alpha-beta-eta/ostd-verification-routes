import subprocess,re,os,tempfile
os.chdir('/mnt/d/anneal-ostd-eval/routes/range-lock/verus')
V=open('range_lock.rs').read(); C=open('../range_lock_core.rs').read()
SW="list.swap(pre_idx, next_idx);"
M=[("m1_merge_le","pre_lock.end() < next_lock.start()","pre_lock.end() <= next_lock.start()",0),
("m2_no_swap",SW,"",0),
("m3_split_bound","r_lk.set_start(pre_lock.end());","r_lk.set_start(pre_lock.start());",0),
("m4_skip_remove","list.remove(next_idx);","",0),
("m5_unlock_skip_one","skipped = idx;","skipped = idx + 1;",0),
("m6_unlock_set_end","existing_lock.set_end(lock.start());","existing_lock.set_end(lock.end());",1),
("m7_merge_end","if other.end > self.end","if other.end < self.end",0),
("m8_difftype_lt","pre_lock.end() <= next_lock.start()","pre_lock.end() < next_lock.start()",0),
("m9_overlap_gt","if self.start >= other.end ||","if self.start > other.end ||",0)]
def sub(t,a,b,n):
    p=t.split(a); assert len(p)>n+1,(a,n); return a.join(p[:n+1])+b+a.join(p[n+1:])
tmp=tempfile.mkdtemp()
def native(name,text):
    f=f'{tmp}/{name}.rs'; open(f,'w').write(text)
    r=subprocess.run(['rustc','+1.100.1','-O','-Cdebug-assertions=on','-Awarnings','mutants/native_check.rs','-o',f'{tmp}/{name}'],env={**os.environ,'CORE':f},capture_output=True,text=True)
    if r.returncode: return 'COMPILE FAIL '+r.stderr[-300:]
    r=subprocess.run(f'timeout 10 {tmp}/{name} 2>&1 | tail -c 1500; exit ${{PIPESTATUS[0]}}',shell=True,executable='/bin/bash',capture_output=True,text=True)
    return f'exit={r.returncode} '+' | '.join(r.stdout.strip().splitlines()[-4:])
print('ORIGINAL native:',native('orig',C),flush=True)
M.append(("m10_wrong_expectation","assert(at(list@, a, 8) == Some(RangeLockType::WriteLock));","assert(at(list@, a, 8) == Some(RangeLockType::ReadLock));",0))
for name,a,b,n in M:
    open(f'mutants/{name}.rs','w').write(sub(V,a,b,n))
    o=subprocess.run(['bash','v.sh',f'mutants/{name}.rs','--multiple-errors','3'],capture_output=True,text=True).stdout
    errs=re.findall(r'^error: (.*)\n\s*--> \S+?:(\d+)',o,re.M)
    res=re.search('verification results.*',o)
    print(f'== {name}: {res and res[0]} {errs}',flush=True)
    if name!='m10_wrong_expectation': print('   native:',native(name,sub(C,a,b,n)),flush=True)
