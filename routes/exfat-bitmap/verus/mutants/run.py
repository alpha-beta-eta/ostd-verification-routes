import subprocess,re,os,tempfile,sys
os.chdir('/mnt/d/anneal-ostd-eval/routes/exfat-bitmap/verus')
V=open('bitmap.rs').read(); C=open('../bitmap.rs').read()
FA="while cur_unit_index < total_cluster_num"; FB=FA+" / unit_size"
assert C.count(FA)==1
i=C.index("#[cfg(not(kani))]\nfn main"); MAIN=open('mutants/native_main.rs').read()
O=C[:i]+MAIN; F=O.replace(FA,FB)
M=[("m1_tail_compare","if tail_cluster_num > tailing_zeros {","if tail_cluster_num > tailing_zeros + 1 {"),
("m2_mid_loop_short","for i in 1..mid_unit_num + 1","for i in 1..mid_unit_num"),
("m3_no_tail_mask","if tail_idx == complete_unit_num {","if tail_idx > complete_unit_num {"),
("m4_skip_one_start","cur_unit_offset = tailing_zeros + 1;","cur_unit_offset = tailing_zeros + 2;"),
("m5_break_late","if cur_unit_index + mid_unit_num >= complete_unit_num {","if cur_unit_index + mid_unit_num > complete_unit_num {"),
("m6_bits_end","end_index - num_clusters + 1;","end_index - num_clusters;"),
("m7_no_max","cur_unit_offset.max(unit_size - leading_zeros)","unit_size - leading_zeros"),
("m8_no_advance","                cur_unit_index += 1;\n","")]
def sub(t,a,b):
    assert t.count(a)==1,(a,t.count(a)); return t.replace(a,b)
tmp=tempfile.mkdtemp()
def native(name,text,**env):
    open(f'{tmp}/{name}.rs','w').write(text)
    r=subprocess.run(['rustc','+1.100.1','--edition=2021','-O','-Cdebug-assertions=on','-Awarnings',f'{tmp}/{name}.rs','-o',f'{tmp}/{name}'],capture_output=True,text=True)
    if r.returncode: return 'COMPILE FAIL '+r.stderr[-600:]
    r=subprocess.run(['timeout','120',f'{tmp}/{name}'],env={**os.environ,**env},capture_output=True,text=True)
    return f'exit={r.returncode} '+'\n     '.join(r.stdout.strip().splitlines())
print('ORIGINAL native:',native('orig',O)); print('FIXED native:',native('fixed',F)); print('FIXED native, length 0 included:',native('fixed0',F,NMIN='0'),flush=True)
for name,a,b in M:
    open(f'mutants/{name}.rs','w').write(sub(V,a,b))
    o=subprocess.run(['bash','v.sh',f'mutants/{name}.rs','--multiple-errors','3'],capture_output=True,text=True).stdout
    errs=[(m,int(l),open(f'mutants/{name}.rs').read().splitlines()[int(l)-1].strip()[:90]) for m,l in re.findall(r'^error: (.*)\n\s*--> \S+?:(\d+)',o,re.M)]
    res=re.search('verification results.*',o)
    print(f'== {name}: {res and res[0]}'); [print('   verus:',e) for e in errs]
    print('   native:',native(name,sub(F,a,b)),flush=True)
