# Writes original.rs, undo_1..6.rs and the mutants, runs Verus on all in parallel, prints and saves the result.
import subprocess, re, os, concurrent.futures as cf
D=os.path.dirname(os.path.abspath(__file__)); B=os.path.dirname(D)
P=open(B+'/proof.rs',encoding='utf8').read()
CUT=P.index('// ----- code under test -----')
def rep(s,a,b,n=1):
    assert s.count(a)==n,(s.count(a),a); return s.replace(a,b)
def u1(s):
    r=s.index('pub fn read_direct_at'); h,t=s[:r],s[r:]
    assert t.count('(cur_cluster.physical_cluster_start_offset(Tracked(k))? + cur_offset) / BLOCK_SIZE')==2
    return h+t.replace('(cur_cluster.physical_cluster_start_offset(Tracked(k))? + cur_offset) / BLOCK_SIZE','(cur_cluster.cluster_id() as usize * cluster_size + cur_offset) / BLOCK_SIZE')
def u2(s):
    a=s.index('        let new_num_clusters = align_up('); b=s.index('        let new_num_clusters = new_num_clusters as u32;\n')
    return s[:a]+'        let new_num_clusters = (align_up(new_size, cluster_size) / cluster_size) as u32;\n'+s[b+len('        let new_num_clusters = new_num_clusters as u32;\n'):]
def u3(s):
    s=rep(s,'        let (read_off, read_len) = {','        let sector_size = self.start_chain.fs(Tracked(k)).super_block().sector_size as usize;\n        let (read_off, read_len) = {')
    s=rep(s,'let start = min(file_size, offset);','let start = align_down(min(file_size, offset), sector_size);')
    s=rep(s,'let end = min(file_size, offset + writer.avail());','let end = align_down(min(file_size, offset + writer.avail()), sector_size);')
    s=rep(s,'align_up(read_off + read_len, BLOCK_SIZE) / BLOCK_SIZE;','(read_off + read_len) / BLOCK_SIZE;')
    a=s.index('            if self.size - _i * BLOCK_SIZE < BLOCK_SIZE {'); b=s.index('            let ghost w1',a)
    return s[:a]+s[b:]
def u4(s):
    a=s.index('        if offset >= self.size {'); b=s.index('        let ghost avail',a); s=s[:a]+s[b:]
    s=rep(s,'cur_offset >= cluster_size && _i + 1 < end_block','cur_offset >= cluster_size')
    return rep(s,'cur_offset >= cluster_size && _i + 1 < end_offset / BLOCK_SIZE','cur_offset >= cluster_size')
def u5(s):
    a=s.index('        if new_size < self.size {'); b=s.index('        self.size_allocated = new_size;'); s=s[:a]+s[b:]
    return rep(s,'        } else {\n            proof { assert(s.take(s.len() as int) =~= s); }','            if new_size < self.size {\n                self.size = new_size;\n            }\n        } else {\n            proof { assert(s.take(s.len() as int) =~= s); }')
def u6(s):
    a=s.index('        if offset > file_size {'); b=s.index('        let mut bio_segment',a); return s[:a]+s[b:]
def m(a,b,k=0,fn=None):
    def f(s):
        st=s.index(fn) if fn else 0
        for _ in range(k+1):
            i=s.index(a,st); st=i+1
        return s[:i]+b+s[i+len(a):]
    return f
R,W,Z='pub fn read_direct_at','pub fn write_direct_at','fn zero_range'
jobs={'undo_%d'%i:f for i,f in enumerate((u1,u2,u3,u4,u5,u6),1)}
def orig(s):
    for f in (u1,u2,u3,u4,u5,u6): s=f(s)
    return s
jobs['original']=orig
jobs.update({
 'm01 read: no alignment check of the buffer':m('!is_block_aligned(offset) || !is_block_aligned(writer.avail())','!is_block_aligned(offset)',0,R),
 'm02 read: no directory check':m('if self.is_directory {','if false {',0,R),
 'm03 read: offset > size for >=':m('if offset >= self.size { // FIX 4','if offset > self.size { // FIX 4',0,R),
 'm04 read: cur_offset not reset':m('cur_offset %= BLOCK_SIZE;','',0,R),
 'm05 read: next cluster only if cur_offset > cluster_size':m('cur_offset >= cluster_size','cur_offset > cluster_size',0,R),
 'm06 read: walk(1) -> walk(0)':m('cur_cluster.walk(1','cur_cluster.walk(0',0,R),
 'm07 read: one block too few':m('for _i in read_off / BLOCK_SIZE..end_block','for _i in read_off / BLOCK_SIZE + 1..end_block',0,R),
 'm08 read: tail not zeroed':m('zero_tail(&mut bio_segment, self.size - _i * BLOCK_SIZE);','',0,R),
 'm09 read: no flush of the page cache':m('self.page_cache.flush_range(read_off..read_off + read_len)?;','',0,R),
 'm10 read: end from size_allocated':m('let file_size = self.size;','let file_size = self.size_allocated;',0,R),
 'm11 write: size not updated':m('self.size = new_size;','',0,W),
 'm12 write: size = end_offset':m('self.size = new_size;','self.size = end_offset;',0,W),
 'm13 write: always resize':m('if end_offset > file_allocated_size {','if true {',0,W),
 'm14 write: resize only beyond size + 1 block':m('if end_offset > file_allocated_size {','if end_offset > file_allocated_size + BLOCK_SIZE {',0,W),
 'm15 write: no invalidate_range':m('self.page_cache.invalidate_range(start..end)?;','',0,W),
 'm16 write: no evict_range':m('self.page_cache.evict_range(start..end_offset)?;','',0,W),
 'm17 write: walk to file_size':m('walk_to_cluster_at_offset(offset,','walk_to_cluster_at_offset(file_size,',0,W),
 'm18 write: cur_offset dropped from the block number':m('? + cur_offset) / BLOCK_SIZE','?) / BLOCK_SIZE',0,W),
 'm19 write: gap zeroed one block short':m('self.zero_range(file_size, offset,','self.zero_range(file_size, offset - BLOCK_SIZE,',0,W),
 'm20 write: error of write_block ignored':m('            w?;\n','',0,W),
 'm21 write: returns end_offset':m('Ok(write_len)','Ok(end_offset)',0,W),
 'm22 resize: size_allocated not updated':m('self.size_allocated = new_size;','',0),
 'm23 resize: align_down for align_up':m('align_up(new_size, cluster_size)','align_down(new_size, cluster_size)',0),
 'm24 write: size updated before the loop':lambda s: rep(m('        self.size = new_size;\n','',0,W)(s),'        let mut bio_segment = [0u8; BLOCK_SIZE];\n        proof { lemma_others','        self.size = new_size;\n        let mut bio_segment = [0u8; BLOCK_SIZE];\n        proof { lemma_others'),
})
def run(name):
    f=name.split()[0]; path=(B+'/original.rs') if name=='original' else D+'/'+f+'.rs'
    s=P[:CUT]+jobs[name](P[CUT:]); assert s!=P
    if name=='original': s=re.sub(r' // FIX \d.*','',s)
    open(path,'w',encoding='utf8',newline='\n').write(s)
    rel=os.path.relpath(path,B).replace('\\','/')
    o=subprocess.run(['wsl.exe','-e','bash','-lc',f'bash -l /mnt/d/anneal-ostd-eval/routes/exfat-app/v.sh bottomup {rel} --multiple-errors 20 --num-threads 4'],capture_output=True,text=True,encoding='utf8',errors='replace').stdout
    r=re.search(r'(\d+) verified, (\d+) errors',o)
    L=s.split('\n'); det=[]
    for e in re.finditer(r'^error(?:\[\w+\])?: (.*)\n\s*--> \S+?:(\d+)',o,re.M):
        if e[1].startswith('aborting'): continue
        n=int(e[2]); fn=next((re.search(r'\bfn (\w+)',L[i])[1] for i in range(n-1,-1,-1) if re.search(r'\bfn (\w+)',L[i])),'?')
        det.append((fn,e[1],n,L[n-1].strip()[:110]))
    return name,(r.groups() if r else None),det
with cf.ThreadPoolExecutor(8) as ex: res=list(ex.map(run,jobs))
out=[]
for n,r,d in res:
    v='NO RESULT' if r is None else ('SURVIVES' if r[1]=='0' else 'rejected')
    out.append(f'{v:9} {n}: {r[0]+" verified, "+r[1]+" errors" if r else ""}')
    for x in d: out.append('            %s: %s, line %d: %s'%x)
open(D+'/result.txt','w',encoding='utf8',newline='\n').write('\n'.join(out)+'\n')
print('\n'.join(o for o in out if not o.startswith(' ')))
