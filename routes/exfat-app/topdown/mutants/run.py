# Undoes the FIXes (original.rs, undo-*.rs), applies single-line mutations and vacuity probes to proof.rs, runs Verus on all in parallel.
import subprocess,re,os,sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); T=os.path.dirname(H)
P=open(T+'/proof.rs',encoding='utf-8').read()
def ed(t,l):
    for a,b,n in l:
        assert t.count(a)==n,(t.count(a),a); t=t.replace(a,b)
    return t
NEXT='''            if cur_offset >= cluster_size { // FIX 2: moved here from the end of the body%s
                proof { lemma_cursor_next(&**k, own.fat(), own.bits@, %s, cur_cluster, _i as int, q); }
                cur_cluster = cur_cluster.walk(1, Tracked(k), Tracked(%s))?;
                cur_offset %%= BLOCK_SIZE;
                proof { q = q + 1; }
            }
'''
R=NEXT%(', where it ran past the last cluster','s','own'); W=NEXT%('','s2','&*own')
def old(s): return '\n'.join(l for l in s.split('\n') if 'proof {' not in l).replace(' // FIX 2: moved here from the end of the body','').replace(', where it ran past the last cluster','')
END='            cur_offset += BLOCK_SIZE;\n        }\n'
RD=END+'        assert(writer@ =~= slice(cont'; WR=END+'\n        self.size = new_size;'
F={
1:[('cur_cluster.physical_cluster_start_offset(Tracked(k))? + cur_offset) / BLOCK_SIZE; // FIX 1: was cluster_id * cluster_size','cur_cluster.cluster_id() as usize * cluster_size + cur_offset) / BLOCK_SIZE;',2)],
2:[(R,'',1),(W,'',1),(RD,RD.replace('SIZE;\n','SIZE;\n'+old(R),1),1),(WR,WR.replace('SIZE;\n','SIZE;\n'+old(W),1),1)],
3:[('min(file_size, offset); // FIX 3: was rounded down to a sector, which cut the end of the file off','align_down(min(file_size, offset), sector_size);',1),
   ('min(file_size, offset + writer.avail()); // FIX 3: likewise','align_down(min(file_size, offset + writer.avail()), sector_size);',1),
   ('align_up(read_off + read_len, BLOCK_SIZE) / BLOCK_SIZE // FIX 3: was rounded down','(read_off + read_len) / BLOCK_SIZE',1),
   ('copy_from_block_limited(&bio_segment, min(BLOCK_SIZE, read_off + read_len - _i * BLOCK_SIZE))?; // FIX 3: whole block','copy_from_block(&bio_segment)?;',1)],
4:[('''        if read_len == 0 { // FIX 4: walking to the end of a full last cluster is an error in a FAT chain
            assert(writer@ =~= slice(cont, offset as int, avail));
            return Ok(0);
        }
''','',1)],
5:[('''            let r = self.zero_range(file_size, offset, dev, Tracked(k), Tracked(&*own), Tracked(&mut *data), Ghost(s2));
            proof { assert(safe(*self, **k, *old(own), *own, d0, data.bytes(), s, s2)); }
            r?;
''','',1)],
6:[('''        if new_num_clusters > u32::MAX as usize { // FIX 6: `as u32` truncated the number of clusters
            return Err(errno!(ENOSPC));
        }
''','',1)],
}
J={'undo-%d'%i:ed(P,F[i]) for i in F}
# apply in an order in which the strings still match
J['original']=ed(P,F[1]+F[2]+F[3]+F[4]+F[5]+F[6])
LOOPW='for _i in offset / BLOCK_SIZE..end_offset / BLOCK_SIZE'
i=P.index('    pub fn write_direct_at'); r0=P.index('    pub fn read_direct_at')
def inw(a,b): t=P[i:]; assert t.count(a)==1,(t.count(a),a); return P[:i]+t.replace(a,b)
def inr(a,b): t=P[r0:i]; assert t.count(a)>=1,a; return P[:r0]+t.replace(a,b,1)+P[i:]
J.update({
'm01-write-cursor-step':inw('cur_offset += BLOCK_SIZE;','cur_offset += 2 * BLOCK_SIZE;'),
'm02-write-cluster-end':inw('if cur_offset >= cluster_size {','if cur_offset > cluster_size {'),
'm03-write-walk-2':inw('cur_cluster.walk(1,','cur_cluster.walk(2,'),
'm04-write-size-end':inw('self.size = new_size;','self.size = end_offset;'),
'm05-write-size-kept':inw('self.size = new_size;',''),
'm06-write-start':inw('walk_to_cluster_at_offset(offset,','walk_to_cluster_at_offset(start,'),
'm07-write-first-block-lost':inw(LOOPW,'for _i in offset / BLOCK_SIZE + 1..end_offset / BLOCK_SIZE'),
'm08-write-last-block-lost':inw(LOOPW,'for _i in offset / BLOCK_SIZE..end_offset / BLOCK_SIZE - 1'),
'm09-write-no-extend':inw('if end_offset > file_allocated_size {','if offset > file_allocated_size {'),
'm10-resize-round-down':ed(P,[('let new_num_clusters = align_up(new_size, cluster_size) / cluster_size;','let new_num_clusters = new_size / cluster_size;',1)]),
'm11-resize-alloc-one-less':ed(P,[('extend_clusters(new_num_clusters - num_clusters,','extend_clusters(new_num_clusters - num_clusters - 1,',1)]),
'm12-resize-size-first':ed(P,[('self.size_allocated = new_size;\n','self.size_allocated = new_size; self.size = new_size;\n',1)]),
'm13-read-past-end':inr('let end = min(file_size, offset + writer.avail());','let end = offset + writer.avail();'),
'm14-read-cursor-step':inr('cur_offset += BLOCK_SIZE;',''),
'm15-read-returns-avail':inr('Ok(read_len)','Ok(writer.avail())'),
'm16-write-returns-0':inw('Ok(write_len)','Ok(0)'),
'm17-zero-too-late':ed(P,[('for x in from - _i * BLOCK_SIZE..BLOCK_SIZE\n','for x in from - _i * BLOCK_SIZE + 1..BLOCK_SIZE\n',1)]),
'v1-false-after-write':inw('        self.page_cache.evict_range(start..end_offset)?;','        assert(false);\n        self.page_cache.evict_range(start..end_offset)?;'),
'v2-false-after-read':inr('        Ok(read_len)','        assert(false);\n        Ok(read_len)'),
'v3-false-end-of-application':ed(P,[('v.files()[0] == d0);\n}','v.files()[0] == d0);\n    assert(false);\n}',1)]),
'v4-false-in-save-and-load':ed(P,[('    Ok(())\n}\n\npub fn pwrite','    assert(false);\n    Ok(())\n}\n\npub fn pwrite',1)]),
})
# Verified statement that the kernel's walk past the last cluster of a FAT chain always fails (defects 2 and 4); must be ACCEPTED.
J['probe-walk-past-end']=ed(P,[('// ===== Volume.wf is satisfiable','''proof fn lemma_no_next(fs: &ExfatFs, fat: FatMap, bits: Seq<bool>, s: Seq<u32>, c: ExfatChain)
    requires c.repr(fat, s), owned(bits, s), fs.wf(), bits.len() + 2 == fs.super_block.num_clusters, s.len() > 0, !c.contiguous(), ended(fat, s),
    ensures nth(*fs, fat, c.current, s.len()) is None,
{ c.lemma_repr_at(fs, fat, bits, s, s.len() - 1); }
fn defect4(c: &ExfatChain, size: usize, Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&FatOwn>, Ghost(s): Ghost<Seq<u32>>) -> (r: Result<ExfatChainPosition>)
    requires c.wf(**k), own.wf(**k), c.repr(own.fat(), s), owned(own.bits@, s), !c.contiguous(), ended(own.fat(), s), s.len() > 0,
        size == s.len() * k.super_block.cluster_size,
    ensures r is Err,
{
    proof { lemma_no_next(&**k, own.fat(), own.bits@, s, *c); lemma_div_unique(size as int, k.super_block.cluster_size as int, s.len() as int, 0); }
    c.walk_to_cluster_at_offset(size, Tracked(k), Tracked(own))
}
fn defect2(last: &ExfatChain, Tracked(k): Tracked<&Arc<ExfatFs>>, Tracked(own): Tracked<&FatOwn>, Ghost(s): Ghost<Seq<u32>>) -> (r: Result<ExfatChain>)
    requires last.wf(**k), own.wf(**k), last.repr(own.fat(), s), owned(own.bits@, s), !last.contiguous(), ended(own.fat(), s), s.len() == 1,
    ensures r is Err,
{
    proof { lemma_no_next(&**k, own.fat(), own.bits@, s, *last); }
    last.walk(1, Tracked(k), Tracked(own))
}
// ===== Volume.wf is satisfiable''',1)])
open(T+'/original.rs','w',encoding='utf-8',newline='\n').write(J['original'])
def go(n):
    f=H+'/'+n+'.rs'; open(f,'w',encoding='utf-8',newline='\n').write(J[n])
    p=subprocess.run(['wsl.exe','-e','bash','-lc','bash -l /mnt/d/anneal-ostd-eval/routes/exfat-app/v.sh topdown mutants/%s.rs --multiple-errors 10'%n],capture_output=True)
    o=(p.stdout+p.stderr).decode('utf-8','replace')
    m=re.search(r'(\d+) verified, (\d+) errors',o)
    L=J[n].split('\n'); out=[]
    for e in re.finditer(r'(?m)^error(?:\[\w+\])?: (.*)\n +--> [^:]*:(\d+)',o): out.append('    %s @%s: %s'%(e[1],e[2],L[int(e[2])-1].strip()[:150]))
    rustc=bool(re.search(r'error\[E',o))
    return '%-28s %s %s\n%s'%(n,'COMPILE ERROR' if rustc or not m else 'REJECTED' if int(m[2]) else 'ACCEPTED',m and m[0],'\n'.join(out))
if __name__=='__main__':
    ns=[n for n in J if len(sys.argv)<2 or any(a in n for a in sys.argv[1:])]
    with ThreadPoolExecutor(6) as ex: res=list(ex.map(go,ns))
    s='\n'.join(res)+'\n'
    if len(sys.argv)<2: open(H+'/result.txt','w',encoding='utf-8',newline='\n').write(s)
    sys.stdout.buffer.write(s.encode())
