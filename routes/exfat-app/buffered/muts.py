"""muts.py [name...]: writes original.rs and mutants/*.rs from proof.rs and verifies them, 5 at a time.
u_*: one fix undone; m*: mutations; p_*: assert(false) probes."""
import os,subprocess,concurrent.futures as cf,re,sys
B='D:/anneal-ostd-eval/routes/exfat-app/buffered/'
P=open(B+'proof.rs',encoding='utf8').read()
def ap(t,l):
    for a,b in l:
        assert t.count(a)==1,(t.count(a),a[:90]); t=t.replace(a,b)
    return t
B1=[('''        if self.size < offset { // FIX B1''','''        if false && self.size < offset { // FIX B1 undone; was''')]
B2a=[('self.cache_resize(new_size, min(align_up(file_size, BLOCK_SIZE), new_size), dev','self.cache_resize(new_size, file_size, dev')]
B2b=[('self.cache_resize(end_offset, min(align_up(file_size, BLOCK_SIZE), end_offset), dev','self.cache_resize(end_offset, file_size, dev')]
B3=[('''        // FIX B3: `invalidate_range(start..end)` was here; see below.
''','''        self.cache_invalidate_range(start..end, dev, Tracked(k), Tracked(&*own), Tracked(&mut *data), Ghost(s), Ghost(false))?; // FIX B3 undone
'''),('let r = self.cache_invalidate_range(start..end_offset, dev','let r: Result<()> = Ok(()); // was FIX B3: self.cache_invalidate_range(start..end_offset, dev')]
B4=[('''                    completion_result = Err(errno!(EIO));
''','''                    completion_result = Err(errno!(EIO));
                    let mut page = self.page_cache.pages.remove(idx).unwrap(); // FIX B4 undone
                    page.dirty = false;
                    self.page_cache.pages.store(idx, page);
''')]
F={}
F['u_B1']=B1;F['u_B2a']=B2a;F['u_B2b']=B2b;F['u_B3']=B3;F['u_B4']=B4
M={
'm01_sector_offset':('Ok(cluster_off / fs.sector_size() + sec_offset)','Ok(cluster_off / fs.sector_size())'),
'm02_logical_cluster':('self.get_physical_cluster((sector_id / sect_per_cluster) as ClusterID,','self.get_physical_cluster((sector_id / sect_per_cluster + 1) as ClusterID,'),
'm03_read_beyond_size':('} else if self.size <= idx * BLOCK_SIZE {','} else if self.size < idx * BLOCK_SIZE {'),
'm04_write_bio_zeros':('match self.submit_read_bio(','match self.submit_read_bio(' ),
'm05_not_dirty':('if written_size > 0 { // vmo/mod.rs:1042','if written_size > 4096 { // vmo/mod.rs:1042'),
'm06_tail_skipinit':('self.cache_write_pages(down_align_end, write_end, reader, false,','self.cache_write_pages(down_align_end, write_end, reader, true,'),
'm07_write_no_resize':('            max(new_size, file_size)\n        };','            new_size\n        };'),
'm08_gap_short':('self.cache_fill_zeros(self.size..offset, dev','self.cache_fill_zeros(self.size..align_down(offset, BLOCK_SIZE), dev'),
'm09_sync_range':('self.cache_flush_range(0..size, dev','self.cache_flush_range(0..align_down(size, BLOCK_SIZE), dev'),
'm10_read_no_flush':('self.cache_flush_range(read_off..read_off + read_len, dev','self.cache_flush_range(read_off..read_off, dev'),
'm11_evict_dirty':('Some(page) => !page.dirty, None => false','Some(page) => true, None => false'),
'm12_read_len':('let end = min(file_size, offset + writer.avail());\n            (start, end - start)\n        };\n        let ghost c =','let end = offset + writer.avail();\n            (start, end - start)\n        };\n        let ghost c ='),
'm13_inval_range':('let r = self.cache_invalidate_range(start..end_offset, dev','let r = self.cache_invalidate_range(start..end, dev'),
'm14_cap':('        self.page_cache.cap = new_cache_size;\n','        self.page_cache.cap = align_down(new_file_size, BLOCK_SIZE);\n'),
'm15_no_final_evict':('let r = self.cache_evict_range(start..end_offset, Tracked(k), Ghost(data.bytes()), Ghost(s2));','let r: Result<()> = Ok(());'),
'm16_no_dev_sync':('        dev.sync()?;\n',''),
'm17_uninit_kept':('if init { // an uninit','if true { // an uninit'),
'm18_size_early':('            let new_size = offset + write_len;\n            if new_size > file_size {\n','            let new_size = offset + write_len;\n            self.size = max(new_size, file_size);\n            if new_size > file_size {\n'),
}
M['m04_write_bio_zeros']=('BioStatus::Zeros => { page.data = [0u8; BLOCK_SIZE]; }','BioStatus::Zeros => { }')
for n,x in M.items(): F[n]=[x]
pv='proof { assert(false); }'
F['p_write_at_end']=[('            assert(c1 =~= c2);\n        }\n        Ok(write_len)\n    }\n\n    // inode.rs:619','            assert(c1 =~= c2);\n            assert(false);\n        }\n        Ok(write_len)\n    }\n\n    // inode.rs:619')]
F['p_direct_end']=[('        r?;\n        Ok(write_len)','        r?;\n        proof { assert(false); }\n        Ok(write_len)')]
F['p_sat_end']=[('    assert(w@ =~= old(r1)@);\n','    assert(w@ =~= old(r1)@);\n    assert(false);\n')]
F['p_sync_load_end']=[('    drop_cache(v, f)?;\n    pread(v, f, off, w)?;\n','    drop_cache(v, f)?;\n    pread(v, f, off, w)?;\n    assert(false);\n')]
os.makedirs(B+'mutants',exist_ok=True)
F['original']=B1+B2a+B2b+B3+B4
def run(n):
    f='original.rs' if n=='original' else 'mutants/'+n+'.rs'
    open(B+f,'w',encoding='utf8',newline='\n').write(ap(P,F[n]))
    o=subprocess.run(['wsl.exe','-e','bash','-lc','bash -l /mnt/d/anneal-ostd-eval/routes/exfat-app/v.sh buffered '+f+' --multiple-errors 5'],capture_output=True).stdout.decode('utf8','replace')
    open('mo_'+n+'.txt','w',encoding='utf8').write(o)
    m=re.search(r'results:: (.*)',o); 
    src=ap(P,F[n]).split('\n'); fn=[]
    for e in re.finditer(r'^error: (.*)\n\s+--> [^:]*:(\d+)',o,re.M):
        l=int(e[2]); 
        j=l-1
        while j and not re.search(r'\bfn \w+',src[j]): j-=1
        fn.append(re.search(r'fn (\w+)',src[j])[1]+':'+str(l)+' '+e[1][:45])
    return n,m[1] if m else 'NO RESULT '+o[:300],fn
names=sys.argv[1:] or list(F)
if __name__=='__main__':
    with cf.ThreadPoolExecutor(5) as ex:
        for n,r,fn in ex.map(run,names): print(n,'|',r,'|','; '.join(fn[:4]),flush=True)
