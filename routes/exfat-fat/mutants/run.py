#!/usr/bin/env python3
"""Apply one change at a time to ../fat.rs or ../stage_a.rs, run Verus, write results.txt. Each old text must occur exactly once."""
import os, re, subprocess
d=os.path.dirname(os.path.abspath(__file__))
V=os.path.expanduser('~/routes/verus-7c69201/verus-x86-linux/verus')
def block(s,start,end):
    i=s.index(start); return s[i:s.index(end,i)+len(end)]
fat=open(d+'/../fat.rs').read(); sta=open(d+'/../stage_a.rs').read()
F='fat.rs'; A='stage_a.rs'
END8='        }\n'
M=[ # (kind, name, file, old, new)
 ('fix','F1 u8 sum',A,"boot_sector.sector_per_cluster_bits as u32 + boot_sector.sector_size_bits as u32 > 25","boot_sector.sector_per_cluster_bits + boot_sector.sector_size_bits > 25"),
 ('fix','F2 cluster_count + 2',A,block(sta,"    if boot_sector.cluster_count > ","    }\n"),""),
 ('fix','F3 write_next_fat validity check',F,block(fat,"        if !self.is_valid_cluster(cluster) { // F3",END8),""),
 ('fix','F4 cluster_to_off underflow',A,block(sta,"        if !self.is_valid_cluster(cluster) { // F4",END8),""),
 ('fix','F5 <= in is_valid_cluster',A,"cluster < self.super_block.num_clusters // F5","cluster <= self.super_block.num_clusters // F5"),
 ('fix','F6 contiguous range check in new',A,block(sta,"        if clusters > 0 && !chain.fat_in_use() { // F6","            }\n        }\n"),""),
 ('fix','F7 physical offset underflow',A,block(sta,"        if self.current < EXFAT_RESERVED_CLUSTERS { // F7",END8),""),
 ('fix','F8 steps as u32',F,block(fat,"        if steps > self.num_clusters as usize { // F8",END8),""),
 ('fix','F9 cyclic FAT',A,block(sta,"                        if cnt >= self.fs(Tracked(k)).super_block().num_clusters { // F9","                        }\n"),""),
 ('fix','F10 mirror condition',A,"if boot_sector.num_fats == 2 { // F10","if block.num_fat_sectors == 2 { // F10"),
 ('fix','F12 error for range past the heap',F,"if matches!(bitmap.is_cluster_range_unused(clusters.start..clusters.end), Ok(true)) {","if bitmap.is_cluster_range_unused(clusters.start..clusters.end)? {"),
 ('fix','F13 current_end + num',F,"current_end.saturating_add(num_to_be_allocated)","current_end + num_to_be_allocated"),
 ('fix','F14 returned cluster',F,"return Ok(current_end);","return Ok(start_cluster);"),
 ('fix','F15 set_unused(0xFFFFFFFF)',A,block(sta,"            if !fs.is_valid_cluster(cur_cluster) { // F15","            }\n"),""),
 ('fix','F13 current_end + num',A,"current_end.saturating_add(num_to_be_allocated)","current_end + num_to_be_allocated"),
 ('mut','read position 8*c',F,"            sb.fat1_start_sector * sector_size as u64 + (cluster as u64) * FAT_ENTRY_SIZE as u64;\n        assert(self.in_fat(cluster as int, position as int)); // P1","            sb.fat1_start_sector * sector_size as u64 + (cluster as u64) * 8;\n        assert(true); // P1"),
 ('mut','read_next_fat caches value 0',F,"        cell.0.put(cluster, value);","        cell.0.put(cluster, 0);"),
 ('mut','write_next_fat does not update cache',F,"        cell.0.put(cluster, raw_value);\n",""),
 ('mut','count starts at 0',F,"let mut cnt: u32 = 1;","let mut cnt: u32 = 0;"),
 ('mut','walk one step short',F,"for _i in 0..steps\n","for _i in 1..steps\n"),
 ('mut','walk keeps num_clusters',F,"Some(self.num_clusters - steps)","Some(self.num_clusters)"),
 ('mut','alloc: prev_cluster not advanced',F,"            prev_cluster = cur_cluster;\n",""),
 ('mut','alloc: no end marker',F,"fs.write_next_fat(prev_cluster, FatValue::EndOfChain, sync, Tracked(own))?;","fs.write_next_fat(prev_cluster, FatValue::Free, sync, Tracked(own))?;"),
 ('mut','alloc: bitmap not marked',F,"            bitmap.set_used(cur_cluster, sync)?;\n",""),
 ('mut','extend: no ENOSPC check',A,"if num_to_be_allocated > bitmap.num_free_clusters() {","if false {"),
 ('mut','extend: flag not changed after break',F,"                self.set_flags(FatChainFlags::ALLOC_POSSIBLE);\n",""),
 ('mut','extend: tail = walk(0)',F,"self.walk(num_clusters - 1, Tracked(k)","self.walk(0, Tracked(k)"),
 ('mut','remove: no end marker on new tail',F,"write_next_fat(tail_cluster, FatValue::EndOfChain, sync, Tracked(own))?;","write_next_fat(tail_cluster, FatValue::Free, sync, Tracked(own))?;"),
 ('mut','remove: num_clusters unchanged',F,"        self.num_clusters -= drop_num;\n",""),
 ('mut','remove: early end accepted',F,"                    if i != drop_num - 1 {","                    if false {"),
 ('mut','read_next_fat never releases lock',F,"        cell.0.put(cluster, value);\n        guard.release_write(cell);\n","        cell.0.put(cluster, value);\n"),
 ('mut','mirror FAT not written',F,"        if sb.fat1_start_sector != sb.fat2_start_sector {\n            let mirror","        if false {\n            let mirror"),
 ('mut','write_next_fat never flushes',F,"        if sync {\n            self.sync_meta_at(position","        if false {\n            self.sync_meta_at(position"),
 ('vac','assert(false) at end of sat',F,"    assert(c.num_clusters == 1 && c.current == s1[0]) by { assert(s2.take(1)[0] == s1[0]); }\n","    assert(false);\n"),
 ('vac','assert(false) in extend after linking',F,"        proof { lemma_link(f3, own.fat(), s, t); }\n","        proof { lemma_link(f3, own.fat(), s, t); assert(false); }\n"),
 ('vac','assert(false) in alloc loop',F,"                t = t1;\n","                t = t1; assert(false);\n"),
 ('vac','assert(false) at end of remove',F,"        self.num_clusters -= drop_num;\n","        self.num_clusters -= drop_num; assert(false);\n"),
 ('vac','assert(false) at end of write_next_fat',F,"            proof { self.lemma_frame(m1, own.meta.bytes(), mirror_position as int); }\n","            proof { self.lemma_frame(m1, own.meta.bytes(), mirror_position as int); assert(false); }\n"),
]
# F11: original order, the cache is updated last
upd=block(fat,"        // F11: moved up","        assert(own.wf(*self));\n")
wr=block(fat,"    pub fn write_next_fat","\n    }\n")
wr2=wr.replace(upd,"").replace("        Ok(())\n",upd+"\n        Ok(())\n")
M.insert(10,('fix','F11 cache updated last',F,wr,wr2))
out=[]
for kind,name,f,a,b in M:
    src=fat if f==F else sta
    if src.count(a)!=1: raise SystemExit(f'{name}: {src.count(a)} matches')
    p=d+'/_m.rs'; open(p,'w').write(src.replace(a,b))
    try:
        t=subprocess.run(['timeout','120',V,'--crate-type=lib','--multiple-errors','3',p],capture_output=True,text=True,cwd=d)
        o=t.stdout+t.stderr
        res=re.search(r'verification results:: (.*)',o)
        errs=[]
        for m in re.finditer(r'^error[^:\n]*: (.*)\n\s*--> [^:]*:(\d+)',o,re.M): errs.append(f'{m[1]}')
        r='SURVIVED' if t.returncode==0 else ('TIMEOUT' if t.returncode==124 else 'rejected')
        line=f'{kind} | {name} | {f} | {r} | {res[1] if res else "no result"} | {"; ".join(dict.fromkeys(errs))[:170]}'
    finally: os.path.exists(p) and os.remove(p)
    print(line,flush=True); out.append(line)
open(d+'/results.txt','w').write('\n'.join(out)+'\n')
