#!/usr/bin/env python3
"""Apply one change at a time to ../parse.rs, run Verus on all in parallel, write results.txt.
`mut`: introduces a panic or an endless loop. `vac`: assert(false), to see that the premises are consistent."""
import os, re, subprocess
from concurrent.futures import ThreadPoolExecutor
d=os.path.dirname(os.path.abspath(__file__))
V=os.path.expanduser('~/routes/verus-7c69201/verus-x86-linux/verus')
src=open(d+'/../parse.rs',encoding='utf8').read()
def block(start,end):
    assert src.count(start)==1,start
    i=src.index(start); return src[i:src.index(end,i)+len(end)]
B='        }\n'
M=[
 ('mut','state machine: first entry need not be File','''                if matches!(dentry, ExfatDentry::File(_)) {''','''                if true {'''),
 ('mut','state machine: second entry Name, not Stream','''                if matches!(dentry, ExfatDentry::Stream(_)) {''','''                if matches!(dentry, ExfatDentry::Name(_)) {'''),
 ('mut','validate: "dentries not enough" dropped','''        if !matches!(status, ExfatValidateDentryMode::GetName(_))\n''','''        if false && !matches!(status, ExfatValidateDentryMode::GetName(_))\n'''),
 ('mut','read_from_iterator: end not checked','''            if dentry_result.is_none() {''','''            if false {'''),
 ('mut','read_from: end not checked','''        if primary_dentry_result.is_none() {''','''        if false {'''),
 ('mut','iterator new: size alignment not checked','''        if size.is_some() && !size.unwrap()''','''        if false && !size.unwrap()'''),
 ('mut','iterator next: size 0 not checked','''        if self.size.is_some() && self.size.unwrap() == 0 {''','''        if false {'''),
 ('mut','iterator next: end of cache not checked','''        if self.entry * DENTRY_SIZE >= self.page_cache.size() {''','''        if false {'''),
 ('mut','iterator next: entry not advanced','''        self.entry += 1;\n''',''),
 ('mut','to_le_bytes: one entry too far','''split_at_mut(i * DENTRY_SIZE)''','''split_at_mut((i + 1) * DENTRY_SIZE)'''),
 ('mut','to_dentries: end not clipped','''(start + EXFAT_FILE_NAME_LEN).min(self.0.len())''','''start + EXFAT_FILE_NAME_LEN'''),
 ('mut','to_dentries: copy length','''name[..end - start]''','''name[..EXFAT_FILE_NAME_LEN]'''),
 ('mut','to_dentries: start not advanced','''            start += EXFAT_FILE_NAME_LEN;\n''',''),
 ('mut','checksum_16: + instead of wrapping_add','''result.rotate_right(1).wrapping_add(value as u16)''','''result.rotate_right(1) + (value as u16)'''),
 ('mut','as_duration: month not checked','''        if month_result.is_err() {''','''        if false {'''),
 ('mut','as_duration: day not checked','''        if day_result.is_err() {''','''        if false {'''),
 ('mut','as_duration: time not checked','''        if time_result.is_err() {''','''        if false {'''),
 ('mut','adjust_time_zone: 0x40 - tz','''0x80_u8 - time_zone''','''0x40_u8 - time_zone'''),
 ('mut','MONTH_RANGE reversed','''pub const MONTH_RANGE: Range<usize> = 5..9;''','''pub const MONTH_RANGE: Range<usize> = 9..5;'''),
 ('mut','upcase: minimum size halved','''(dentry.size as usize) < UPCASE_MANDATORY_SIZE * UNICODE_SIZE''','''(dentry.size as usize) < UPCASE_MANDATORY_SIZE'''),
 ('mut','upcase: table index 2i+2','''buf[2 * i + 1]''','''buf[2 * i + 2]'''),
 ('mut','char_to_upcase: <= 128','''(value as usize) < UPCASE_MANDATORY_SIZE''','''(value as usize) <= UPCASE_MANDATORY_SIZE'''),
 ('mut','boot sector: cluster bits up to 40','''sector_size_bits as u32 > 25''','''sector_size_bits as u32 > 40'''),
 ('mut','boot sector: minimum sector bits 4','''pub const EXFAT_MIN_SECT_SIZE_BITS: u8 = 9;''','''pub const EXFAT_MIN_SECT_SIZE_BITS: u8 = 4;'''),
 ('mut','boot sector: cluster_count limit one too high','''cluster_count > 0xFFFF_FFF5''','''cluster_count > 0xFFFF_FFFE'''),
 ('vac','end of sat','''    let bytes = new.to_le_bytes();\n''','''    let bytes = new.to_le_bytes(); assert(false);\n'''),
 ('vac','end of as_duration','''        Ok(Duration::new(sec, nano_sec))''','''        assert(false); Ok(Duration::new(sec, nano_sec))'''),
 ('vac','iterator next, after the read','''        // The result is always OK.\n''','''        assert(false);\n'''),
 ('vac','upcase table loop','''            res.upcase_table[i] =''','''            assert(false); res.upcase_table[i] ='''),
 ('vac','validate, after the loop','''        if !self.verify_checksum() {''','''        assert(false); if !self.verify_checksum() {'''),
 ('vac','end of read_super_block','''        Ok(super_block)\n''','''        assert(false); Ok(super_block)\n'''),
]
def run(k):
    kind,name,a,b=M[k]
    if src.count(a)!=1: raise SystemExit(f'{name}: {src.count(a)} matches')
    p=f'{d}/_m{k}.rs'; open(p,'w',encoding='utf8').write(src.replace(a,b))
    try:
        t=subprocess.run(['timeout','300',V,'--crate-type=lib','--no-cheating','--num-threads','4','--multiple-errors','3',p],capture_output=True,text=True,cwd=d)
        o=t.stdout+t.stderr
        res=re.search(r'verification results:: (.*)',o)
        errs=[m[1] for m in re.finditer(r'^error[^:\n]*: (.*)\n\s*--> ',o,re.M)]
        r='SURVIVED' if t.returncode==0 else 'TIMEOUT' if t.returncode==124 else 'rejected' if res else 'BROKEN'
        return f'{kind} | {name} | {r} | {res[1] if res else "no result"} | {"; ".join(dict.fromkeys(errs))[:150]}'
    finally: os.remove(p)
with ThreadPoolExecutor(8) as ex: out=list(ex.map(run,range(len(M))))
print('\n'.join(out)); open(d+'/results.txt','w').write('\n'.join(out)+'\n')
