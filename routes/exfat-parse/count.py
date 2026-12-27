#!/usr/bin/env python3
"""Non-blank, non-comment lines of parse.rs by kind; uses the line heuristic of ../exfat-fat/count.py."""
import os, re, tempfile
d=os.path.dirname(os.path.abspath(__file__))
src=open(d+'/../exfat-fat/count.py').read().replace("\nfor f in ('stage_a.rs','fat.rs')","\nfor f in ()")
g={'__file__':d+'/x'}; exec(src,g)
s=open(d+'/parse.rs',encoding='utf8').read()
def cut(a,b):
    global s
    i=s.index(a); j=s.index(b,i); t=s[i:j]; s=s[:i]+s[j:]; return t
env=cut('mod env {','pub use env::*')+cut('pub mod time {','use crate::time::'); sat=s[s.index('// ===== checks of the spec'):]; s=s.replace(sat,'')
n=lambda t: len([x for x in t.split('\n') if x.strip() and not x.strip().startswith('//')])
t=tempfile.NamedTemporaryFile('w',suffix='.rs',dir=d,delete=False); t.write(s); t.close()
r=g['count'](os.path.basename(t.name)); os.remove(t.name)
r['trusted']+=n(env); r['sat']+=n(sat); print(r)
