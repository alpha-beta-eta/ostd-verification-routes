#!/usr/bin/env python3
"""Non-blank, non-comment lines by kind. Line-based heuristic (brace matching), about +-5%."""
import re,sys,os
d=os.path.dirname(os.path.abspath(__file__))
def delta(l): return sum(l.count(c) for c in '{([')-sum(l.count(c) for c in '})]')
def count(f):
    L=[re.sub(r'\s*//.*','',x.rstrip()) for x in open(d+'/'+f)]
    L=[x for x in L if x.strip()]
    n=dict(exec=0,spec=0,proof=0,trusted=0,sat=0); i=0
    def item(i):  # end of the item starting at i
        k=i; dep=0; seen=False
        while True:
            dep+=delta(L[k])
            if '{' in L[k] and not re.match(r'\s*(requires|ensures)',L[k]): seen=True
            if dep<=0 and (L[k].rstrip().endswith((';','}')) ) : return k+1
            k+=1
    clause=None
    sat=False
    while i<len(L):
        l=L[i]; t=l.strip()
        if re.match(r'(pub )?fn (sat|make_fs)\b',t): sat=True
        if sat: n['sat']+=1; i+=1; continue
        if t.startswith(('#[verifier::external_body]','#[verifier::external_type','pub assume_specification')):
            j=i
            while L[j].strip().startswith('#['): j+=1
            e=item(j); n['trusted']+=e-i; i=e; clause=None; continue
        if re.match(r'(pub )?uninterp',t): n['trusted']+=1; i+=1; continue
        if re.match(r'(pub )?(open |closed )?spec fn',t): e=item(i); n['spec']+=e-i; i=e; continue
        if re.match(r'(pub )?proof fn',t): e=item(i); n['proof']+=e-i; i=e; continue
        if re.match(r'(proof \{|assert|let ghost|let tracked)',t): e=item(i); n['proof']+=e-i; i=e; continue
        if re.match(r'(requires|ensures)\b',t): clause='spec'
        elif re.match(r'(invariant|decreases)\b',t): clause='proof'
        if clause:
            if t=='{' : clause=None; n['exec']+=1
            elif re.match(r'\{ .*\}$',t): clause=None; n['exec']+=1
            else: n[clause]+=1
            i+=1; continue
        n['exec']+=1; i+=1
    return n
for f in ('stage_a.rs','fat.rs'): print(f,count(f))
