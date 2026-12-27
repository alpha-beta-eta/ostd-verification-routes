# Executable model of the ORIGINAL direct I/O code (base.rs, last section), used to check the concrete inputs in REPORT.md.
# Volume: 512-byte sectors, 4096-byte clusters, FAT at sector 128, cluster heap at sector 256, 100 clusters.
BS=CS=4096; HEAP=256*512; FAT0=128*512; SECT=512; N=102
class Err(Exception): pass
class File:
    def __init__(s,cl,size,contig): s.cur=cl[0] if cl else 0; s.num=len(cl); s.contig=contig; s.size=size; s.alloc=size; s.cl=cl
class Vol:
    def __init__(v,files,fixed_addr=True):
        v.disk=bytearray(b'S'*(HEAP+100*CS)); v.files=files; v.used={c for f in files for c in f.cl}; v.fixed=fixed_addr; v.log=[]
        v.fat={}
        for n,f in enumerate(files):
            for i,c in enumerate(f.cl):
                v.disk[HEAP+(c-2)*CS:HEAP+(c-1)*CS]=bytes([65+n])*CS
                if not f.contig: v.fat[c]=f.cl[i+1] if i+1<len(f.cl) else 'EOF'
    def walk(v,ch,n):
        cur,num,contig=ch
        if n>num: raise Err('EINVAL')
        if contig: return (cur+n,num-n,contig)
        for _ in range(n):
            if not isinstance(v.fat.get(cur),int): raise Err('EIO')
            cur=v.fat[cur]
        return (cur,num-n,contig)
    # fixed_addr=True isolates the other defects from defect 1
    def bid(v,c,o): return ((HEAP+(c-2)*CS if v.fixed else c*CS)+o)//BS
    def content(v,f): return b''.join(bytes(v.disk[HEAP+(c-2)*CS:HEAP+(c-1)*CS]) for c in f.cl)[:f.size]
    def read(v,f,off,n):
        dn=lambda x:x//SECT*SECT
        ro=dn(min(f.size,off)); rl=dn(min(f.size,off+n))-ro; out=b''
        ch=v.walk((f.cur,f.num,f.contig),ro//CS); co=ro%CS
        for _ in range(ro//BS,(ro+rl)//BS):
            b=v.bid(ch[0],co); v.log.append(b*BS); out+=bytes(v.disk[b*BS:b*BS+BS]); co+=BS
            if co>=CS: ch=v.walk(ch,1); co%=BS
        return rl,out
    def write(v,f,off,d):
        end=off+len(d)
        if end>f.size and end>f.alloc:
            nn=((end+CS-1)//CS) & 0xffffffff        # `as u32`
            if nn>f.num:                            # only the contiguous case and the empty file are modelled
                k=nn-f.num; a=f.cur+f.num if f.num else next(c for c in range(2,N) if c not in v.used)
                t=list(range(a,a+k)); assert not set(t)&v.used and f.contig
                if not f.num: f.cur=a
                f.num+=k; f.cl=f.cl+t; v.used|=set(t)
            elif nn<f.num: f.num=nn; v.used-=set(f.cl[nn:]); f.cl=f.cl[:nn]
            f.alloc=end
        ch=v.walk((f.cur,f.num,f.contig),off//CS); co=off%CS
        for i in range(off//BS,end//BS):
            b=v.bid(ch[0],co); v.log.append(b*BS); v.disk[b*BS:b*BS+BS]=d[i*BS-off:i*BS-off+BS]; co+=BS
            if co>=CS: ch=v.walk(ch,1); co%=BS
        f.size=max(f.size,end); return len(d)
def t(g):
    try: return g()
    except Err as e: return 'Err(%s)'%e
W=b'w'*BS
v=Vol([File([16],BS,True)],False); r=t(lambda:v.write(v.files[0],0,W))
print('1 write:',r,'device offset',v.log,'heap starts at',HEAP,'FAT at',FAT0,'content on disk == data:',v.content(v.files[0])==W)
v=Vol([File([16],BS,True)],False); r=t(lambda:v.read(v.files[0],0,BS)); print('1 read :',r[0],'bytes, equal to the file:',r[1]==v.content(v.files[0]))
v=Vol([File([5],BS,False)]); print('2 read :',t(lambda:v.read(v.files[0],0,BS)),' write:',t(lambda:v.write(v.files[0],0,W)))
v=Vol([File([5],1000,True)]); r=v.read(v.files[0],0,BS); print('3 read of a 1000-byte file: returns',r[0],'bytes copied',len(r[1]))
v=Vol([File([5],BS,False)]); print('4 read at the end:',t(lambda:v.read(v.files[0],BS,BS)))
v=Vol([File([],0,True)]); f=v.files[0]; r=t(lambda:v.write(f,BS,W)); print('5 write at 4096 of an empty file:',r,'first bytes of the gap',v.content(f)[:4])
v=Vol([File([5],BS,True),File([6],BS,True)]); a,b=v.files; c=v.content(b); r=t(lambda:v.write(a,2**44,W)); print('6 write at 2^44:',r,'num_clusters',a.num,'size_allocated',a.alloc)
r=t(lambda:v.write(a,BS,W)); print('6 write at 4096:',r,'other file unchanged:',v.content(b)==c)
