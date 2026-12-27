"""sim.py "bits: vec![false;100], num_free_cluster: 100, num_clusters: 102": replaces the trusted bodies of original.rs and
proof.rs by working ones and adds a main; writes sim_*.rs to the current directory. Compile with verus --no-verify --compile."""
import sys
B='D:/anneal-ostd-eval/routes/exfat-app/buffered/'
bodies='''{ let p=self.p.lock().unwrap(); for i in 0..4 { if offset+i<p.len() { buf[i]=p[offset+i]; } } Ok(()) }
{ let mut p=self.p.lock().unwrap(); for i in 0..4 { if offset+i<p.len() { p[offset+i]=buf[i]; } } Ok(()) }
{ Ok(()) }
{ self.m.get(k) }
{ self.m.insert(k,v); }
{ Ok(()) }
{ (PageCache{p:std::sync::Mutex::new(vec![0u8;size])}, Tracked::assume_new()) }
{ LruCache{m:Default::default()} }
{ if FAIL.load(O) {return Err(Error::EIO);} buf.copy_from_slice(&self.p.lock().unwrap()[bid*4096..bid*4096+4096]); Ok(()) }
{ if FAIL.load(O) {return Err(Error::EIO);} self.p.lock().unwrap()[bid*4096..bid*4096+4096].copy_from_slice(buf); Ok(()) }
{ self.a }
{ let n=self.a.min(4096); self.v.extend_from_slice(&b[..n]); self.a-=n; Ok(()) }
{ self.v.len() }
{ let n=self.v.len().min(4096); if self.fault<n {return Err(Error::EFAULT);} b[..n].copy_from_slice(&self.v[..n]); self.v.drain(..n); self.fault-=n; Ok(()) }
{ self.read_block(bid,buf,Tracked::assume_new()).map(|_|BioStatus::Complete).or(Ok(BioStatus::IoError)) }
{ self.write_block(bid,buf,Tracked::assume_new()).map(|_|BioStatus::Complete).or(Ok(BioStatus::IoError)) }
{ Ok(()) }
{ [0xAA;4096] }
{ PageMap{p:Default::default()} }
{ self.p.get(&i) }
{ self.p.insert(i,p); }
{ self.p.remove(&i) }
{ let n=limit.min(4096-off); self.v.extend_from_slice(&b[off..off+n]); self.a-=n; Ok(()) }
{ let n=self.v.len().min(4096-off); let g=n.min(self.fault); b[off..off+g].copy_from_slice(&self.v[..g]); if g<n {return Err((Error::EFAULT,g));} self.v.drain(..n); self.fault=self.fault.saturating_sub(n); Ok(n) }
{ VmReader{v:vec![0;n],fault:usize::MAX} }
{ let n=limit.min(self.a); self.v.extend_from_slice(&b[..n]); self.a-=n; Ok(()) }'''.split('\n')
main='''
use std::sync::atomic::{AtomicBool,Ordering::SeqCst as O};
static FAIL: AtomicBool = AtomicBool::new(false);
static EXCL: AtomicBool = AtomicBool::new(false);
fn vol() -> Volume {
    FAIL.store(false,O); EXCL.store(false,O);
    let boot = ExfatBootSector { fat_offset: 128, fat_length: 128, cluster_offset: 256, cluster_count: 100, root_cluster: 5, sector_size_bits: 9, sector_per_cluster_bits: 3, num_fats: 1 };
    let sb = read_super_block(boot).ok().unwrap();
    let bitmap = ExfatBitmap { BITMAPFIELDS };
    // The free part of the disk holds the bytes of deleted files.
    let dev = BlockDevice{p:std::sync::Mutex::new(vec![b'S'; 256*512+100*4096])};
    make_volume(dev, Tracked::assume_new(), bitmap, sb)
}
fn rd(b:u8,n:usize)->VmReader { VmReader{v:vec![b;n],fault:usize::MAX} }
fn show(v:&[u8])->String { let mut o=String::new(); let mut i=0; while i<v.len() { let mut j=i; while j<v.len()&&v[j]==v[i] {j+=1;} o+=&format!("{:?}x{} ",v[i] as char,j-i); i=j; } o }
fn get(v:&mut Volume,off:usize,n:usize,direct:bool)->String { let mut w=VmWriter{v:vec![],a:n};
    let r=if direct {pread(v,0,off,&mut w)} else {pread_buffered(v,0,off,&mut w)}; format!("{} {}",e(&r),show(&w.v)) }
fn e<T>(r:&Result<T>)->&'static str { match r {Ok(_)=>"Ok",Err(Error::EIO)=>"EIO",Err(Error::EFAULT)=>"EFAULT",Err(_)=>"Err"} }
fn main() {
    let mut v=vol();
    println!("B1  pwrite(8192,'x',1)={}", e(&pwrite_buffered(&mut v,0,8192,&mut rd(b'x',1))));
    println!("    pread(0,8193) = {}", get(&mut v,0,8193,false));
    let mut v=vol();
    println!("B3  pwrite(0,'A',8192, second page unmapped)={}", e(&pwrite_buffered(&mut v,0,0,&mut VmReader{v:vec![b'A';8192],fault:4096})));
    println!("    O_DIRECT pwrite(0,'B',4096)={}", e(&pwrite(&mut v,0,0,&mut rd(b'B',4096))));
    println!("    pread(0,4096) = {}", get(&mut v,0,4096,false));
    println!("    fsync={}", e(&fsync(&mut v,0))); println!("    O_DIRECT pread(0,4096) = {}", get(&mut v,0,4096,true));
    let mut v=vol();
    println!("B4  pwrite(0,'A',4096)={}", e(&pwrite_buffered(&mut v,0,0,&mut rd(b'A',4096)))); FAIL.store(true,O);
    println!("    fsync, device fails={}", e(&fsync(&mut v,0))); FAIL.store(false,O);
    println!("    fsync, device works={}", e(&fsync(&mut v,0)));
    println!("    pread(0,4096) = {}   O_DIRECT = {}", get(&mut v,0,4096,false), get(&mut v,0,4096,true));
    std::panic::set_hook(Box::new(|i| println!("    {}", i.payload().downcast_ref::<&str>().unwrap_or(&"panic"))));
    let _=std::panic::catch_unwind(||{ let mut v=vol();
      println!("B2a pwrite(0,'A',100)={}", e(&pwrite_buffered(&mut v,0,0,&mut rd(b'A',100)))); let _=fsync(&mut v,0); let _=drop_cache(&mut v,0);
      println!("    (page written back and reclaimed) pwrite(100,'B',1)={}", e(&pwrite_buffered(&mut v,0,100,&mut rd(b'B',1)))); });
    let _=std::panic::catch_unwind(||{ let mut v=vol();
      println!("B2b pwrite(0,'A',100)={}", e(&pwrite_buffered(&mut v,0,0,&mut rd(b'A',100))));
      println!("    O_DIRECT pwrite(0,'B',4096)={}", e(&pwrite(&mut v,0,0,&mut rd(b'B',4096))));
      println!("    pread(0,4096) = {}", get(&mut v,0,4096,false)); });
}
'''
for n in ['original','proof']:
    t=open(B+n+'.rs',encoding='utf8').read()
    ps=t.split('{ unimplemented!() }'); assert len(ps)==len(bodies)+1,(len(ps),len(bodies))
    o=ps[0]
    for b,p in zip(bodies,ps[1:]): o+=b+p
    o=o.replace('pub struct VmReader { v: Vec<u8> }','pub struct VmReader { v: Vec<u8>, fault: usize }')
    # The write lock of the inode, a ghost flag in the proof, is made executable.
    import re
    o=re.sub(r'let r = (self\.cache_resize\([^;]*Ghost\(true\)\));',r'sim_lock(true); let r = \1; sim_lock(false);',o)
    o=re.sub(r'(        if self.size_allocated <= idx \* BLOCK_SIZE \{)',r'        sim_read();\n\1',o)
    assert o.count('sim_lock(true')==2 and o.count('sim_read')==2
    st=re.search(r'pub struct ExfatBitmap \{(.*?)\n\}',o,re.S)[1]
    i=o.rindex('} // verus!'); o=o[:i]+'''#[verifier::external_body] fn sim_lock(x: bool) { EXCL.store(x,O); }
#[verifier::external_body] fn sim_read() { if EXCL.load(O) { panic!("HANG: inner.read() while this thread holds inner.write()"); } }
'''+o[i:]
    o+=main.replace('BITMAPFIELDS',sys.argv[1])
    open('sim_'+n+'.rs','w',encoding='utf8',newline='\n').write(o)
