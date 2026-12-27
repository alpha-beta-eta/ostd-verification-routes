"""base.rs = the finished FAT proof + the direct I/O code without contracts (common start of both experiments)."""
from pathlib import Path
s = Path('../exfat-fat/fat.rs').read_text(encoding='utf-8').rstrip()
end = '} // verus!'; assert s.endswith(end); i = len(s) - len(end)
def sub(a, b):
    global s; assert s.count(a) == 1, (a, s.count(a)); s = s.replace(a, b)
s = s[:i]
sub('pub enum Error { EIO, EINVAL, ENOSPC }', 'pub enum Error { EIO, EINVAL, ENOSPC, EISDIR, EFAULT }')
sub('    pub uninterp spec fn id(self) -> int;\n    /// Capacity', '    pub uninterp spec fn id(self) -> int;\n    /// No operation reports an I/O error.\n    pub uninterp spec fn healthy(self) -> bool;\n    /// Capacity')
sub("else { old(buf)@[i] }),\n            r is Err ==> r->Err_0 == Error::EIO,\n    { unimplemented!() }", "else { old(buf)@[i] }),\n            r is Err ==> r->Err_0 == Error::EIO && !self.healthy(),\n    { unimplemented!() }")
sub("r is Err ==> final(m).bytes() == old(m).bytes() && r->Err_0 == Error::EIO,\n    { unimplemented!() }", "r is Err ==> final(m).bytes() == old(m).bytes() && r->Err_0 == Error::EIO && !self.healthy(),\n    { unimplemented!() }")
sub("range: std::ops::Range<usize>) -> (r: Result<()>)\n        ensures r is Err ==> r->Err_0 == Error::EIO,\n    { unimplemented!() }", "range: std::ops::Range<usize>) -> (r: Result<()>)\n        ensures r is Err ==> r->Err_0 == Error::EIO && !self.healthy(),\n    { unimplemented!() }")
Path('base.rs').write_text(s + Path('direct.part.rs').read_text(encoding='utf-8'), encoding='utf-8', newline='\n')
