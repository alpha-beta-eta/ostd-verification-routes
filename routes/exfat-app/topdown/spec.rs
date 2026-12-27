// ===== application-level specification (fixed; not to be weakened) =====
// What an application sees of a volume: every file is a sequence of bytes.
// Meaning in one sentence: what a program writes to a file is what it reads back, and no other file changes.

/// Contents after `pwrite(f, d, off)`: `d` at `off`, the rest kept, a gap behind the old end reads as zeros (POSIX).
pub open spec fn splice(s: Seq<u8>, off: int, d: Seq<u8>) -> Seq<u8> {
    Seq::new((if s.len() > off + d.len() { s.len() as int } else { off + d.len() }) as nat,
        |i: int| if off <= i < off + d.len() { d[i - off] } else if i < s.len() { s[i] } else { 0u8 })
}
/// What `pread(f, n, off)` returns: the bytes from `off` on, cut at the end of the file.
pub open spec fn slice(s: Seq<u8>, off: int, n: int) -> Seq<u8> {
    let a = if off < s.len() { off } else { s.len() as int };
    let b = if off + n < s.len() { off + n } else { s.len() as int };
    s.subrange(a, b)
}

// To be provided: `Volume` (the mounted file system with its open files and ghost tokens), its invariant `wf`,
// `files(self) -> Seq<Seq<u8>>` (contents of every file, computed from the bytes ON DISK), `healthy` (no I/O error),
// and the two calls below, which must run the kernel functions `write_direct_at` / `read_direct_at`.
//
// fn pwrite(v: &mut Volume, f: usize, off: usize, r: &mut VmReader) -> (res: Result<usize>)
//     requires old(v).wf(), f < old(v).files().len(), off and r@.len() multiples of 4096, r@.len() > 0, off + r@.len() <= i64::MAX
//     ensures
//         final(v).wf(), final(v).files().len() == old(v).files().len(),
//         forall|g: int| g != f ==> final(v).files()[g] == old(v).files()[g],                  // also on error
//         res is Ok ==> res->Ok_0 == old(r)@.len() && final(v).files()[f] == splice(old(v).files()[f], off, old(r)@),
//         old(v).healthy() && old(r).mapped() && off + old(r)@.len() <= old(v).files()[f].len() ==> res is Ok,   // no spurious error
//
// fn pread(v: &Volume, f: usize, off: usize, w: &mut VmWriter) -> (res: Result<usize>)
//     requires v.wf(), f < v.files().len(), off and w.avail multiples of 4096, off + avail <= i64::MAX, old(w)@.len() == 0
//     ensures
//         res is Ok ==> final(w)@ == slice(v.files()[f], off, old(w).avail) && res->Ok_0 == final(w)@.len(),
//         v.healthy() && old(w).mapped() ==> res is Ok,                                         // no spurious error
//
// The application, and the top theorem (its body calls only pwrite and pread):
//
// fn save_and_load(v: &mut Volume, f: usize, off: usize, r: &mut VmReader, w: &mut VmWriter) -> (res: Result<()>)
//     requires the above for both calls, old(w).avail == old(r)@.len()
//     ensures
//         res is Ok ==> final(w)@ == old(r)@,
//         forall|g: int| g != f ==> final(v).files()[g] == old(v).files()[g],
//         (healthy, mapped, inside the file) ==> res is Ok,
