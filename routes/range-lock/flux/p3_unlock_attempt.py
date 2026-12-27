#!/usr/bin/env python3
# Experiment, expected to FAIL: state the "unlocked bytes are free" half of P3 for `unlock` as an
# element type of the returned Vec, with RangeLock indexed by its owner as well.
s = open("range_lock_flux_rw.rs", encoding="utf-8").read()
def r(a, b):
    global s
    assert s.count(a) >= 1, a
    s = s.replace(a, b)
r("pub struct RangeLockOwner(pub usize);", "#[flux_rs::refined_by(id: int)]\npub struct RangeLockOwner(#[flux_rs::field(usize[id])] pub usize);")
r("refined_by(ty: RangeLockType, range: FileRange)", "refined_by(owner: RangeLockOwner, ty: RangeLockType, range: FileRange)")
r("RangeLock { owner: RangeLockOwner,", "RangeLock { #[flux_rs::field(RangeLockOwner[owner])] owner: RangeLockOwner,")
r("-> RangeLock[type_, range]", "-> RangeLock[owner, type_, range]")
r("RangeLock[a.ty,", "RangeLock[a.owner, a.ty,")
r("RangeLock[l.ty,", "RangeLock[l.owner, l.ty,")
r("    pub fn owner(&self)", "    #[flux_rs::sig(fn(&RangeLock[@l]) -> RangeLockOwner[l.owner])]\n    pub fn owner(&self)")
r("    impl std::clone::Clone for FileRange {", """    impl std::cmp::PartialEq for RangeLockOwner {
        #[reft] fn is_eq(self: RangeLockOwner, other: RangeLockOwner, res: bool) -> bool { res <=> (self == other) }
        #[reft] fn is_ne(self: RangeLockOwner, other: RangeLockOwner, res: bool) -> bool { res <=> (self != other) }
        fn eq(&RangeLockOwner[@a], other: &RangeLockOwner[@b]) -> bool[a == b];
    }
    impl std::clone::Clone for RangeLockOwner {
        #[reft] fn cloned(old: RangeLockOwner, new: RangeLockOwner) -> bool { new == old }
        fn clone(&RangeLockOwner[@r]) -> RangeLockOwner[r];
    }
    impl std::clone::Clone for FileRange {""")
i = s.index("lock: &RangeLock)\n    ensures list")
s = s[:i] + s[i:].replace("lock: &RangeLock)", "lock: &RangeLock[@k])", 1).replace(
    "{l: l.ty != RangeLockType::Unlock}",
    "{l: l.ty != RangeLockType::Unlock && (l.owner == k.owner => !overlaps(l.range, k.range))}", 1)
s = s.replace("    qualifier NotUnlock", "    qualifier Free(l: RangeLock, k: RangeLock) { l.owner == k.owner => !overlaps(l.range, k.range) }\n    qualifier NotUnlock")
open("p3_unlock_attempt.rs", "w", encoding="utf-8", newline="\n").write(s)
