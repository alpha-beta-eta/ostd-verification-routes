// SPDX-License-Identifier: MPL-2.0
// Bounded check of P1-P3 (see ../SPEC.md) for at most N locks already in the list.
//   kani proofs.rs --harness insert_2
include!("../range_lock_core.rs");

/// Stand-in for std's Vec that shadows it in the included code: a fixed array and a length, no
/// heap. The heap version makes CBMC reason about byte-level memmove and needs over 9 GB for one
/// lock. Everything but push/insert/remove comes from the slice behind Deref. Trusted.
const CAP: usize = 6;
pub struct Vec<T> { a: [T; CAP], n: usize }
impl<T> core::ops::Deref for Vec<T> { type Target = [T]; fn deref(&self) -> &[T] { &self.a[..self.n] } }
impl<T> core::ops::DerefMut for Vec<T> { fn deref_mut(&mut self) -> &mut [T] { &mut self.a[..self.n] } }
impl<T: Clone> Vec<T> {
    /// Shadows slice::swap, whose byte-wise ptr::swap is expensive for CBMC.
    pub fn swap(&mut self, i: usize, j: usize) {
        assert!(i < self.n && j < self.n);
        let t = self.a[i].clone();
        self.a[i] = self.a[j].clone();
        self.a[j] = t;
    }
    pub fn push(&mut self, x: T) { assert!(self.n < CAP); self.a[self.n] = x; self.n += 1; }
    pub fn insert(&mut self, i: usize, x: T) {
        assert!(i <= self.n);
        self.push(x);
        let mut k = self.n - 1;
        while k > i { self.swap(k, k - 1); k -= 1; }
    }
    pub fn remove(&mut self, i: usize) -> T {
        assert!(i < self.n);
        let mut k = i;
        while k + 1 < self.n { self.swap(k, k + 1); k += 1; }
        self.n -= 1;
        self.a[self.n].clone()
    }
}

fn any_type(allow_unlock: bool) -> RangeLockType {
    let t: u8 = kani::any();
    kani::assume(t < if allow_unlock { 3 } else { 2 });
    match t { 0 => RangeLockType::ReadLock, 1 => RangeLockType::WriteLock, _ => RangeLockType::Unlock }
}
/// Small domains without loss of generality: the code only compares end points (no arithmetic
/// on them) and only tests owners for equality. With N locks in the list, one argument and one
/// probe there are at most 2(N+1)+1 distinct points and N+2 owners, so for N <= 3 the 16
/// points and 8 owners below realise every order type.
fn any_point() -> usize { let x: u8 = kani::any(); kani::assume(x < 16); x as usize }
fn any_owner() -> RangeLockOwner { let x: u8 = kani::any(); kani::assume(x < 8); RangeLockOwner(x as usize) }
fn any_lock(allow_unlock: bool) -> RangeLock {
    let s: usize = any_point();
    let e: usize = any_point();
    kani::assume(s < e);
    RangeLock::new(any_owner(), any_type(allow_unlock), FileRange { start: s, end: e })
}

/// I1-I4 for a slice of locks.
fn inv(l: &[RangeLock]) -> bool {
    let n = l.len();
    let mut i = 0;
    while i < n {
        if l[i].start() >= l[i].end() || l[i].type_() == RangeLockType::Unlock { return false; }
        if i + 1 < n {
            let (a, b) = (&l[i], &l[i + 1]);
            if a.owner() == b.owner() {
                if a.end() > b.start() { return false; }
                if a.type_() == b.type_() && a.end() == b.start() { return false; }
            } else {
                // contiguity: the owner of i never comes back later
                let mut j = i + 1;
                while j < n { if l[j].owner() == a.owner() { return false; } j += 1; }
            }
        }
        i += 1;
    }
    true
}
fn at(l: &[RangeLock], o: RangeLockOwner, x: usize) -> Option<RangeLockType> {
    let mut i = 0;
    while i < l.len() {
        if l[i].owner() == o && l[i].start() <= x && x < l[i].end() { return Some(l[i].type_()); }
        i += 1;
    }
    None
}
fn list<const N: usize>() -> Vec<RangeLock> {
    let dummy = || RangeLock::new(RangeLockOwner(0), RangeLockType::ReadLock, FileRange { start: 0, end: 1 });
    let mut v = Vec { a: [dummy(), dummy(), dummy(), dummy(), dummy(), dummy()], n: 0 };
    let mut i = 0;
    while i < N { v.push(any_lock(false)); i += 1; }
    kani::assume(inv(&v));
    v
}
fn check<const N: usize>(is_insert: bool) {
    let mut l = list::<N>();
    let lock = any_lock(!is_insert);
    let (o, x) = (any_owner(), any_point());
    let before = at(&l, o, x);
    if is_insert { insert_lock_into_list(&mut l, &lock); } else { unlock(&mut l, &lock); }
    assert!(inv(&l), "P2: the invariant is kept");
    let hit = o == lock.owner() && lock.start() <= x && x < lock.end();
    let want = if hit { if is_insert { Some(lock.type_()) } else { None } } else { before };
    assert!(at(&l, o, x) == want, "P3: the lock map is updated exactly on the range");
    kani::cover!(l.len() == N + 2, "a split happened");
}
macro_rules! h { ($($name:ident $n:literal $ins:literal $u:literal;)*) => { $(
    #[kani::proof] #[kani::unwind($u)] #[kani::solver(cadical)] fn $name() { check::<$n>($ins); } )* } }
h! { insert_0 0 true 4; insert_1 1 true 5; insert_2 2 true 6; insert_3 3 true 7;
     unlock_0 0 false 4; unlock_1 1 false 5; unlock_2 2 false 6; unlock_3 3 false 7; }
