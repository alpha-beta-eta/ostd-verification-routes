// SPDX-License-Identifier: MPL-2.0
// Kani harnesses for IdAlloc (asterinas 2912c5390, ostd/libs/id-alloc).
// Appended verbatim to lib.rs as `mod proofs`; the code under test is unchanged.
use super::IdAlloc;

const CAP: usize = include!("../cap.txt");
const STEPS: usize = include!("../steps.txt");

/// The invariant the code relies on: first_available_id is the first zero bit, or len.
fn inv(a: &IdAlloc) -> bool {
    let len = a.bitset.len();
    if a.first_available_id > len { return false; }
    for i in 0..a.first_available_id { if !a.bitset[i] { return false; } }
    a.first_available_id == len || !a.bitset[a.first_available_id]
}

/// Any sequence of documented-precondition-respecting calls: no panic, no UB
/// (as far as Kani checks), invariant kept, and each result means what the docs say.
#[kani::proof]
#[kani::unwind(UNWIND)]
fn ops_keep_invariant() {
    let cap: usize = kani::any();
    kani::assume(cap <= CAP);
    let mut a = IdAlloc::with_capacity(cap);
    assert!(inv(&a));
    for _ in 0..STEPS {
        let op: u8 = kani::any();
        match op % 5 {
            0 => {
                if let Some(id) = a.alloc() { assert!(id < cap && a.bitset[id]); }
                else { assert!((0..cap).all(|i| a.bitset[i])); }
            }
            1 => {
                let count: usize = kani::any();
                kani::assume(count <= CAP + 1);
                let before = a.clone();
                if let Some(r) = a.alloc_consecutive(count) {
                    assert!(r.len() == count && r.end <= cap);
                    for i in r.clone() { assert!(!before.bitset[i] && a.bitset[i]); }
                }
            }
            2 => {
                let id: usize = kani::any();
                kani::assume(id < cap); // documented: panics if out of bounds
                kani::assume(a.bitset[id]); // debug_assert! precondition
                a.free(id);
                assert!(!a.bitset[id]);
            }
            3 => {
                let s: usize = kani::any();
                let e: usize = kani::any();
                kani::assume(s <= e && e <= cap);
                kani::assume((s..e).all(|i| a.bitset[i]));
                a.free_consecutive(s..e);
            }
            _ => {
                let id: usize = kani::any();
                kani::assume(id < cap);
                let was = a.bitset[id];
                let r = a.alloc_specific(id);
                assert!(r == if was { None } else { Some(id) });
                assert!(a.bitset[id]);
            }
        }
        assert!(inv(&a));
    }
}

/// Smallest useful check: one alloc on a fresh allocator of capacity <= 2.
#[kani::proof]
#[kani::unwind(4)]
fn single_alloc() {
    let cap: usize = kani::any();
    kani::assume(cap <= 2);
    let mut a = IdAlloc::with_capacity(cap);
    let r = a.alloc();
    assert!(r == if cap > 0 { Some(0) } else { None });
}

/// Same, with a concrete capacity (no symbolic allocation size).
#[kani::proof]
#[kani::unwind(4)]
fn single_alloc_concrete() {
    let mut a = IdAlloc::with_capacity(2);
    assert!(a.alloc() == Some(0));
    assert!(a.alloc() == Some(1));
    assert!(a.alloc().is_none());
}
