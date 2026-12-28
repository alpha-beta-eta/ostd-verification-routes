// SPDX-License-Identifier: MPL-2.0
// Same function as anneal-ostd-eval/proofs/next_free.
use vstd::prelude::*;
verus! {
pub fn next_free(used: &[u8], start: usize) -> (r: usize)
    ensures
        r >= start,
        r < used.len() ==> used[r as int] == 0,
        forall|j: int| start <= j < r && j < used.len() ==> used[j] != 0,
        r > used.len() ==> r == start,
{
    let mut i = start;
    loop
        invariant
            i >= start,
            forall|j: int| start <= j < i && j < used.len() ==> used[j] != 0,
            i > used.len() ==> i == start,
        ensures
            i < used.len() ==> used[i as int] == 0,
        decreases used.len() - i,
    {
        if i >= used.len() || used[i] == 0 { break; }
        i += 1;
    }
    i
}
fn main() {}
}
