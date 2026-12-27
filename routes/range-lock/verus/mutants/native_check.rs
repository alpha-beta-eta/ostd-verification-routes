// Exhaustive native oracle for P1-P3: explores every list reachable from [] over offsets 0..=4,
// two owners, all types. CORE is the path of the file under test (the original or a mutant of it).
include!(env!("CORE"));
use std::collections::HashSet;
type K = Vec<(usize, u8, usize, usize)>;
fn mk(k: &K) -> Vec<RangeLock> {
    k.iter().map(|&(o, t, s, e)| RangeLock::new(RangeLockOwner(o),
        if t == 0 { RangeLockType::ReadLock } else { RangeLockType::WriteLock }, FileRange { start: s, end: e })).collect()
}
fn key(l: &[RangeLock]) -> K { l.iter().map(|x| (x.owner.0, x.type_ as u8, x.range.start, x.range.end)).collect() }
fn at(k: &K, o: usize, x: usize) -> Option<u8> { k.iter().find(|a| a.0 == o && a.2 <= x && x < a.3).map(|a| a.1) }
fn inv(k: &K) -> bool {
    k.iter().all(|a| a.2 < a.3 && a.1 != 2)
        && (0..k.len()).all(|i| (i + 1..k.len()).all(|j| (i..j).all(|m| k[i].0 != k[j].0 || k[m].0 == k[i].0)))
        && k.windows(2).all(|w| w[0].0 != w[1].0 || (w[0].3 <= w[1].2 && (w[0].1 != w[1].1 || w[0].3 < w[1].2)))
}
fn main() {
    const N: usize = 4;
    let (mut seen, mut todo, mut calls) = (HashSet::new(), vec![K::new()], 0u64);
    seen.insert(K::new());
    while let Some(k) = todo.pop() {
        for o in 0..2 { for t in 0..3u8 { for s in 0..N { for e in s + 1..=N {
            let ty = [RangeLockType::ReadLock, RangeLockType::WriteLock, RangeLockType::Unlock][t as usize];
            let lock = RangeLock::new(RangeLockOwner(o), ty, FileRange { start: s, end: e });
            let mut l = mk(&k);
            println!("{k:?} op {:?}", (o, t, s, e));
            if t == 2 { unlock(&mut l, &lock) } else { insert_lock_into_list(&mut l, &lock) }
            calls += 1;
            let r = key(&l);
            let good = inv(&r) && (0..2).all(|p| (0..N + 1).all(|x| at(&r, p, x) ==
                if p == o && s <= x && x < e { if t == 2 { None } else { Some(t) } } else { at(&k, p, x) }));
            if !good { println!("WRONG result {r:?}"); std::process::exit(3); }
            if seen.insert(r.clone()) { todo.push(r); }
        }}}}
    }
    println!("OK states={} calls={calls}", seen.len());
}
