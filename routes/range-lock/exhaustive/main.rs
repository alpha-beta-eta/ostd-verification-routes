// SPDX-License-Identifier: MPL-2.0
// Exhaustive check of P1-P3 (../SPEC.md) on the unmodified code with std's Vec.
//
// Small model: insert/unlock only compare end points (no arithmetic on them) and only compare
// owners for equality. A list of n locks plus the argument has at most 2(n+1) distinct end
// points, so end points in 0..2(n+1) realise every order type; every offset x is probed.
// So a pass for all n <= N covers every input with at most N locks in the list, for all usize.
//   rustc -O -C overflow-checks=on main.rs && ./main N
include!("../range_lock_core.rs");

type Map = std::vec::Vec<Option<RangeLockType>>;
fn at(l: &[RangeLock], o: usize, x: usize) -> Option<RangeLockType> {
    let mut hit = l.iter().filter(|k| k.owner().0 == o && k.start() <= x && x < k.end());
    let r = hit.next().map(|k| k.type_());
    assert!(hit.next().is_none(), "overlap");
    r
}
fn inv(l: &[RangeLock]) -> bool {
    l.iter().all(|k| k.start() < k.end() && k.type_() != RangeLockType::Unlock)
        && l.windows(2).all(|w| {
            w[0].owner() != w[1].owner()
                || w[0].end() < w[1].start()
                || (w[0].end() == w[1].start() && w[0].type_() != w[1].type_())
        })
        && (0..l.len()).all(|i| (i + 1..l.len()).all(|j|
            l[i].owner() != l[j].owner() || (i..j).all(|k| l[k].owner() == l[i].owner())))
}
fn mk(o: usize, t: RangeLockType, s: usize, e: usize) -> RangeLock {
    RangeLock::new(RangeLockOwner(o), t, FileRange { start: s, end: e })
}
const OWNERS: usize = 3; // the argument's owner 0, one before and one after it in the list
struct Run { points: usize, lists: u64, calls: u64, bad: u64, panics: u64 }

fn check(r: &mut Run, l: &Vec<RangeLock>) {
    r.lists += 1;
    let maps = |l: &[RangeLock]| -> std::vec::Vec<Map> {
        (0..OWNERS).map(|o| (0..r.points).map(|x| at(l, o, x)).collect()).collect() };
    let before = maps(l);
    for s in 0..r.points { for e in s + 1..r.points {
        for t in [RangeLockType::ReadLock, RangeLockType::WriteLock, RangeLockType::Unlock] {
            let k = mk(0, t, s, e);
            let ins = t != RangeLockType::Unlock;
            let mut m = l.clone();
            r.calls += 1;
            let ok = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                if ins { insert_lock_into_list(&mut m, &k) } else { unlock(&mut m, &k) } }));
            if ok.is_err() { r.panics += 1; report(l, &k, &m, "panic"); continue; }
            let mut want = before.clone();
            for x in s..e { want[0][x] = if ins { Some(t) } else { None }; }
            let good = inv(&m) && std::panic::catch_unwind(|| maps(&m)).map_or(false, |g| g == want);
            if !good { r.bad += 1; if r.bad < 4 { report(l, &k, &m, "wrong"); } }
        }
    } }
}
fn show(l: &[RangeLock]) -> String {
    l.iter().map(|k| format!("({} {} {} {})", k.owner().0, k.type_() as u8, k.start(), k.end())).collect::<std::vec::Vec<_>>().join(" ") }
fn report(l: &[RangeLock], k: &RangeLock, m: &[RangeLock], what: &str) {
    println!("({what} (list {}) (arg {}) (result {}))", show(l), show(std::slice::from_ref(k)), show(m)); }

/// Extends `l` to every valid list of length n. Owner order: a block of 1, then 0, then 2.
fn build(r: &mut Run, l: &mut Vec<RangeLock>, n: usize) {
    if l.len() == n { check(r, l); return; }
    let rank = [1, 0, 2];
    let from = l.last().map_or(0, |k| rank.iter().position(|&o| o == k.owner().0).unwrap());
    for p in from..OWNERS { for s in 0..r.points { for e in s + 1..r.points {
        for t in [RangeLockType::ReadLock, RangeLockType::WriteLock] {
            l.push(mk(rank[p], t, s, e));
            if inv(l) { build(r, l, n); }
            l.pop();
        }
    } } }
}
fn main() {
    let max: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    std::panic::set_hook(Box::new(|_| {}));
    for n in 0..=max {
        let t = std::time::Instant::now();
        let mut r = Run { points: 2 * (n + 1), lists: 0, calls: 0, bad: 0, panics: 0 };
        build(&mut r, &mut Vec::new(), n);
        println!("(done (n {n}) (points {}) (lists {}) (calls {}) (wrong {}) (panics {}) (seconds {:.2}))",
            r.points, r.lists, r.calls, r.bad, r.panics, t.elapsed().as_secs_f32());
    }
}
