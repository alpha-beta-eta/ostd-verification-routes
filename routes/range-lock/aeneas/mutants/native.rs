// Native check of P1-P3 on random small lists. RL_SRC = path of the source under test.
include!(env!("RL_SRC"));
use std::panic::{catch_unwind, AssertUnwindSafe};
fn at(l: &[RangeLock], o: usize, x: usize) -> Option<u8> {
    l.iter().find(|k| k.owner.0 == o && k.range.start <= x && x < k.range.end).map(|k| k.type_ as u8)
}
fn inv(l: &[RangeLock]) -> bool {
    l.iter().all(|k| k.range.start < k.range.end && k.type_ != RangeLockType::Unlock)
        && (0..l.len()).all(|k| (0..k).all(|i| l[i].owner != l[k].owner || (i..k).all(|j| l[j].owner == l[i].owner)))
        && l.windows(2).all(|w| w[0].owner != w[1].owner || (w[0].range.end <= w[1].range.start
            && (w[0].type_ != w[1].type_ || w[0].range.end < w[1].range.start)))
}
fn show(l: &[RangeLock]) -> String {
    l.iter().map(|k| format!("(o{} t{} {}..{})", k.owner.0, k.type_ as u8, k.range.start, k.range.end)).collect()
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut s: u64 = 0x9E3779B97F4A7C15;
    let mut rnd = |n: u64| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; (s >> 11) % n };
    let ty = |t| if t == 0 { RangeLockType::ReadLock } else { RangeLockType::WriteLock };
    let mut n = 0;
    while n < 1_000_000 {
        let mut l: Vec<RangeLock> = vec![];
        for o in 0..rnd(4) as usize {
            let mut p = rnd(4) as usize;
            for _ in 0..rnd(5) {
                let e = p + 1 + rnd(3) as usize;
                l.push(RangeLock::new(RangeLockOwner(o), ty(rnd(2)), FileRange { start: p, end: e }));
                p = e + rnd(3) as usize;
            }
        }
        if !inv(&l) { continue; }
        n += 1;
        let a = rnd(18) as usize;
        let k = RangeLock::new(RangeLockOwner(rnd(4) as usize), ty(rnd(2)), FileRange { start: a, end: a + 1 + rnd(8) as usize });
        for un in [false, true] {
            let mut m = l.clone();
            print!("{}", ""); 
            let ok = catch_unwind(AssertUnwindSafe(|| if un { unlock(&mut m, &k) } else { insert_lock_into_list(&mut m, &k) })).is_ok();
            let good = ok && inv(&m) && (0..5).all(|o| (0..30).all(|x| at(&m, o, x) ==
                if o == k.owner.0 && k.range.start <= x && x < k.range.end { if un { None } else { Some(k.type_ as u8) } } else { at(&l, o, x) }));
            if !good {
                println!("VIOLATION {} panic={} list={} lock={} result={}", if un { "unlock" } else { "insert" }, !ok, show(&l), show(&[k.clone()]), show(&m));
                std::process::exit(1);
            }
        }
    }
    println!("ok: {n} lists, insert and unlock");
}
