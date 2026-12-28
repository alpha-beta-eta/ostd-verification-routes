"""More Anneal capture probes (no proofs). Run in WSL: python3 more.py > ../../results/anneal-kernel-more.jsonl
  peel   the two samples of probe.py with the calls that block capture rewritten step by step. Capture stops
         at the first obstacle of a function, so one run does not show the obstacles behind it.
  wide   library crates of the kernel and OSTD without dependencies, sources unmodified (env ASTERINAS).
One JSON object per run. Capture succeeding says nothing about correctness."""
import json, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); W = os.environ.get("ANNEAL_EVAL", os.path.expanduser("~/anneal-eval"))
A = os.environ.get("ASTERINAS", "/root/routes/asterinas"); REV = {"anneal": "67c96c46a", "asterinas": "2912c5390"}
S = W + "/rustup/toolchains/nightly-2026-05-31-x86_64-unknown-linux-gnu"; O = tempfile.mkdtemp(prefix="more-")
for d, k in ((W + "/anneal", "anneal"), (A, "asterinas")):
    h = subprocess.run(["git", "-C", d, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
    if not h.startswith(REV[k]): sys.exit(f"{d} is at {h}, expected {REV[k]}")

def sub(s, a, b):
    assert s.count(a) == 1, (s.count(a), a); return s.replace(a, b)
rl = open(R + "/range-lock/range_lock_core.rs").read(); bm = open(R + "/exfat-bitmap/bitmap.rs").read()
for c, m in (("self.range.merge(&other.range())", "merge range failed"), ("self.range.set_start(new_start)", "invalid new start"), ("self.range.set_end(new_end)", "invalid new end")):
    rl = sub(rl, f'{c}.expect("{m}");', f'match {c} {{ Ok(_) => {{}}, Err(_) => panic!("{m}") }}')
rl = sub(rl, "list.iter().position(|lk| lk.owner() == lock.owner())", "pos_from(list, 0, lock)")
rl, k = re.subn(r"list\s*\.iter\(\)\s*\.skip\(skipped\)\s*\.position\(\|lk\| lk\.owner\(\) == lock\.owner\(\)\)", "pos_from(list, skipped, lock)", rl); assert k == 1
rl += """
pub fn pos_from(list: &Vec<RangeLock>, from: usize, lock: &RangeLock) -> Option<usize> {
    let mut i = from;
    while i < list.len() { if list[i].owner().0 == lock.owner().0 { return Some(i - from); } i += 1; }
    None
}
"""
rv = rl.replace("list.insert(", "v_insert(list, ").replace("list.remove(", "v_remove(list, ") + """
pub fn v_insert(l: &mut Vec<RangeLock>, i: usize, x: RangeLock) { l.insert(i, x) }
pub fn v_remove(l: &mut Vec<RangeLock>, i: usize) -> RangeLock { l.remove(i) }
"""
rs = rv.replace("list.swap(", "v_swap(list, ") + "pub fn v_swap(l: &mut Vec<RangeLock>, i: usize, j: usize) { l.swap(i, j) }\n"
bm = sub(bm, "for i in 1..mid_unit_num + 1 {", "let mut i = 0; while i < mid_unit_num { i += 1;")
T = {}
for n, t in (("range-lock: expect, position rewritten", rl), ("range-lock: and Vec::insert, Vec::remove assumed", rv), ("range-lock: and swap assumed", rs), ("exfat-bitmap: for rewritten as while", bm)):
    T[n] = f"{O}/{len(T)}.rs"; open(T[n], "w").write(t)
L = list(T); stub = lambda *f: [x for g in f for x in ("--assume-stub", g)]; J = []
def peel(n, fns, x=[]): J.extend(({"part": "peel", "step": n, "fn": f}, T[n], [T[n]], "probe", ["--select", f] + x) for f in fns)
peel(L[0], ["insert_lock_into_list", "unlock", "RangeLock::merge_with", "RangeLock::set_start"])
peel(L[1], ["insert_lock_into_list", "unlock"], stub("v_insert", "v_remove"))
peel(L[2], ["insert_lock_into_list"], stub("v_insert", "v_remove", "v_swap"))
peel(L[3], ["ExfatBitmap::check_mid_units", "ExfatBitmap::find_next_unused_cluster_range"])
def wide(d, n, sel, fn, x=[]):
    src = f"{A}/{d}/src"; fs = [os.path.join(r, z) for r, _, zs in os.walk(src) for z in zs if z.endswith(".rs")]
    J.append(({"part": "wide", "crate": n, "fn": fn}, src + "/lib.rs", fs, n, sel + x))
for f in ("jhash_slice", "jhash_3vals", "jhash_2vals", "jhash_1vals", "jhash_u32_array", "jhash_3vals_inner", "jhash_final", "jhash_mix"): wide("kernel/libs/jhash", "jhash", ["--select", f], f)
for f in ("new", "alloc", "free"): wide("kernel/libs/sparse-id-alloc", "sparse_id_alloc", ["--select", "SparseIdAlloc::" + f], "SparseIdAlloc::" + f)
for t, fs in (("KeyableArc", ("new", "as_ptr", "downgrade", "strong_count", "weak_count")), ("KeyableWeak", ("new", "as_ptr", "upgrade", "strong_count", "weak_count"))):
    for f in fs: wide("kernel/libs/keyable-arc", "keyable_arc", ["--instantiate", json.dumps({"path": f"{t}::<T>::{f}", "args": ["u32"]})], f"{t}::<u32>::{f}", ["--allow-unstable-feature", "coerce_unsized,unsize"])
wide("kernel/libs/jhash", "jhash", ["--scope", "crate"], "(crate)"); wide("ostd/libs/align_ext", "align_ext", ["--scope", "crate"], "(crate)")

def one(q):
    i, ((tag, root, fs, name, x), panic, ovf) = q
    a = [W + "/target/debug/anneal-rustc-capture", "capture", "--crate-root", root, "--crate-name", name, "--panic", panic, "--sysroot", S,
         "--target", "x86_64-unknown-linux-gnu", "--out-dir", f"{O}/o{i}"] + x + ["--overflow-checks"] * ovf
    for z in fs: a += ["--source-file", z]
    r = subprocess.run(a, capture_output=True, text=True, timeout=60)
    o = next((json.loads(l) for l in reversed(r.stdout.splitlines()) if l.startswith("{")), {})
    return {**tag, "panic": panic, "overflow_checks": ovf, "status": o.get("status", f"rc={r.returncode}"), "bodies": o.get("selected_count"),
            "reasons": [u["reason"][:300] for u in o.get("unsupported", [])][:4] or o.get("diagnostics") or ([] if o.get("status") == "captured" else r.stderr.splitlines()[-2:]), "rev": REV}
with ThreadPoolExecutor(6) as ex:
    for r in ex.map(one, enumerate((j, p, v) for j in J for p in ("abort", "unwind") for v in (False, True))): print(json.dumps(r, ensure_ascii=False))
