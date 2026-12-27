# Summarize kernel-inv output by module: python3 summary.py inv.jsonl
import json, sys, collections as C
rows = [json.loads(l) for l in open(sys.argv[1])]
errs = [r for r in rows if r["kind"] == "parse_error"]
fns = [r for r in rows if r["kind"] == "fn"]
assert len(errs) + len(fns) == len(rows)
EXPL = ["unwrap", "expect", "panic", "unreachable", "assert", "todo"]
IMPL = ["index", "slice_index", "add_sub_mul", "div_rem", "shift"]
HARD = ["dyn", "lock", "atomic", "closure", "user_mem", "arc"]
def mod(f):
    p = f.split("/")
    if p[0] == "core" and p[1] == "src":
        if p[2] == "fs" and len(p) > 4: return "/".join(p[2:5] if p[3] == "fs_impls" else p[2:4])
        return p[2]
    if p[0] == "core": return "comps/" + p[2]
    return "/".join(p[:2])
def line(k, rs):
    n = len(rs); e = C.Counter(); u = C.Counter()
    for r in rs:
        e.update(r["panics"])
        for c in r["uses"]: u[c] += 1
    ex = sum(e[x] for x in EXPL); im = sum(e[x] for x in IMPL)
    free = sum(1 for r in rs if not any(r["panics"].get(x) for x in EXPL + IMPL))
    pure = sum(1 for r in rs if not any(r["uses"].get(x) for x in HARD))
    return {"module": k, "fns": n, "lines": sum(r["lines"] for r in rs), "explicit": ex, "implicit": im,
            "no_site_fns": free, "sequential_fns": pure, "loops": u["loop"], "unsafe": sum(r["unsafe"] for r in rs),
            "sites": dict(e), "uses": dict(u)}
g = C.defaultdict(list)
for r in fns: g[mod(r["file"])].append(r)
print(json.dumps(line("ALL", fns)))
for k in sorted(g, key=lambda k: -sum(r["lines"] for r in g[k])): print(json.dumps(line(k, g[k])))
print(json.dumps({"parse_errors": errs}))
