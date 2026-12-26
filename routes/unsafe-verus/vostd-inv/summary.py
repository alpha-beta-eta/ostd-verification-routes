# How vostd treats exec functions that contain unsafe code.
import json, sys, collections
rows = [json.loads(l) for l in open(sys.argv[1]) if '"kind"' not in l]
ex = [r for r in rows if r["mode"] == "exec"]
def status(r):
    if not r["in_verus"]: return "outside_verus"
    a = " ".join(r["attrs"])
    if "external_body" in a: return "external_body"
    if "external" in a: return "external"
    return "verified"
def area(f): p = f.split("/"); return "arch" if p[0] == "arch" else p[0].removesuffix(".rs")
uns = [r for r in ex if r["unsafe_fn"] or r["unsafe_blocks"] > 0]
print(json.dumps({"exec_fns": len(ex), "by_status": collections.Counter(map(status, ex))}))
print(json.dumps({"exec_fns_with_unsafe": len(uns), "by_status": collections.Counter(map(status, uns)),
                  "unsafe_blocks_by_status": {s: sum(r["unsafe_blocks"] for r in uns if status(r) == s) for s in ["verified","external_body","external","outside_verus"]}}))
by = collections.defaultdict(collections.Counter)
for r in uns: by[area(r["file"])][status(r)] += 1
for a, c in sorted(by.items(), key=lambda x: -sum(x[1].values())): print(json.dumps({"area": a, **c}))
for r in [r for r in uns if status(r) == "verified"][:12]: print("verified-with-unsafe:", r["file"], r["fn"], r["unsafe_blocks"])
