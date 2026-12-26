# Classify each unsafe site of OSTD by the Verus support level of its constructs.
# Levels (worst wins):
#   0 ok        accepted verbatim by Verus (given a spec on the callee)
#   1 rewrite   expressible with vstd's permission APIs (PointsTo, expose_provenance)
#   2 trust     no vstd spec: needs a new assume_specification or external_body
#   3 none      rejected outright (asm!, static mut); only a trusted wrapper helps
#   unknown     no recognised construct (e.g. unsafe call into an external crate)
# The table is backed by the probes in routes/verus-probes (see results.jsonl).
import json, sys, collections
LEVEL = {
  "unsafe_call": 0, "unsafe_trait": 0,
  "ptr_fn:unreachable_unchecked": 0, "ptr_method:get_unchecked": 0, "ptr_method:get_unchecked_mut": 0,
  "ptr_method:assume_init": 0, "ptr_method:assume_init_ref": 0, "ptr_method:assume_init_mut": 0,
  "ptr_method:assume_init_read": 0, "ptr_fn:null": 0, "ptr_fn:null_mut": 0, "ptr_fn:forget": 0,
  "ptr_method:unwrap_unchecked": 0,
  "raw_deref": 1, "ptr_method:read": 1, "ptr_method:write": 1, "ptr_method:as_ref": 1,
  "ptr_method:as_mut": 1, "cast_to_ptr": 1, "ptr_fn:with_exposed_provenance": 1,
  "ptr_fn:with_exposed_provenance_mut": 1, "ptr_fn:read": 1, "ptr_fn:write": 1,
  "asm": 3, "static_mut": 3,
  "unsafe_impl": 2,
}
def level(tag):
    if tag in LEVEL: return LEVEL[tag]
    if tag.startswith(("ptr_method:", "ptr_fn:")): return 2
    if tag == "other": return None
    raise SystemExit(f"unknown tag {tag}")
NAMES = {0: "ok", 1: "rewrite", 2: "trust", 3: "none", None: "unknown"}
rows = [json.loads(l) for l in open(sys.argv[1])]
sites = [r for r in rows if r["kind"] == "site" and r["site"] in ("unsafe_block", "unsafe_fn_body", "unsafe_impl", "global_asm")]
def area(f):
    p = f.split("/"); return "arch" if p[0] == "arch" else p[0].removesuffix(".rs")
out = collections.Counter(); by_area = collections.defaultdict(collections.Counter)
blocking = collections.Counter()
for s in sites:
    lv = [level(t) for t in s["tags"]]
    known = [l for l in lv if l is not None]
    worst = max(known) if known else None
    out[NAMES[worst]] += 1; by_area[area(s["file"])][NAMES[worst]] += 1
    if worst in (2, 3):
        for t in s["tags"]:
            if level(t) == worst: blocking[t] += 1
total = sum(out.values())
print(json.dumps({"total_sites": total, "by_level": {k: out[k] for k in ["ok", "rewrite", "trust", "none", "unknown"]}}))
for a, c in sorted(by_area.items(), key=lambda x: -sum(x[1].values())):
    print(json.dumps({"area": a, **{k: c[k] for k in ["ok", "rewrite", "trust", "none", "unknown"]}}))
print(json.dumps({"blocking_tags": blocking.most_common(25)}))
