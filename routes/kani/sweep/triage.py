# Classify a `kani autoharness --export-json` result: python3 triage.py result.json [out.jsonl]
# One JSON object per harness: {fn, file, line, derived, module, class, first}
#   class ::= pass | pass_ctor_or_bounded | timeout | unsupported | unwind | panic | overflow | memory | mixed_other
# `first` is one failed property (description and location). A failure is NOT a bug: automatic
# harnesses pass arbitrary arguments and ignore every precondition and type invariant.
import json, sys, collections as C
j = json.load(open(sys.argv[1]))
DER = ("clone", "fmt", "eq", "ne", "cmp", "partial_cmp", "hash", "default", "assert_receiver_is_total_eq", "assert_fields_are_eq")
def last(n): return n.split("::<")[0].split("::")[-1] if not n.endswith(">") else n.rsplit("::<", 1)[0].split("::")[-1]
def cls(p):
    d = (p.get("description") or "").lower(); c = (p.get("property_class") or p.get("class") or "").lower()
    if "unwind" in c or "unwinding assertion" in d: return "unwind"
    if "unsupported" in c or "not currently supported" in d or "unsupported" in d or "missing_definition" in c or "is missing" in d or "foreign function" in d: return "unsupported"
    if "overflow" in d or "overflow" in c or "divide by zero" in d or "shift" in d: return "overflow"
    if "pointer" in d or "dereference" in d or "alloc" in c or "memmove" in d or "memcpy" in d or "memcmp" in d or "unsafe precondition" in d or "misaligned" in d or "ptr" in d or "invalid value" in d or "undefined behavior" in d: return "memory"
    return "panic"
out = []
for h in j["harnesses"]:
    fn = h["name"]; o = h["outcome"]; f = h["failed_properties"]; first = None
    if o["kind"] == "TIMEOUT": k = "timeout"
    elif o["verdict"] == "SUCCESS": k = "pass"
    else:
        ks = C.Counter(cls(p) for p in f)
        for t in ("unsupported", "memory", "overflow", "panic", "unwind"):
            if ks[t]: k = t; break
        else: k = "mixed_other"
        p = next((p for p in f if cls(p) == k), None)
        if p: first = {"d": p.get("description"), "loc": p.get("location") or p.get("source_location")}
    p = h["file"].split("/")
    i = p.index("src") + 1 if "src" in p else 0
    out.append({"fn": fn, "file": h["file"], "line": h["line"], "derived": last(fn) in DER, "bounded": h["is_bounded"],
                "module": p[i].replace(".rs", "") if ".cargo" not in h["file"] else "external",
                "class": k, "nfail": len(f), "first": first, "t": h["resources"].get("verification_time_s")})
if len(sys.argv) > 2:
    with open(sys.argv[2], "w") as w:
        for r in out: w.write(json.dumps(r, ensure_ascii=False) + "\n")
for name, rs in (("all", out), ("not derived", [r for r in out if not r["derived"]])):
    print(json.dumps({"set": name, "n": len(rs), "classes": C.Counter(r["class"] for r in rs)}))
g = C.defaultdict(C.Counter)
for r in out:
    if not r["derived"]: g[r["module"]][r["class"]] += 1
for m, c in sorted(g.items(), key=lambda x: -sum(x[1].values())): print(json.dumps({"module": m, "n": sum(c.values()), **c}))
print(json.dumps({"first": C.Counter((r["class"], (r["first"] or {}).get("d", "")[:110]) .__str__() for r in out if r["first"] and not r["derived"]).most_common(40)}, ensure_ascii=False, indent=0))
