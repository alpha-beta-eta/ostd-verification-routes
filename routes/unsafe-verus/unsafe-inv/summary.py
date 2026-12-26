# Summarize unsafe-inv JSON lines: counts by site kind, by tag, by top-level module.
import json, sys, collections
rows = [json.loads(l) for l in open(sys.argv[1])]
kinds = collections.Counter(r["kind"] for r in rows)
sites = [r for r in rows if r["kind"] == "site"]
print("kinds", dict(kinds))
for r in rows:
    if r["kind"] == "parse_error": print("PARSE_ERROR", r["file"], r["error"])
print("sites by kind", dict(collections.Counter(s["site"] for s in sites)))
def area(f):
    p = f.split("/")
    return p[0] if p[0] != "arch" else "arch/" + p[1]
blocks = [s for s in sites if s["site"] in ("unsafe_block", "unsafe_fn_body")]
tags = collections.Counter(t.split(":")[0] if t.startswith(("ptr_method", "ptr_fn")) else t for s in blocks for t in s["tags"])
print("blocks+fn bodies:", len(blocks))
print("tag (per site, coarse):", tags.most_common())
fine = collections.Counter(t for s in blocks for t in s["tags"] if ":" in t)
print("fine:", fine.most_common(30))
print("by area:", collections.Counter(area(s["file"]) for s in blocks).most_common())
