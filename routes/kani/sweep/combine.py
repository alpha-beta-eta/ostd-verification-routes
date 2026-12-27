# Merge triage.py outputs of several kernel parts, one JSON object per non-derived harness with a
# `part` field, and print counts per part: python3 combine.py out.jsonl part1.jsonl part2.jsonl ...
import json, sys, os, collections as C
T = C.Counter(); seen = {}
with open(sys.argv[1], "w") as w:
    for f in sys.argv[2:]:
        part = os.path.basename(f)[:-6]; c = C.Counter()
        for l in open(f):
            r = json.loads(l); key = (r["fn"], r["file"])
            # skip crates.io code, and functions already counted in an earlier part (patterns can overlap)
            if r["derived"] or r["module"] == "external" or (part.startswith("core-") and seen.get(key, part) != part): continue
            seen[key] = part; c[r["class"]] += 1; w.write(json.dumps({"part": part, **r}, ensure_ascii=False) + "\n")
        T += c; print(json.dumps({"part": part, "n": sum(c.values()), **c}))
print(json.dumps({"part": "total", "n": sum(T.values()), **T}))
