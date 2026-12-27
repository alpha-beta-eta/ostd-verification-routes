# python3 compare.py before.jsonl after.jsonl : transition counts of triage classes (functions matched by name and line)
import json, sys, collections as C
A, B = ({(r["fn"], r["file"]): r for r in map(json.loads, open(f))} for f in sys.argv[1:3])
print("only before", len(A.keys() - B.keys()), "only after", len(B.keys() - A.keys()))
for name, keep in (("all", lambda r: True), ("not derived", lambda r: not r["derived"])):
    t = C.Counter((A[k]["class"], B[k]["class"]) for k in A.keys() & B.keys() if keep(A[k]))
    print(name, "both", sum(t.values()), "pass before", sum(v for (a, _), v in t.items() if a == "pass"), "after", sum(v for (_, b), v in t.items() if b == "pass"))
    for (a, b), v in t.most_common():
        if a != b: print("  ", a, "->", b, v)
