# Classify public asterinas/asterinas issues by title:  gh issue list --repo asterinas/asterinas --state all
#   --limit 3000 --json number,title,state,labels,createdAt,closedAt,body > issues.json; python issues.py issues.json out.jsonl
# class ::= arith | alloc | unwrap | assert | index | hang | panic_other ; the first matching class wins. Titles only, so approximate.
import json, re, sys, collections as C
J = json.load(open(sys.argv[1], encoding="utf8"))
R = [("alloc", r"capacity overflow|nomemory|enomem|heap allocation"),
     ("arith", r"overflow|underflow|divide by zero|subtract with|division"),
     ("unwrap", r"unwrap|expect panic|`expect`"), ("assert", r"assert|unreachable|not implemented|todo!"),
     ("index", r"out.of.bounds|out of range|out-of-range|index"), ("panic_other", r"panic")]
HANG = r"deadlock|\bhangs?\b|\bhang-up|infinite loop|livelock|soft lockup"
N = r"stack guard|stack overflow|panic information loss|quietly when panic|panic handler"
out = []
for x in J:
    t = x["title"].lower()
    k = None if re.search(N, t) else next((k for k, r in R if re.search(r, t)), None)
    if k in ("unwrap", "index", "assert") and not re.search(r"panic|assert.*fail|overflow", t) : k = None
    if k is None and re.search(HANG, t): k = "hang"
    if any(l["name"] == "C-soundness" for l in x["labels"]): k = "soundness"
    if k: out.append({"n": x["number"], "class": k, "state": x["state"].lower(), "date": x["createdAt"][:10], "title": x["title"]})
with open(sys.argv[2], "w", encoding="utf8", newline="\n") as w:
    for r in out: w.write(json.dumps(r, ensure_ascii=False) + "\n")
bug = [x for x in J if any(l["name"] == "C-bug" for l in x["labels"])]
print("issues", len(J), "C-bug", len(bug)); c = C.Counter((r["class"], r["state"]) for r in out)
for k in sorted({r["class"] for r in out}): print(k, c[k, "open"] + c[k, "closed"], "open", c[k, "open"])
