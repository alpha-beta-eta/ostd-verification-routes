"""Per-class totals for results/asm-classes.jsonl.

Usage: summary.py results/asm-inv-ostd.jsonl results/asm-classes.jsonl
Prints JSON lines {"class":C,"concept":X,"sites":N,"insns":M,"arch":{...}}
and, for dependencies, {"class":C,"concept":X,"dep_ops":N}.
Instruction counts are approximate: template lines that are not labels,
directives or comments; assembler macros count once.
"""
import collections, json, sys

inv = {(r["file"], r["line"]): r for r in map(json.loads, open(sys.argv[1]))
       if r["kind"] == "asm"}
cls = [json.loads(l) for l in open(sys.argv[2])]

def insns(r):
    n = 0
    for l in "\n".join(r["template"]).replace(";", "\n").split("\n"):
        l = l.split("#")[0].split("//")[0].strip()
        if l and not l.endswith(":") and l[0] not in "./*":
            n += 1
    return n

def arch(f):
    return next((a for a in ["x86", "riscv", "arm", "loongarch"] if f"/{a}/" in f"/{f}"),
                "x86")  # libs/linux-bzimage is x86-only

agg = collections.defaultdict(lambda: {"sites": 0, "insns": 0, "arch": collections.Counter()})
dep = collections.defaultdict(set)
for c in cls:
    k = (c["class"], c["concept"])
    if c["kind"] == "asm":
        a = agg[k]; a["sites"] += 1; a["insns"] += insns(inv[(c["file"], c["line"])])
        a["arch"][arch(c["file"])] += 1
    else:
        dep[k].add(c["what"])
for (c, x), a in sorted(agg.items()):
    print(json.dumps({"class": c, "concept": x, "sites": a["sites"], "insns": a["insns"],
                      "arch": dict(a["arch"])}))
for (c, x), s in sorted(dep.items()):
    print(json.dumps({"class": c, "concept": x, "dep_ops": len(s)}))
