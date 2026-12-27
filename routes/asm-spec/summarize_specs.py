# SPDX-License-Identifier: MPL-2.0
#
# Summarizes routes/asm-spec/specs/*.jsonl (run check_specs.py first).
# Writes one JSON object per line to stdout:
#   {"kind":"logic", class, logic, sites}
#   {"kind":"concept", class, concept, macro, logic, sites, insns}
#   {"kind":"invariant", name, sites}
#   {"kind":"issues", issue_kind, sites, issues}
#   {"kind":"issue", issue_kind, file, line, class, concept, text, evidence}
#   {"kind":"partial", file, line, notes}
#   {"kind":"totals", ...}
#   {"kind":"totals-first-108", ...}   the sites outside macro_rules! bodies, which
#                                      the first version of the catalog was limited to
# Instruction counts are approximate (see summary.py).
import collections
import glob
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(os.path.dirname(os.path.dirname(HERE)), "results")
# Citations of rules of the Rust Reference, e.g. asm.rules.x86-df
RULE = re.compile(r"\b(?:asm\.(?!md)|undefined\.|items\.)[a-z][a-z0-9.-]*[a-z0-9]")


def results(name):
    with open(os.path.join(RES, name), encoding="utf-8") as f:
        return [json.loads(line) for line in f]


def totals(kind, sites):
    issues = collections.defaultdict(list)
    for s in sites:
        for i in s["issues"]:
            issues[i["kind"]].append((s["file"], s["line"]))
    return {"kind": kind, "sites": len(sites),
            "macros": dict(collections.Counter(s["macro"] for s in sites)),
            "logic": dict(collections.Counter(s["logic"] for s in sites)),
            "higher_order_by_macro": dict(collections.Counter(
                s["macro"] for s in sites if s["logic"] == "higher-order")),
            "issues": {k: [len(set(v)), len(v)] for k, v in sorted(issues.items())},
            "partial": sum(s["confidence"] == "partial" for s in sites),
            "rule_citations": sum(len(RULE.findall(json.dumps(s))) for s in sites),
            "sites_with_invariants": sum(1 for s in sites if s["global_invariants"])}


def main():
    sites, invs = [], 0
    for p in sorted(glob.glob(os.path.join(HERE, "specs", "*.jsonl"))):
        for line in open(p, encoding="utf-8"):
            if not line.strip():
                continue
            r = json.loads(line)
            if r["kind"] == "site":
                sites.append(r)
            elif r["kind"] == "invariant":
                invs += 1
            else:
                raise SystemExit(f"unknown kind {r['kind']!r} in {p}")

    macro = {(r["file"], r["line"]): r["macro"] for r in results("asm-sites.jsonl")}
    for s in sites:
        s["macro"] = macro[s["file"], s["line"]]
    first = {(r["file"], r["line"]) for r in results("asm-inv-ostd.jsonl") if r["kind"] == "asm"}
    counts = subprocess.run([sys.executable, os.path.join(HERE, "summary.py")] +
                            [os.path.join(RES, n) for n in ("asm-inv-ostd.jsonl", "asm-classes.jsonl", "asm-sites.jsonl")],
                            capture_output=True, text=True, check=True).stdout
    counts = [r for r in map(json.loads, counts.splitlines()) if "insns" in r]

    out = []
    logic = collections.Counter((s["class"], s["logic"]) for s in sites)
    for (c, l), n in sorted(logic.items()):
        out.append({"kind": "logic", "class": c, "logic": l, "sites": n})

    for c in counts:
        here = [s for s in sites if (s["class"], s["concept"]) == (c["class"], c["concept"])]
        assert len(here) == c["sites"], c
        out.append({"kind": "concept", "class": c["class"], "concept": c["concept"],
                    "sites": c["sites"], "insns": c["insns"],
                    "macro": dict(collections.Counter(s["macro"] for s in here)),
                    "logic": dict(collections.Counter(s["logic"] for s in here))})

    per_kind_sites = collections.defaultdict(set)
    per_kind_issues = collections.Counter()
    for s in sites:
        for i in s["issues"]:
            per_kind_sites[i["kind"]].add((s["file"], s["line"]))
            per_kind_issues[i["kind"]] += 1
            out.append({"kind": "issue", "issue_kind": i["kind"], "file": s["file"],
                        "line": s["line"], "class": s["class"], "concept": s["concept"],
                        "text": i["text"], "evidence": i["evidence"]})
    for k in sorted(per_kind_issues):
        out.append({"kind": "issues", "issue_kind": k, "sites": len(per_kind_sites[k]),
                    "issues": per_kind_issues[k]})
    for s in sites:
        if s["confidence"] == "partial":
            out.append({"kind": "partial", "file": s["file"], "line": s["line"], "notes": s["notes"]})
    inv_used = collections.Counter(n for s in sites for n in s["global_invariants"])
    for n, k in inv_used.most_common():
        out.append({"kind": "invariant", "name": n, "sites": k})
    t = totals("totals", sites)
    t.update(invariants=invs, invariants_used=len(inv_used), insns=sum(c["insns"] for c in counts))
    out.append(t)
    out.append(totals("totals-first-108", [s for s in sites if (s["file"], s["line"]) in first]))
    for o in out:
        print(json.dumps(o, ensure_ascii=False))


if __name__ == "__main__":
    sys.exit(main())
