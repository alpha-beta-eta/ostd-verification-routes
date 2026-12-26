# SPDX-License-Identifier: MPL-2.0
#
# Summarizes routes/asm-spec/specs/*.jsonl (run check_specs.py first).
# Writes one JSON object per line to stdout:
#   {"kind":"logic", class, logic, sites}
#   {"kind":"issues", issue_kind, sites, issues}
#   {"kind":"issue", issue_kind, file, line, class, concept, text, evidence}
#   {"kind":"partial", file, line, notes}
#   {"kind":"totals", ...}
import collections
import glob
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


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

    out = []
    logic = collections.Counter((s["class"], s["logic"]) for s in sites)
    for (c, l), n in sorted(logic.items()):
        out.append({"kind": "logic", "class": c, "logic": l, "sites": n})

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
    out.append({"kind": "totals", "sites": len(sites), "invariants": invs,
                "invariants_used": len(inv_used),
                "most_used_invariants": inv_used.most_common(8),
                "sites_with_invariants": sum(1 for s in sites if s["global_invariants"])})
    for o in out:
        print(json.dumps(o, ensure_ascii=False))


if __name__ == "__main__":
    sys.exit(main())
