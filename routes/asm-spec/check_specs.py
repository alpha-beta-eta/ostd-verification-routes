# SPDX-License-Identifier: MPL-2.0
#
# Checks routes/asm-spec/specs/*.jsonl against specs/spec-lang.md.
#   python3 check_specs.py            full check: every asm site of
#                                    results/asm-sites.jsonl covered once
#   python3 check_specs.py FILE...    schema check of the given files only
# Prints one JSON object per line; exits 1 on any problem.
import glob
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
SPECS = os.path.join(HERE, "specs")

SITE_FIELDS = {"kind", "file", "line", "fn", "what", "class", "concept", "summary",
               "rust_spec", "compiler_contract", "machine_spec", "global_invariants",
               "env_models", "logic", "issues", "confidence", "notes"}
RUST_FIELDS = {"signature", "consumes", "produces", "requires", "ensures", "effects"}
INV_FIELDS = {"kind", "name", "statement", "maintained_by", "relied_on_by"}
LOGIC = {"none", "first-order", "separation", "higher-order"}
CONFIDENCE = {"read-all", "partial"}
ISSUE_KINDS = {"defect", "mismatch", "unstated", "unknown"}

problems = []


def problem(where, msg):
    problems.append({"kind": "problem", "where": where, "msg": msg})


def str_list(x):
    return isinstance(x, list) and all(isinstance(s, str) for s in x)


def check_site(where, r):
    if set(r) != SITE_FIELDS:
        problem(where, f"fields: missing {sorted(SITE_FIELDS - set(r))}, extra {sorted(set(r) - SITE_FIELDS)}")
        return
    for k in ("file", "fn", "what", "class", "concept", "summary", "machine_spec", "notes"):
        if not isinstance(r[k], str):
            problem(where, f"{k} must be a string")
    if not isinstance(r["line"], int):
        problem(where, "line must be an int")
    for k in ("summary", "machine_spec"):
        if isinstance(r[k], str) and not r[k].strip():
            problem(where, f"{k} is empty")
    rs = r["rust_spec"]
    if not isinstance(rs, dict) or set(rs) != RUST_FIELDS:
        problem(where, "rust_spec fields")
    else:
        if not isinstance(rs["signature"], str):
            problem(where, "rust_spec.signature must be a string")
        for k in RUST_FIELDS - {"signature"}:
            if not str_list(rs[k]):
                problem(where, f"rust_spec.{k} must be a list of strings")
    for k in ("compiler_contract", "global_invariants", "env_models"):
        if not str_list(r[k]):
            problem(where, f"{k} must be a list of strings")
    if not r["compiler_contract"]:
        problem(where, "compiler_contract is empty")
    if r["logic"] not in LOGIC:
        problem(where, f"logic {r['logic']!r}")
    if r["confidence"] not in CONFIDENCE:
        problem(where, f"confidence {r['confidence']!r}")
    if r["confidence"] == "partial" and not r["notes"].strip():
        problem(where, "partial confidence needs notes")
    if not isinstance(r["issues"], list):
        problem(where, "issues must be a list")
    else:
        for i in r["issues"]:
            if not isinstance(i, dict) or set(i) != {"kind", "text", "evidence"} or i.get("kind") not in ISSUE_KINDS:
                problem(where, f"bad issue {i!r}"[:200])


def load(paths):
    sites, invs = [], []
    for p in paths:
        with open(p, encoding="utf-8") as f:
            for n, line in enumerate(f, 1):
                where = f"{os.path.relpath(p, ROOT)}:{n}"
                if not line.strip():
                    continue
                try:
                    r = json.loads(line)
                except json.JSONDecodeError as e:
                    problem(where, f"json: {e}")
                    continue
                if r.get("kind") == "site":
                    check_site(where, r)
                    sites.append((where, r))
                elif r.get("kind") == "invariant":
                    if set(r) != INV_FIELDS or not all(isinstance(r[k], str) for k in INV_FIELDS):
                        problem(where, "invariant fields")
                    invs.append((where, r))
                else:
                    problem(where, f"unknown kind {r.get('kind')!r}")
    return sites, invs


def main():
    full = len(sys.argv) == 1
    paths = sorted(glob.glob(os.path.join(SPECS, "*.jsonl"))) if full else sys.argv[1:]
    if not full:
        paths = sorted(set(paths) | {os.path.join(SPECS, "invariants.jsonl")})
    sites, invs = load(paths)

    names = {}
    for where, r in invs:
        if r.get("name") in names:
            problem(where, f"invariant {r.get('name')} also defined at {names[r['name']]}")
        names[r.get("name")] = where
    for where, r in sites:
        for n in r.get("global_invariants", []):
            if n not in names:
                problem(where, f"undefined invariant {n}")

    with open(os.path.join(ROOT, "results", "asm-classes.jsonl"), encoding="utf-8") as f:
        expected = {}
        for line in f:
            r = json.loads(line)
            if r["kind"] == "asm":
                expected[(r["file"], r["line"])] = r
    with open(os.path.join(ROOT, "results", "asm-sites.jsonl"), encoding="utf-8") as f:
        listed = {(r["file"], r["line"]) for r in map(json.loads, f)}
    for key in sorted(listed ^ set(expected)):
        problem("results", f"{key[0]}:{key[1]} is in only one of asm-sites.jsonl and asm-classes.jsonl")
    seen = {}
    for where, r in sites:
        key = (r.get("file"), r.get("line"))
        if key not in expected:
            problem(where, f"not an asm site: {key}")
            continue
        e = expected[key]
        for k in ("fn", "what", "class", "concept"):
            if r.get(k) != e[k]:
                problem(where, f"{k} {r.get(k)!r} != {e[k]!r}")
        if key in seen:
            problem(where, f"duplicate of {seen[key]}")
        seen[key] = where
    if full:
        for key in sorted(set(expected) - set(seen)):
            problem("coverage", f"missing {key[0]}:{key[1]}")

    for p in problems:
        print(json.dumps(p, ensure_ascii=False))
    print(json.dumps({"kind": "summary", "sites": len(sites), "invariants": len(invs),
                      "expected": len(expected) if full else None, "problems": len(problems)}))
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
