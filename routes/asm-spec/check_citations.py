# SPDX-License-Identifier: MPL-2.0
#
# Checks that every `path:line` citation in routes/asm-spec/specs/*.jsonl
# names a tracked file of the Asterinas checkout that has at least that many
# lines. It does not check that the line says what the spec claims.
#   python3 check_citations.py /path/to/asterinas
# One JSON object per line; exits 1 if a citation cannot be resolved.
import collections
import glob
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EXPECTED_COMMIT = "2912c5390"
CITE = re.compile(r"([A-Za-z0-9_./-]+\.(?:rs|S|ld|toml|json|template))(?::|：)(\d+)")


def main():
    root = sys.argv[1]
    head = subprocess.run(["git", "-C", root, "rev-parse", "--short=9", "HEAD"],
                          capture_output=True, text=True, check=True).stdout.strip()
    if head != EXPECTED_COMMIT:
        raise SystemExit(f"checkout is at {head}, expected {EXPECTED_COMMIT}")
    dirty = subprocess.run(["git", "-C", root, "status", "--porcelain"],
                           capture_output=True, text=True, check=True).stdout.strip()
    files = subprocess.run(["git", "-C", root, "ls-files"],
                           capture_output=True, text=True, check=True).stdout.split()
    by_suffix = collections.defaultdict(list)
    for f in files:
        parts = f.split("/")
        for i in range(len(parts)):
            by_suffix["/".join(parts[i:])].append(f)
    nlines = {}

    def lines(f):
        if f not in nlines:
            with open(os.path.join(root, f), "rb") as fh:
                nlines[f] = fh.read().count(b"\n") + 1
        return nlines[f]

    cites = collections.defaultdict(set)
    for p in sorted(glob.glob(os.path.join(HERE, "specs", "*.jsonl"))):
        for n, line in enumerate(open(p, encoding="utf-8"), 1):
            for m in CITE.finditer(line):
                cites[(m.group(1).lstrip("./"), int(m.group(2)))].add(f"{os.path.basename(p)}:{n}")

    counts = collections.Counter()
    bad = False
    for (path, ln), where in sorted(cites.items()):
        cands = by_suffix.get(path, [])
        if not cands:
            status = "no-file"
        elif not any(ln <= lines(c) for c in cands):
            status = "line-out-of-range"
        elif len(cands) > 1:
            status = "ambiguous"
        else:
            status = "ok"
        counts[status] += 1
        if status in ("no-file", "line-out-of-range"):
            bad = True
            print(json.dumps({"kind": "citation", "status": status, "path": path, "line": ln,
                              "candidates": cands[:3], "in": sorted(where)}, ensure_ascii=False))
    print(json.dumps({"kind": "summary", "asterinas": head, "dirty": bool(dirty),
                      "citations": len(cites), **counts}))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
