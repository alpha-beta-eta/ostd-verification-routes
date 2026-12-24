#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Check theorem/user_confinement.rs, then check that each contract is needed.

Usage: check_theorem.py <verus binary>. Each mutation weakens one contract or
hardware rule and must make a proof fail. Prints one JSON object per check.
"""
import json, pathlib, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

VERSIONS = {"0.2026.11.20.5ef50d5"}
SRC = pathlib.Path(__file__).resolve().parent.parent / "theorem" / "user_confinement.rs"
MUTATIONS = {
    "unmap-does-not-pin": (
        "root == s.cr3 ==> forall|p: int| mapped(s, vpn, p) ==> #[trigger] (s2.pinned)(vpn, p)", "true"),
    "release-ignores-pending-flush": ("forall|v: int| !#[trigger] (s.pinned)(v, page)", "true"),
    "release-ignores-mappings": (
        "!(#[trigger] walk(s.mem, r, v) matches Some(t) && t.u && t.page == page)",
        "(#[trigger] walk(s.mem, r, v) == walk(s.mem, r, v))"),
    "map-accepts-kernel-page": ("t.u && user_page((s.usage)(t.page))\n        },", "t.u\n        },"),
    "activate-keeps-user-entries": ("(s2.tlb)(f) ==> (s.tlb)(f) && !f.t.u", "(s2.tlb)(f) ==> (s.tlb)(f)"),
    "drop-active-space": ("&&& root != s.cr3\n", "&&& true\n"),
    "kernel-writes-page-tables": (
        "(s.usage)(w / 512) is PageTable ==> (s2.mem)(w) == (s.mem)(w)\n        },\n        Step::Alloc",
        "(s2.mem)(w) == (s2.mem)(w)\n        },\n        Step::Alloc"),
    "trap-frame-anywhere": (
        "forall|w: int| #[trigger] (s2.trap_frame)(w) ==> (s.usage)(w / 512) is Kernel\n        },", "true\n        },"),
    "cpu-ignores-user-bit": ("t.u && (a is Write ==> t.w)", "(a is Write ==> t.w)"),
}


def run(verus, text):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "user_confinement.rs"
        f.write_text(text, encoding="utf8")
        out = subprocess.run([verus, "--output-json", "--triggers-mode", "silent", str(f)],
                             cwd=d, capture_output=True, text=True, timeout=300).stdout
    return json.loads(out)


def main():
    verus = sys.argv[1]
    text = SRC.read_text(encoding="utf8")
    base = run(verus, text)
    version = base["verus"]["version"]
    if version not in VERSIONS:
        sys.exit(f"unknown Verus version {version}; known: {sorted(VERSIONS)}")
    for name, (old, _) in MUTATIONS.items():
        assert text.count(old) == 1, name
    with ThreadPoolExecutor(4) as pool:
        mutants = pool.map(lambda edit: run(verus, text.replace(*edit)), MUTATIONS.values())
        results = [("statement", base), *zip(MUTATIONS, mutants)]
    ok = True
    for name, out in results:
        res = out["verification-results"]
        if name == "statement":
            good = res["success"] and res["errors"] == 0 and res["verified"] > 0
        else:
            # A front-end error would not count as a failed proof.
            good = not res["encountered-vir-error"] and res["verified"] > 0 and res["errors"] > 0
        ok &= good
        print(json.dumps({"check": name, "ok": good, "verified": res["verified"],
                          "errors": res["errors"], "verus": version}))
    sys.exit(not ok)


if __name__ == "__main__":
    main()
