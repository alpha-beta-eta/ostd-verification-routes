#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Check patches/vostd-tlb-page-keeper.patch and its negative controls.

Usage: check_page_keeper.py VOSTD [OUTPUT.jsonl]

VOSTD is a checkout of vostd bc8c9561f with the patch applied and Verus built
(`cargo dv bootstrap`). Each control breaks one thing in a scratch copy, and
verification must then fail inside the function that was changed.

Output, one object per line:
  {"check": str, "ok": bool, "verified": int, "errors": int,
   "expected": str | null, "failed_in": [str], "vostd": str, "verus": str}
"""
import concurrent.futures as futures
import hashlib
import json
import os
import pathlib
import queue
import re
import shutil
import subprocess
import sys
import tempfile

BASE = "bc8c9561f"
VERUS = "7398a6c"
WORKERS = 4
PATCH = pathlib.Path(__file__).parent.parent / "patches/vostd-tlb-page-keeper.patch"
TLB = "ostd/src/mm/tlb.rs"
SPACE = "ostd/src/mm/vm_space.rs"
MODULE = {TLB: "mm::tlb", SPACE: "mm::vm_space"}

FULL_FLUSH = """            #[verus_spec(with Tracked(&mut *tlb))]
            crate::arch::mm::tlb_flush_all_excluding_global();
"""
CLEAR = """        #[verus_spec(with Tracked(&*tlb))]
        self.clear_without_flush();
"""
BRANCH = "        if self.need_flush_all {\n" + FULL_FLUSH
KEEP = """        }
        proof! {
            assert(self.kept()"""

# (name, file, old text, new text, function that must fail)
CONTROLS = [
    ("tlb-unmodified", TLB, "", "", None),
    ("vm-space-unmodified", SPACE, "", "", None),
    ("flush-all-skips-full-flush", TLB, FULL_FLUSH, "", "flush_all"),
    ("flush-all-skips-single-flushes", TLB,
     """                    #[verus_spec(with Tracked(&mut *tlb))]
                    op.perform_on_current();
""", "", "flush_all"),
    ("flush-all-releases-first", TLB, BRANCH, CLEAR + BRANCH, "flush_all"),
    ("push-forgets-operation", TLB,
     "        self.ops[self.size] = Some(op);\n        self.size += 1;\n",
     "        self.ops[self.size] = Some(op);\n", "push"),
    ("push-drops-frame", TLB,
     "            self.page_keeper.push(page);\n" + KEEP, KEEP, "push"),
    ("push-from-loses-full-flush", TLB,
     "if other.need_flush_all || self.size", "if self.size", "push_from"),
    ("unmap-flushes-next-page", SPACE,
     "TlbFlushOp::Address(va), frame", "TlbFlushOp::Address(va + PAGE_SIZE), frame", "unmap"),
    ("unmap-flushes-one-page-of-table", SPACE,
     "TlbFlushOp::Range(va..va + len), pt", "TlbFlushOp::Range(va..va + PAGE_SIZE), pt", "unmap"),
    ("unmap-does-not-keep-frame", SPACE,
     "issue_tlb_flush_with(TlbFlushOp::Address(va), frame.into_dyn())",
     "issue_tlb_flush(TlbFlushOp::Address(va))", "unmap"),
    ("map-flushes-next-page", SPACE,
     "TlbFlushOp::Address(start_va),\n", "TlbFlushOp::Address(start_va + PAGE_SIZE),\n", "map"),
    ("map-does-not-keep-frame", SPACE,
     """issue_tlb_flush_with(
                    TlbFlushOp::Address(start_va),
                    old_frame.into_dyn(),
                )""", "issue_tlb_flush(TlbFlushOp::Address(start_va))", "map"),
]


def git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], check=True, capture_output=True,
                          text=True).stdout.strip()


def check_versions(vostd):
    """Refuse any other vostd source or Verus revision."""
    diff = git(vostd, "diff", BASE, "--", "ostd")
    if diff.strip() != PATCH.read_text(encoding="utf-8").strip():
        sys.exit(f"{vostd}: ostd is not {BASE} plus {PATCH.name}")
    verus = git(vostd / "tools/verus", "rev-parse", "HEAD")
    if not verus.startswith(VERUS):
        sys.exit(f"expected Verus {VERUS}, found {verus}")
    digest = hashlib.sha256(PATCH.read_bytes()).hexdigest()[:12]
    return f"{BASE}+{digest}", verus[:7]


def copy_tree(vostd, to):
    skip = {str(vostd / "tools/verus"), str(vostd / ".git")}
    shutil.copytree(vostd, to, symlinks=True, ignore=lambda d, names: [
        n for n in names if os.path.join(d, n) in skip])
    os.symlink((vostd / "tools/verus").resolve(), to / "tools/verus")


def enclosing_function(lines, line):
    """The last `fn` above `line`, or the next one if `line` is in its contract."""
    # A contract is written above its function, inside `#[verus_spec(`.
    for i in range(line - 1, -1, -1):
        if re.match(r"    #\[verus_spec\(", lines[i]):
            for later in lines[i:]:
                if found := re.search(r"\bfn (\w+)", later):
                    return found[1]
        if found := re.match(r"\s*(?:pub(?:\(\w+\))? )?(?:const |unsafe |proof |spec )*fn (\w+)",
                             lines[i]):
            return found[1]
    return "?"


def run(tree, control, versions):
    name, file, old, new, expected = control
    path = tree / file
    original = path.read_text(encoding="utf-8")
    text = original
    if expected:
        if original.count(old) != 1:
            sys.exit(f"{name}: the text to change occurs {original.count(old)} times")
        text = original.replace(old, new)
    path.write_text(text, encoding="utf-8")
    try:
        done = subprocess.run(
            ["cargo", "dv", "focus", "--package", "ostd", "--", "--verify-only-module",
             MODULE[file], "--triggers-mode", "silent"],
            cwd=tree, capture_output=True, text=True, timeout=400)
    finally:
        path.write_text(original, encoding="utf-8")
    out = re.sub(r"\x1b\[[0-9;]*m", "", done.stdout + done.stderr)
    result = re.findall(r"verification results:: (\d+) verified, (\d+) errors", out)
    if not result:
        sys.exit(f"{name}: no verification result\n{out[-2000:]}")
    verified, errors = map(int, result[-1])
    lines = text.split("\n")
    failed = sorted({
        enclosing_function(lines, int(line)) if where == file else where
        for where, line in re.findall(r"^error.*\n\s*--> ([^:\n]+):(\d+)", out, re.M)})
    ok = (done.returncode != 0 and errors > 0 and failed == [expected]) if expected else (
        done.returncode == 0 and errors == 0)
    return {"check": name, "ok": ok, "verified": verified, "errors": errors,
            "expected": expected, "failed_in": failed, "vostd": versions[0],
            "verus": versions[1]}


def main():
    vostd = pathlib.Path(sys.argv[1]).resolve()
    output = open(sys.argv[2], "w", encoding="utf-8") if len(sys.argv) > 2 else sys.stdout
    versions = check_versions(vostd)
    with tempfile.TemporaryDirectory(dir=vostd.parent) as scratch:
        trees = queue.Queue()
        for i in range(WORKERS):
            tree = pathlib.Path(scratch) / str(i)
            copy_tree(vostd, tree)
            trees.put(tree)

        def job(control):
            tree = trees.get()
            try:
                return run(tree, control, versions)
            finally:
                trees.put(tree)

        ok = True
        with futures.ThreadPoolExecutor(WORKERS) as pool:
            for result in pool.map(job, CONTROLS):
                ok &= result["ok"]
                print(json.dumps(result), file=output, flush=True)
                print(("ok   " if result["ok"] else "FAIL ") + result["check"], file=sys.stderr)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
