"""Anneal capture probes on the two kernel samples (no proofs). Run in WSL: python3 probe.py > ../../results/anneal-kernel-probes.jsonl
One JSON object per function: {file, fn, status, reasons}. Capture succeeding says nothing about correctness."""
import json, os, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); W = os.environ.get("ANNEAL_EVAL", os.path.expanduser("~/anneal-eval"))
S = W + "/rustup/toolchains/nightly-2026-05-31-x86_64-unknown-linux-gnu"; O = tempfile.mkdtemp(prefix="kprobes-")
F = {"range-lock/range_lock_core.rs": ["insert_lock_into_list", "unlock", "FileRange::new", "FileRange::set_start", "FileRange::set_end",
        "FileRange::overlap_with", "FileRange::merge", "RangeLock::merge_with", "RangeLock::set_start"],
     "exfat-bitmap/bitmap.rs": ["ExfatBitmap::find_next_unused_cluster_range", "ExfatBitmap::find_next_unused_cluster_range_by_bits",
        "ExfatBitmap::adjust_head_pos", "ExfatBitmap::check_mid_units", "ExfatBitmap::make_range", "ExfatBitmap::is_used"]}
def one(job):
    i, (f, fn) = job; src = f"{R}/{f}"
    r = subprocess.run([W + "/target/debug/anneal-rustc-capture", "capture", "--crate-root", src, "--source-file", src, "--crate-name", "probe",
        "--panic", "abort", "--sysroot", S, "--target", "x86_64-unknown-linux-gnu", "--out-dir", f"{O}/{i}", "--select", fn], capture_output=True, text=True, timeout=60)
    o = next((json.loads(l) for l in reversed(r.stdout.splitlines()) if l.startswith("{")), {})
    return {"file": f, "fn": fn, "status": o.get("status", f"rc={r.returncode}"),
            "reasons": [] if o.get("status") == "captured" else ([u["reason"] for u in o.get("unsupported", [])] or o.get("diagnostics", []) or r.stderr.splitlines()[-2:])[:4]}
with ThreadPoolExecutor(6) as ex:
    for r in ex.map(one, enumerate((f, n) for f, ns in F.items() for n in ns)): print(json.dumps(r, ensure_ascii=False))
