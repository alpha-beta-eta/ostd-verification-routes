# Give every failed kernel check (class panic, overflow or memory) a verdict:
#   python3 verdict.py <kani-sweep-kernel.jsonl> <dir with the raw Kani json of each part> <out.jsonl>
# The rules below record a manual reading of the source at 2912c5390; they are not an analysis.
# Verdicts:
#   known        a defect with a public upstream issue
#   defect       a defect without a public record that we found
#   oom          unwraps an allocation failure on a path that user programs reach (general issue: #3161)
#   latent       wrong only if a device misbehaves, a disk is huge, or future code breaks an invariant
#   state        global or per-task state that Kani leaves uninitialized
#   precondition arguments or fields that no caller can produce (type invariant, documented panic, checked by caller)
#   tool         not about the kernel: generic instances, invalid atomic orderings, functions that are never called
import json, sys, collections as C
res, raw, out = sys.argv[1:]
R = [json.loads(l) for l in open(res, encoding="utf-8")]
want = C.defaultdict(dict)
for r in R:
    if r["class"] in ("panic", "overflow", "memory"): want[r["part"]][(r["fn"], r["file"], r["line"])] = r["class"]
AT = {  # source position of the function -> verdict, reason
    "exfat/super_block.rs:48": ("known", "#3800, #3799: unchecked superblock fields"),
    "block/src/partition.rs:32": ("known", "#4416: GPT extent"),
    "aster-util/src/safe_ptr.rs:298": ("known", "#4532: byte_offset"),
    "exfat/utils.rs:160": ("defect", "wrong sign for positive UTC offsets, see routes/exfat-qemu; the reported overflow itself is unreachable"),
    "virtio/src/device/input/device.rs:288": ("latent", "asserts that the device offers no feature bits instead of masking them"),
    "virtio/src/device/entropy/device.rs:228": ("latent", "the used length reported by the device is not checked against the buffer"),
    "pci/src/cfg_space.rs:541": ("latent", "underflows if a BAR has no writable address bit"),
    "1-crypto/crypto_log.rs:1004": ("latent", "underflows when a log with more than 102^3 data blocks (about 4 GiB) is opened"),
}
OOM = ("fs/pipe/common.rs:", "tty/line_discipline.rs:86", "pty/driver.rs:39", "tty/mod.rs:80", "cgroupfs/controller/cpu.rs:", "per_cpu_counter.rs:23")
ALIGN = ("message_header.rs:", "inotify.rs:600", "vmo/mod.rs:1414", "ramfs/fs.rs:351")
STATE_SITES = ("sched_class/time.rs:14", "ostd/src/cpu/id.rs:25")
def verdict(at, fn, fails):
    for k, v in AT.items():
        if at.endswith(k): return v
    d = " ".join(x["d"] for x in fails); locs = [x["loc"] for x in fails]
    std = [l for l in locs if "/rustlib/" in l or l.startswith("None")]
    if any("coeff.rs" in l for l in locs): return "known", "#4533, #4534: Coeff arithmetic"
    if "fs/pipe/common.rs:" in at: return "oom", "#4527: pipe creation unwraps a failed frame allocation; reproduced with pipe-oom.c"
    if any(k in at for k in OOM): return "oom", "unwraps a failed frame or per-CPU allocation"
    if "fixed_str.rs:" in at: return "latent", "FixedCStr is Pod, so bytes copied from user space can lack the NUL it relies on; no caller does this today"
    if "new_field_ptr" in fn: return "tool", "field_ptr! helper with an arbitrary offset; real offsets are compile-time constants"
    if "typeflags-util" in at: return "tool", "type-level function that is never called"
    if any("sync/atomic.rs" in l for l in locs): return "tool", "atomic access with an ordering that is invalid for it"
    if any(k in at for k in ALIGN): return "precondition", "align_up of a length that callers bound"
    if any(l.endswith(STATE_SITES) for l in locs): return "state", "TSC frequency or CPU count not initialized"
    if len(std) == len(locs) and any("option.rs" in l for l in locs) and not any(k in at for k in ("options.rs:", "process/process/mod.rs:874", "ramfs/fs.rs:367")):
        return "state", "global Once, current task or option value not set"
    if len(std) == len(locs) and any("result.rs" in l for l in locs): return "state", "initialization step or allocator state missing in the harness"
    return "precondition", "type invariant, documented panic or range checked by the callers"
T = C.Counter(); n = 0
with open(out, "w", encoding="utf-8", newline="\n") as w:
    for part, m in want.items():
        for h in json.load(open(f"{raw}/{part}.json"))["harnesses"]:
            c = m.get((h["name"], h["file"], h["line"]))
            if not c or not h["failed_properties"] or h["outcome"].get("verdict") == "SUCCESS": continue
            fails = [{"d": x["description"], "loc": f"{x.get('file')}:{x.get('line')}".split("/lib/rustlib/")[-1]
                      if "/rustlib/" not in str(x.get("file")) else "/rustlib/" + f"{x['file']}:{x['line']}".split("/rustlib/")[1]} for x in h["failed_properties"]]
            at = f"{h['file']}:{h['line']}"; v, why = verdict(at, h["name"], fails); T[v] += 1; n += 1
            w.write(json.dumps({"part": part, "fn": h["name"], "at": at, "class": c, "verdict": v, "why": why, "fails": fails}, ensure_ascii=False) + "\n")
print(json.dumps({"n": n, **T}))
