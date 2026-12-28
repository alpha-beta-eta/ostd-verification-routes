#!/usr/bin/env python3
"""Negative cases: each edit of cases.json must be rejected in the named function.
Those with "accepted" are known limits, and must be accepted.
usage (root, Linux): neg.py <vostd checkout after graft.py and one successful verification> <out.jsonl> [names]

Each case runs in its own mount namespace, on an overlay over the checkout, so the
checkout itself is never written and nothing but `ostd` is checked again."""
import concurrent.futures, json, pathlib, re, subprocess, sys, tempfile, time
here = pathlib.Path(__file__).resolve().parent
v = pathlib.Path(sys.argv[1]).resolve()
out = pathlib.Path(sys.argv[2])
want = set(sys.argv[3:])
cases = [c for c in json.loads((here / "cases.json").read_text()) if not want or c["name"] in want]
assert cases and want <= {c["name"] for c in cases}
WORKERS = 8

def sh(*a, cwd=v):
    return subprocess.run(a, cwd=cwd, capture_output=True, text=True, check=True).stdout.strip()

versions = {"kind": "versions", "vostd": "d31b644c7 + irq.patch + graft.py",
            "verus": sh("git", "rev-parse", "HEAD", cwd=v / "tools/verus"),
            "verus_dirty": bool(sh("git", "status", "--porcelain", "-uno", cwd=v / "tools/verus"))}
sh("git", "merge-base", "--is-ancestor", "d31b644c7", "HEAD")
assert versions["verus"].startswith("3b87d58"), versions
stale = [(c["name"], n) for c in cases if (n := (v / c["file"]).read_text().count(c["old"])) != 1]
assert not stale, stale

def functions(text):
    """Line number -> the function it belongs to. The lines of a multi-line
    `#[verus_spec(` belong to the function below, all others to the last `fn` above."""
    name, attr, r = None, [], {}
    for i, l in enumerate(text.splitlines(), 1):
        if re.match(r"\s*#\[verus_spec\([^\]]*$", l) and not attr:
            attr = [i]
        m = re.match(r"\s*(?:pub(?:\([^)]*\))? )?(?:const |unsafe |open spec |closed spec |proof |axiom )*fn (\w+)", l)
        if m:
            name = m.group(1)
            for j in attr: r[j] = name
            attr = []
        elif attr:
            attr.append(i)
        r[i] = name
    return r

def run(c):
    text = (v / c["file"]).read_text()
    text = text.replace(c["old"], c["new"]) + c.get("append", "")
    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix="neg-", dir=v.parent) as d:
        d = pathlib.Path(d)
        for n in ("up", "work"): (d / n).mkdir()
        (d / "f.rs").write_text(text)
        script = ('set -e; mount -t overlay overlay -o lowerdir="$1",upperdir="$2/up",workdir="$2/work" "$1"; cd "$1"; '
                  'cp "$2/f.rs" "$3"; export CARGO_NET_OFFLINE=true; '
                  'exec cargo dv focus --package ostd -- --verify-only-module "$4"')
        p = subprocess.run(["unshare", "-m", "bash", "-c", script, "sh", str(v), str(d), c["file"], c["module"]],
                           capture_output=True, text=True, timeout=170)
    log = p.stdout + p.stderr
    # One record per rustc diagnostic: message, optional code, location.
    def fn(path, line):
        full = "ostd/specs/" + path.split("/specs/")[1] if "/specs/" in path else path
        t = text if full == c["file"] else (v / full).read_text()
        return functions(t).get(line)
    errs = []
    for m in re.finditer(r"(?m)^error(?:\[(E\d+)\])?: (.*)\n\s*--> (\S+?):(\d+):\d+", log):
        errs.append({"code": m[1], "msg": m[2], "file": m[3], "line": int(m[4]), "fn": fn(m[3], int(m[4]))})
    res = re.search(r"verification results:: (\d+) verified, (\d+) errors", log)
    r = {"kind": "case", "name": c["name"], "why": c["why"], "errors": errs,
         "verified": int(res[1]) if res else None, "failed": int(res[2]) if res else None}
    if "rustc" in c:
        r["status"] = "rejected-by-rustc"
        r["ok"] = p.returncode != 0 and bool(errs) and all(e["code"] == c["rustc"] for e in errs)
    elif c.get("accepted"):
        r["status"] = "accepted" if p.returncode == 0 and res and not int(res[2]) else "rejected"
        r["ok"] = r["status"] == "accepted" and int(res[1]) > 0
    else:
        r["status"] = "rejected-by-verus" if res and int(res[2]) else "accepted" if p.returncode == 0 else "other-error"
        r["ok"] = r["status"] == "rejected-by-verus" and bool(errs) and all(e["fn"] in c["fails_in"] and not e["code"] for e in errs)
    r["seconds"] = round(time.time() - t0)
    if not r["ok"]: r["log_tail"] = log[-1500:]
    print(("ok  " if r["ok"] else "BAD "), c["name"], r["status"], [(e["fn"], e["msg"][:60]) for e in errs], f'{r["seconds"]}s', flush=True)
    return r

with concurrent.futures.ThreadPoolExecutor(WORKERS) as ex:
    rs = list(ex.map(run, cases))
bad = [r["name"] for r in rs if not r["ok"]]
if not want:
    out.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in [versions] + rs))
print(f"{len(rs) - len(bad)}/{len(rs)} as expected", bad)
sys.exit(bool(bad))
