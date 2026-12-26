# SPDX-License-Identifier: MPL-2.0
#
# Runs Verus on switch.rs and on mutants that each drop one assumption.
# Every mutant must fail; the original must pass. One JSON object per line on
# stdout. Usage: python3 probes.py /path/to/verus > results.jsonl
import json
import os
import subprocess
import sys
import tempfile

KNOWN_VERUS = {"0.2026.12.24.7398a6c"}

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = open(os.path.join(HERE, "switch.rs"), encoding="utf-8").read()

# (name, what it removes, old text, new text). Each old text must occur once.
MUTANTS = [
    ("no-scheduler-contract",
     "switch_to_task no longer requires that next has not exited",
     "        // Scheduler contract: never pick a task that has exited.\n"
     "        !has_exited(next.id@),\n",
     ""),
    ("no-exited-conjunct",
     "the Task invariant no longer ties an Exited token to has_exited",
     "                    && (s.cont() == Cont::Exited ==> has_exited(id@)),\n",
     ""),
    ("no-exclusion-lemma",
     "switch_to_task no longer uses Running/Suspended exclusivity",
     "        lemma_running_excludes_suspended(&me, &next_tok);\n",
     ""),
    ("exit-without-mark",
     "exit_current no longer requires that the task is marked exited",
     "        me.task() == cur.id@,\n        has_exited(cur.id@),\n",
     "        me.task() == cur.id@,\n"),
    ("no-parking",
     "after_switching_to no longer parks the previous token",
     "            g = Some(s);\n",
     ""),
]


def verus_version(verus):
    out = subprocess.run([verus, "--version"], capture_output=True, text=True).stdout
    for line in out.splitlines():
        line = line.strip()
        if line.startswith("Version:"):
            return line.split(":", 1)[1].strip()
    raise SystemExit("cannot read Verus version")


def run(verus, text):
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "switch.rs")
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        p = subprocess.run([verus, path, "--output-json"], capture_output=True, text=True)
    try:
        res = json.loads(p.stdout)["verification-results"]
    except (json.JSONDecodeError, KeyError):
        # Did not reach verification (e.g. a type error in the mutant).
        return {"kind": "error", "exit": p.returncode, "stderr": p.stderr[-400:]}
    return {"kind": "verified" if res["success"] else "failed",
            "verified": res["verified"], "errors": res["errors"]}


def main():
    verus = sys.argv[1]
    version = verus_version(verus)
    if version not in KNOWN_VERUS:
        raise SystemExit(f"unknown Verus {version}; known: {sorted(KNOWN_VERUS)}")
    meta = {"verus": version, "asterinas": "2912c5390"}
    ok = True
    cases = [("original", "nothing", None, None)] + MUTANTS
    for name, what, old, new in cases:
        if old is None:
            text = SRC
            expect = "verified"
        else:
            if SRC.count(old) != 1:
                raise SystemExit(f"{name}: anchor occurs {SRC.count(old)} times")
            text = SRC.replace(old, new)
            expect = "failed"
        r = run(verus, text)
        good = r["kind"] == expect
        ok &= good
        print(json.dumps({"probe": name, "removes": what, "expect": expect,
                          "result": r, "as_expected": good, **meta},
                         ensure_ascii=False), flush=True)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
