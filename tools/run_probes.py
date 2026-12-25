#!/usr/bin/env python3
"""Run every capture probe under both panic strategies and compare with the
expected status, which is the same for both.
Usage: run_probes.py [results.json]   (exit 1 on any mismatch)"""
import json, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
W = os.environ.get('ANNEAL_EVAL', os.path.expanduser('~/anneal-eval'))
S = W + '/rustup/toolchains/nightly-2026-05-31-x86_64-unknown-linux-gnu'
O = tempfile.mkdtemp(prefix='probes-', dir=W)

def one(job):
    c, panic = job
    src = f"{R}/probes/{c['file']}"
    r = subprocess.run([W + '/target/debug/anneal-rustc-capture', 'capture', '--crate-root', src,
        '--source-file', src, '--crate-name', 'probe', '--panic', panic, '--sysroot', S,
        '--target', c.get('target', 'x86_64-unknown-linux-gnu'), '--out-dir', f"{O}/{c['id']}-{panic}"]
        + c['args'], capture_output=True, text=True, timeout=60)
    out = next((json.loads(l) for l in reversed(r.stdout.splitlines()) if l.startswith('{')), {})
    why = [u['reason'] for u in out.get('unsupported', [])] or out.get('diagnostics', [])
    return {'id': c['id'], 'panic': panic, 'level': c['level'], 'status': out.get('status', f'rc={r.returncode}'),
            'reasons': why, 'as_expected': out.get('status') == c['expect']}

with open(R + '/probes/cases.json') as f: cases = json.load(f)
with ThreadPoolExecutor(8) as ex: res = list(ex.map(one, [(c, p) for c in cases for p in ('abort', 'unwind')]))
for r in res: print('ok  ' if r['as_expected'] else 'DIFF', r['id'], r['panic'], r['status'], '; '.join(r['reasons'])[:110])
if len(sys.argv) > 1:
    with open(sys.argv[1], 'w', newline='\n') as f: json.dump(res, f, indent=1); f.write('\n')
sys.exit(not all(r['as_expected'] for r in res))
