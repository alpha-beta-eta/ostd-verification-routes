#!/usr/bin/env python3
"""Verify glue.rs, tlb.rs and the cases of cases.json, in parallel. Run in WSL.
Every case is {name, deps, expect, note} plus either `code` (a module of its own;
a failure must be on the line marked //~) or `module`, `replace`, `in` (an edit of
that module; a failure must be inside that function). A case the borrow checker should refuse
names the rustc error in `code_is`. Writes results/asm-rust.jsonl."""
import concurrent.futures as cf, hashlib, json, os, subprocess, sys, tempfile, time
here = os.path.dirname(os.path.abspath(__file__))
spec = os.path.join(here, '..', 'asm-verus')
VERUS = os.path.expanduser('~/routes/verus-7c69201/verus-x86-linux/verus')
COMMIT = '7c69201dc9760da87be2306d74fc2f281a4fbf50'
ENV = {**os.environ, 'PATH': os.path.expanduser('~/.cargo/bin') + ':' + os.environ['PATH']}

def src(m):
    p = os.path.join(here, m + '.rs')
    return open(p if os.path.exists(p) else os.path.join(spec, m + '.rs'), encoding='utf8').read()

def origins(span):
    "The span and, for code made by a macro, the places it was expanded from."
    while span:
        yield span
        span = (span.get('expansion') or {}).get('span')

def verify(c):
    files = {m: src(m) for m in c['deps']}
    if 'code' in c:
        mod = 'case'
        uses = ''.join(f'use crate::{m}::*;\n' for m in c['deps'])
        files[mod] = 'use vstd::prelude::*;\n' + uses + 'verus! {\n' + '\n'.join(c['code']) + '\n}\n'
    else:
        mod = c['module']
        files[mod] = src(mod)
        if 'replace' in c:
            a, b = c['replace']
            if files[mod].count(a) != 1: sys.exit(f"{c['name']}: text to replace occurs {files[mod].count(a)} times")
            files[mod] = files[mod].replace(a, b)
    with tempfile.TemporaryDirectory() as d:
        for m, t in files.items(): open(f'{d}/{m}.rs', 'w', encoding='utf8').write(t)
        open(f'{d}/lib.rs', 'w').write('#![allow(unused, non_snake_case)]\n' + ''.join(f'pub mod {m};\n' for m in files))
        t0 = time.time()
        try:
            p = subprocess.run([VERUS, '--crate-type=lib', 'lib.rs', '--num-threads', '2', '--verify-only-module', mod,
                                '--output-json', '--error-format=json'], cwd=d, env=ENV, capture_output=True, text=True, timeout=240)
        except subprocess.TimeoutExpired:
            return {'name': c['name'], 'pass': False, 'outcome': 'timeout'}
    vr = json.loads(p.stdout)['verification-results'] if p.stdout.strip() else {}
    errs, codes, text = [], [], ''
    for line in p.stderr.splitlines():
        if not line.startswith('{'): continue
        e = json.loads(line)
        if e.get('level') == 'error':
            text += e.get('rendered') or ''
            if e.get('code'): codes.append(e['code']['code'])
        if e.get('level') == 'error' and e.get('spans'):
            errs.append({'message': e['message'], 'lines': [s['line_start'] for x in e['spans'] for s in origins(x) if s['file_name'] == mod + '.rs']})
    lines = files[mod].split('\n')
    if codes or vr.get('encountered-vir-error') or 'verified' not in vr:
        outcome = 'rejected-before-verification'
    else:
        outcome = 'ok' if vr['errors'] == 0 and p.returncode == 0 else 'fail'
    good = outcome == c['expect']
    if good and outcome == 'fail':
        if 'code' in c: good = len(errs) == 1 and any('//~' in lines[i - 1] for i in errs[0]['lines'])
        else:
            a = next(i for i, l in enumerate(lines, 1) if f"fn {c['in']}(" in l)
            b = next(i for i in range(a, len(lines) + 1) if lines[i - 1] == '}')
            good = any(a <= i <= b for e in errs for i in e['lines'])
    if good and outcome.startswith('rejected'): good = codes == [c['code_is']]
    r = {'name': c['name'], 'expect': c['expect'], 'outcome': outcome, 'pass': good, 'verified': vr.get('verified'),
         'errors': vr.get('errors'), 'messages': errs, 'codes': codes, 'seconds': round(time.time() - t0, 1), 'note': c['note']}
    if not good: r['stderr'] = text[-2500:]
    return r

v = json.loads(subprocess.run([VERUS, '--version', '--output-json'], env=ENV, capture_output=True, text=True).stdout)['verus']
if v['commit'] != COMMIT: sys.exit(f"Verus {v['commit']}, expected {COMMIT}")
cases = [{'name': 'glue', 'deps': ['common', 'riscv'], 'module': 'glue', 'expect': 'ok', 'note': '衔接定理, 桩和调用者'},
         {'name': 'tlb', 'deps': ['common', 'arm_state', 'arm'], 'module': 'tlb', 'expect': 'ok', 'note': 'TLB 模型, 定理和反例'},
         {'name': 'switch', 'deps': ['common', 'riscv', 'glue'], 'module': 'switch', 'expect': 'ok', 'note': '任务切换: 衔接定理, 令牌, processor.rs 的函数'}]
cases += json.load(open(os.path.join(here, 'cases.json'), encoding='utf8'))
if sys.argv[1:]: cases = [c for c in cases if c['name'] in sys.argv[1:]]
with cf.ThreadPoolExecutor(int(os.environ.get('N', 8))) as ex: rs = list(ex.map(verify, cases))
for r in rs: print('PASS' if r['pass'] else 'BAD ', r['name'], r['outcome'], r.get('verified'), r.get('errors'), r.get('seconds'), r.get('stderr', ''))
if not sys.argv[1:]:
    head = {'kind': 'versions', 'verus': v['version'], 'commit': v['commit'],
            'sha256': {m: hashlib.sha256(src(m).encode()).hexdigest() for m in ['common', 'riscv', 'arm_state', 'arm', 'glue', 'tlb', 'switch']}}
    with open(os.path.join(here, '..', '..', 'results', 'asm-rust.jsonl'), 'w', encoding='utf8') as f:
        for r in [head] + rs: f.write(json.dumps(r, ensure_ascii=False) + '\n')
sys.exit(any(not r['pass'] for r in rs))
