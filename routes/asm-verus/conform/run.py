"""run.py [-o FILE] [part ...]: run the parts (default: all) and write one JSON file with versions, rows and totals.
Parts: transcribe headers rv64 a64 la64 kvm tcg selftest. Exit code 1 if anything differs that is not documented."""
import contextlib, hashlib, io, json, subprocess, sys, time
from pathlib import Path
import a64, headers, la64, rv64, selftest, transcribe, x64
from harness import HERE, OSTD, WORK

PARTS = {'transcribe': transcribe.main, 'headers': headers.main, 'rv64': rv64.main, 'a64': a64.main, 'la64': la64.main,
         'kvm': lambda: x64.main('kvm'), 'tcg': lambda: x64.main('tcg'), 'selftest': selftest.main}

def out(*a):
    try: return subprocess.run(a, capture_output=True, text=True, timeout=20).stdout.strip().split('\n')[0]
    except (OSError, subprocess.TimeoutExpired) as e: return f'unknown ({type(e).__name__})'

def shas(): return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(HERE.parent.glob('*.rs')) if p.name in {f'{m}.rs' for m in ('common', 'x86_state', 'x86', 'x86_sys', 'riscv', 'arm_state', 'arm', 'arm_sys', 'loongarch')}}

def main():
    a = sys.argv[1:]; dst = HERE / 'results.json'
    if '-o' in a: i = a.index('-o'); dst = Path(a[i + 1]); del a[i:i + 2]
    before = shas(); res = {}; bad = []
    for p in a or PARTS:
        t = time.time(); buf = io.StringIO()
        try:
            with contextlib.redirect_stdout(buf): r = PARTS[p]()
            err = None
        except Exception as e: r, err = None, f'{type(e).__name__}: {e}'
        rows = r if isinstance(r, list) else []
        if p == 'transcribe' and r:
            rows, lost = r; n = {}
            for x in rows:
                for k, v in x['count'].items(): n[k] = n.get(k, 0) + v
            f = sum(len(x['unjudged']) for x in rows) + len(lost)
        else:
            n = {}
            for x in rows: n[x['status']] = n.get(x['status'], 0) + 1
            f = sum(v for k, v in n.items() if k not in ('same', 'known', 'caught'))
        if err or f or not rows: bad.append(p)
        res[p] = {'totals': n, 'failed': f, 'error': err, 'seconds': round(time.time() - t, 1), 'rows': rows}
        print(f"{p:11s} {n} {'ok' if p not in bad else 'FAILED'} {err or ''} {res[p]['seconds']} s", flush=True)
        if p in bad: print(buf.getvalue()[-3000:])
    v = {'verus': str(selftest.VERUS), 'asterinas': out('git', '-C', str(OSTD), 'rev-parse', 'HEAD'), 'qemu': out('qemu-system-riscv64', '--version'), 'as': out('as', '--version'),
         'cpu': next((l.split(':')[1].strip() for l in open('/proc/cpuinfo') if l.startswith('model name')), 'unknown'), 'spec sha256': before}
    if shas() != before: print('the spec files changed during the run'); bad.append('spec changed')
    dst.write_text(json.dumps({'versions': v, 'failed': bad, 'parts': res}, ensure_ascii=False, indent=1, default=str) + '\n', encoding='utf8')
    print('written', dst); return bool(bad)

if __name__ == '__main__': sys.exit(main())
