"""ext_check.py [ostd dir]: every operation of results/asm-ext.jsonl has exactly one `@ext` block in
the required form, and every dep_call/dep_use row of results/asm-classes.jsonl is accounted for.
With the OSTD source directory, also check that each listed site names the operation."""
import json, re, sys
from collections import Counter
from pathlib import Path
from check import FN
here = Path(__file__).parent; res = here.parents[1] / 'results'
load = lambda f: [json.loads(l) for l in open(res / f, encoding='utf8')]
KEYS = ('使用', '作用', '前提', '保证', '注意')

def blocks(path):
    for p in re.split(r'(?m)^// @ext ', path.read_text(encoding='utf8'))[1:]:
        head, body = p.split('\n', 1)
        m = re.fullmatch(r'(\S+) level=(derived|contract) name=(\w+)', head.strip())
        if not m: raise SystemExit(f'{path.name}: bad header {head!r}')
        doc = []
        for l in body.split('\n'):
            k = re.match(r'// (\w+): (.+)', l)
            if not k or k[1] not in KEYS: break
            doc.append((k[1], k[2]))
        yield dict(op=m[1], level=m[2], name=m[3], doc=doc, body=body, file=path.name)

def main():
    inv = load('asm-ext.jsonl'); bad = []
    ops = {r['op']: r for r in inv if r['status'] in ('covered', 'added')}
    if len({r['op'] for r in inv}) != len(inv): bad.append('inventory: duplicate operation')
    bl = [b for f in sorted(here.glob('ext_*.rs')) for b in blocks(f)]
    n = Counter(b['op'] for b in bl)
    bad += [f'{o}: {n[o]} blocks' for o in ops if n[o] != 1] + [f'{o}: not in the inventory' for o in n if o not in ops]
    bad += [f'name {x} used {c} times' for x, c in Counter((b['file'], b['name']) for b in bl).items() if c > 1]
    for b in bl:
        w = f"{b['file']} {b['name']}"; r = ops.get(b['op'], {})
        kinds = [k for k, _ in b['doc']]
        if kinds != sorted(kinds, key=KEYS.index): bad.append(f'{w}: comment lines out of order')
        bad += [f'{w}: no {k}' for k in KEYS[:4] if k not in kinds]
        if kinds.count('使用') == 1 and dict(b['doc'])['使用'].split(', ') != r.get('sites'): bad.append(f'{w}: 使用 differs from the inventory')
        if b['level'] != r.get('level') or b['name'] != r.get('name'): bad.append(f'{w}: level or name differs from the inventory')
        fns = Counter(m[2] for m in FN.finditer(b['body']))
        der = b['level'] == 'derived'
        bad += [f"{w}: no {b['name']}{x}" for x in ['', '_req', '_ens', '_sat'] + ['_asm', '_ok'] * der if fns[b['name'] + x] != 1]
        if not der and '注意' not in kinds: bad.append(f'{w}: contract needs 注意')
        if not der and fns[b['name'] + '_asm']: bad.append(f'{w}: contract with a transcription')
    want = Counter((f"{r['kind']} {r['file']}:{r['line']}", r['what']) for r in load('asm-classes.jsonl') if r['kind'] in ('dep_call', 'dep_use'))
    have = {x for r in inv for x in r['rows']}
    bad += [f'row not accounted for: {k} {w}' for k, w in want if k not in have]
    bad += [f'unknown row {x}' for x in have - {k for k, _ in want}]
    for r in inv:
        if r['status'] in ('dropped', 'not_asm') and not r.get('reason'): bad.append(f"{r['op']}: dropped without a reason")
    if len(sys.argv) > 1:
        src = {}
        for r in ops.values():
            last = re.sub(r'<\w+>', '', r['op']).split('::')[-1]
            for s in r['sites']:
                f, l = s.rsplit(':', 1)
                src.setdefault(f, (Path(sys.argv[1]) / f).read_text(encoding='utf8').split('\n'))
                t = '\n'.join(src[f][int(l) - 1:int(l) + 1])
                # ports and the bzImage console go through a wrapper type
                if not re.search(rf'{last}\b', t) and not ('port' in r['op'].lower() and re.search(r'\.(read|write)\(', t)) and r['crate'] != 'uart_16550':
                    bad.append(f"{r['op']}: {s} does not mention it")
    c = Counter(r['status'] for r in inv)
    print(f"{len(bl)} blocks ({sum(b['level'] == 'derived' for b in bl)} derived) for {len(ops)} operations; {dict(c)}; {sum(want.values())} rows; {len(bad)} problems")
    print('\n'.join(bad)); return bool(bad)
if __name__ == '__main__': sys.exit(main())
