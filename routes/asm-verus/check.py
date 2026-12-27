"""check.py [module...]: every site has exactly one spec block in the required form."""
import json, re, sys
from pathlib import Path
here = Path(__file__).parent
sites = {f"{r['file']}:{r['line']}": r for l in open(here.parents[1] / 'results/asm-sites.jsonl', encoding='utf8') for r in [json.loads(l)]}
FN = re.compile(r'^pub (?:open |closed |uninterp |broadcast )*(?:unsafe )?(spec |proof )?fn (\w+)', re.M)

def blocks(path):
    s = path.read_text(encoding='utf8')
    parts = re.split(r'(?m)^// @site ', s)
    for p in parts[1:]:
        head, body = p.split('\n', 1)
        m = re.fullmatch(r'(\S+) level=(\w+) name=(\w+)', head.strip())
        if not m: raise SystemExit(f'{path.name}: bad header {head!r}')
        notes = []
        for l in body.split('\n'):
            k = re.match(r'// (作用|前提|保证|注意)([^:]*): (.+)', l)
            if not k: break
            notes.append((k[1] + k[2], k[3]))
        yield dict(site=m[1], level=m[2], name=m[3], notes=notes, body=body, file=path.name)

def main():
    mods = sys.argv[1:]
    files = [here / f'{m}.rs' for m in mods] or sorted(p for p in here.glob('*.rs') if p.stem not in ('lib', 'common', 'usage'))
    bad, seen = [], {}
    for f in files:
        s = f.read_text(encoding='utf8')
        for w in (r'\bassume\s*\(', r'\badmit\s*\(', r'assume_specification', r'verifier::(truncate|exec_allows|loop_isolation|rlimit\(inf)'):
            if re.search(w, s): bad.append(f'{f.name}: uses {w}')
        for m in re.finditer(r'external_body\]\s*(?:#\[[^\]]*\]\s*)*([^\n{]*)', s):
            d = m[1]
            if 'spec fn' in d or ('proof fn' in d and 'axiom_' not in d): bad.append(f'{f.name}: external_body on {d}')
        for b in blocks(f):
            where = f"{f.name} {b['name']}"
            if b['site'] in seen: bad.append(f'{where}: duplicate site')
            seen[b['site']] = b
            if b['site'] not in sites: bad.append(f"{where}: unknown site {b['site']}")
            if b['level'] not in ('derived', 'contract'): bad.append(f'{where}: level')
            kinds = {k[:2] for k, _ in b['notes']}
            for k in ('作用', '前提', '保证'):
                if k not in kinds: bad.append(f'{where}: no {k}')
            fns = [m[2] for m in FN.finditer(b['body'])]
            need = ['_req', '_ens', '_sat'] + (['_asm', '_ok'] if b['level'] == 'derived' else [])
            for n in need:
                if not any(x.endswith(n) for x in fns): bad.append(f'{where}: no {n}')
            if b['level'] == 'contract' and '注意' not in kinds: bad.append(f'{where}: contract needs 注意')
    if not mods:
        for k in sites.keys() - seen.keys(): bad.append(f'missing {k}')
    print(f"{len(seen)} of {len(sites)} sites, {sum(b['level']=='derived' for b in seen.values())} derived, {len(bad)} problems")
    print('\n'.join(bad)); return bool(bad)
if __name__ == '__main__': sys.exit(main())
