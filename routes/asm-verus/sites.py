"""sites.py <asterinas>: list every asm!/global_asm! in ostd/, macro bodies included, as JSONL."""
import json, re, sys
from pathlib import Path
root = Path(sys.argv[1]) / 'ostd'
old = {(r['file'], r['line']): r for l in open(Path(__file__).parents[2] / 'results/asm-classes.jsonl', encoding='utf8')
       for r in [json.loads(l)] if r['kind'] == 'asm'}
n = 0
for f in sorted(root.rglob('*.rs')):
    rel = f.relative_to(root).as_posix()
    if 'target/' in rel: continue
    lines = f.read_text(encoding='utf8').split('\n')
    for i, l in enumerate(lines, 1):
        code = l.split('//')[0]
        m = re.search(r'\b(global_asm|naked_asm|asm)!\s*[({]', code)
        if not m: continue
        txt = '\n'.join(lines[i-1:i+45]); s = txt[txt.index(m[0]):]
        depth = 0
        for j, c in enumerate(s):            # whole invocation, parentheses balanced
            if c in '({': depth += 1
            if c in ')}':
                depth -= 1
                if depth == 0: s = s[:j+1]; break
        inc = re.findall(r'include_str!\("([^"]+)"\)', s)
        fn = next((k[1] for q in range(i-1, max(i-60, -1), -1) if (k := re.search(r'\bfn (\w+)', lines[q]))), '') if m[1] == 'asm' else ''
        arch = next(a for a in ('x86', 'riscv', 'loongarch', 'arm') if f'/{a}/' in rel)
        o = old.get((rel, i))
        n += 1
        print(json.dumps(dict(id=f'{arch}-{n}', arch=arch, file=rel, line=i, macro=m[1], fn=fn, include=inc,
              text=s, in_catalog=o is not None, **({'class': o['class'], 'concept': o['concept']} if o else {})), ensure_ascii=False))
missing = set(old) - {(json.loads(l)['file'], json.loads(l)['line']) for l in []} if False else None
