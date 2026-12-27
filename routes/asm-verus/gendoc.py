"""gendoc.py: write docs/asm-specs/<arch>.md from the @site blocks."""
import json, re
from pathlib import Path
import check
here = Path(__file__).parent; out = here.parents[1] / 'docs/asm-specs'; out.mkdir(exist_ok=True)
names = dict(riscv='RISC-V', x86='x86-64', arm='AArch64', loongarch='LoongArch')
B = {b['site']: b for f in sorted(here.glob('*.rs')) if f.stem not in ('lib', 'common', 'usage') for b in check.blocks(f)}
def item(body, name):   # full text of a top-level item
    m = re.search(r'(?m)^pub open spec fn ' + name + r'\(.*?^}\n', body, re.S); return m[0] if m else ''
for arch, title in names.items():
    S = [r for r in check.sites.values() if r['arch'] == arch and f"{r['file']}:{r['line']}" in B]
    L = [f'# {title}：逐处规约', '', '由 `routes/asm-verus/gendoc.py` 生成，不要手工修改。中文说明后面是 Verus 中的前提和保证；',
         '转写和证明在源码里。`derived` 表示已证明转写出的指令满足契约，`contract` 表示只有契约。', '',
         '| 位置 | 名称 | 级别 |', '| --- | --- | --- |']
    for r in S:
        b = B[f"{r['file']}:{r['line']}"]; L.append(f"| `{b['site']}` | [`{b['name']}`](#{b['name'].lower()}) | {b['level']} |")
    for r in S:
        b = B[f"{r['file']}:{r['line']}"]
        src = (here / b['file']).read_text(encoding='utf8'); ln = src[:src.index('// @site ' + b['site'] + ' ')].count('\n') + 1
        L += ['', f"## {b['name']}", '', f"`{b['site']}`" + (f"，`fn {r['fn']}`" if r['fn'] else '') + (f"，`{r['include'][0]}`" if r['include'] else '')
              + f"。[源码](../../routes/asm-verus/{b['file']}#L{ln})", '']
        if not r['include']: L += ['```rust', r['text'][:1500], '```', '']
        L += [f'- **{k}**：{v}' for k, v in b['notes']]
        fns = [m for m in re.findall(r'(?m)^pub open spec fn (\w+(?:_req|_ens))\(', b['body'])]
        code = '\n'.join(item(b['body'], f) for f in fns).strip()
        L += ['', '```rust', code, '```', '']
        th = [m for m in re.findall(r'(?m)^pub proof fn (\w+)', b['body']) if not m.endswith('_sat')]
        L += ['已证明：' + '、'.join(f'`{t}`' for t in th) + '。'] if th else []
    (out / f'{arch}.md').write_text('\n'.join(L) + '\n', encoding='utf8', newline='\n'); print(arch, len(S))
