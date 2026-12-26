# Count instructions per crate in an ELF: reads `llvm-objdump -d -C` on stdin.
import sys, re, json, collections
cnt = collections.Counter(); cur = None
hdr = re.compile(r'^[0-9a-f]+ <(.*)>:$')
ins = re.compile(r'^\s*[0-9a-f]+:\s+\t')
def crate(sym):
    s = sym.lstrip('<').replace('_<', '').replace('<', '')
    s = re.sub(r'^(impl |dyn )', '', s)
    m = re.match(r'([A-Za-z_][A-Za-z0-9_]*)::', s)
    return m.group(1) if m else '(asm/other:' + sym[:20] + ')' if not m else None
for line in sys.stdin:
    m = hdr.match(line)
    if m:
        if not m.group(1).startswith('.L'): cur = crate(m.group(1))
        continue
    if ins.match(line): cnt[cur] += 1
tot = sum(cnt.values())
top = cnt.most_common(25)
print(json.dumps({"total": tot, "by_crate": top}))
