"""Fixed random sample of kernel functions with at least one implicit or explicit panic point."""
import json, random
R = [json.loads(l) for l in open('results/kernel-inv.jsonl', encoding='utf-8')]
pts = lambda r: sum(v for v in r['panics'].values() if isinstance(v, int))
P = [r for r in R if pts(r) > 0 and not r.get('derive') and not r.get('test')]
S = random.Random(20261228).sample(P, 24)
print(len(R), 'functions,', len(P), 'with panic points; using locks/dyn/etc. in sample:', sum(r['uses'] != {} for r in S), 'in population: %.0f%%' % (100 * sum(r['uses'] != {} for r in P) / len(P)))
with open('routes/kernel-sample/sample.jsonl', 'w', encoding='utf-8', newline='\n') as f:
    for i, r in enumerate(S):
        r['n'] = i + 1; r['points'] = pts(r); f.write(json.dumps(r, ensure_ascii=False) + '\n')
        print(i + 1, r['file'], r.get('name') or r.get('fn'), r.get('line'), r['lines'], r['panics'], r['uses'])
