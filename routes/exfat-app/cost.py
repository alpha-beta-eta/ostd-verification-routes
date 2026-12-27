"""cost.py <transcript.jsonl>...: wall time and token use of an agent run (each API message counted once)."""
import json, sys
from datetime import datetime
for p in sys.argv[1:]:
    m, t = {}, []
    for l in open(p, encoding='utf-8'):
        try: r = json.loads(l)
        except ValueError: continue
        if r.get('timestamp'): t.append(datetime.fromisoformat(r['timestamp'].replace('Z', '+00:00')))
        g = r.get('message') or {}
        if g.get('usage') and g.get('id'): m[g['id']] = g['usage']
    s = lambda k: sum(u.get(k) or 0 for u in m.values())
    print(p[-28:], 'min %.1f' % ((max(t) - min(t)).total_seconds() / 60), 'calls', len(m), 'output', s('output_tokens'),
          'fresh input', s('input_tokens') + s('cache_creation_input_tokens'), 'cache read', s('cache_read_input_tokens'))
