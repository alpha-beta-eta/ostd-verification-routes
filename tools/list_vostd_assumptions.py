#!/usr/bin/env python3
"""List every unproved assumption in a vostd checkout as JSON.

Usage: list_vostd_assumptions.py <vostd checkout> <out.json>

The scanner lexes Rust (comments, strings, char literals, nested block
comments), so text inside comments and strings never counts. Each entry gives
the kind, location, enclosing or annotated item, its signature and its body.
"""
import json, re, subprocess, sys

TOK = re.compile(r'''(?P<c>//[^\n]*|/\*)|(?P<s>b?r(?P<h>\#*)".*?"(?P=h)|b?"(?:\\.|[^"\\])*")
|(?P<ch>b?'(?:\\(?:x..|u\{[^}]*\}|.)|[^\\'\n])')|(?P<w>[A-Za-z_][A-Za-z0-9_]*|'[A-Za-z_]\w*|\d\w*)|(?P<p>[^\s])''', re.S | re.X)
OPEN = {'(': ')', '[': ']', '{': '}'}

def lex(s):
    i, out = 0, []
    while m := TOK.search(s, i):
        i = m.end()
        if m['c'] == '/*':
            d = 1
            while d:
                n = re.compile(r'/\*|\*/').search(s, i)
                d += 1 if n[0] == '/*' else -1
                i = n.end()
        elif m['s'] or m['ch']: out.append(('""', m.start(), i))
        elif not m['c']: out.append((m[0], m.start(), i))
    return out

def scan(path, s):
    t = lex(s); w = [x[0] for x in t]; n = len(t)
    match, st = {}, []
    for i, x in enumerate(w):
        if x in OPEN: st.append(i)
        elif x in (')', ']', '}'):
            assert st and OPEN[w[st[-1]]] == x, (path, s.count('\n', 0, t[i][1]) + 1)
            match[st.pop()] = i
    assert not st, path
    back = {b: a for a, b in match.items()}
    line = lambda i: s.count('\n', 0, t[i][1]) + 1
    text = lambda a, b: ' '.join(s[t[a][1]:t[b][2]].split())
    def item(i):
        """Item after the attributes at i: (keyword, name, end of header, body)."""
        while w[i] == '#': i = match[i + 1 if w[i + 1] == '[' else i + 2] + 1
        a, j, kw = i, i, None
        while j < n:
            if kw is None and w[j] in ('fn', 'struct', 'enum', 'impl', 'trait', 'mod', 'type', 'const', 'static', 'union') \
               and not (w[j] == 'const' and w[j + 1] in ('fn', 'unsafe', 'exec', 'proof')): kw = j
            if w[j] == ';': return a, kw, j, None
            if w[j] == '{' and kw is not None:
                # In a spec clause a brace is the body only if no clause continues after it.
                e = match[j]
                more = e + 1 < n and w[e + 1] in (',', '&', '|', '=', '.', ')', '>', '<', 'else', '+', '-', '{')
                if w[kw] == 'fn' and (more or w[j - 1] in ('=', '|') or w[j - 2:j] == ['=', '>']):
                    j = e + 1; continue
                return a, kw, j - 1, j
            j = match[j] + 1 if w[j] in ('(', '[') else j + 1
        raise AssertionError((path, line(i)))
    fns = []
    for i, x in enumerate(w):
        if x == 'fn' and i + 1 < n and re.match(r'[A-Za-z_]', w[i + 1]):
            try: a, kw, h, b = item(i)
            except (AssertionError, KeyError, IndexError): skipped.append((path, line(i), w[i + 1])); continue
            fns.append((i, w[i + 1], h, b, match[b] if b else h))
    impls = []
    for i, x in enumerate(w):
        if x == 'impl' and (i == 0 or w[i - 1] in ('}', ';', ']', '{', 'unsafe', 'broadcast')):
            a, kw, h, b = item(i)
            if b: impls.append((b, match[b], text(i, h)))
    owner = lambda i: next((x[2] for x in reversed(impls) if x[0] < i < x[1]), None)
    out = []
    def attrs(i, a):
        """All attributes of the item whose attribute starts at i and header at a."""
        while i and w[i - 1] == ']' and w[back[i - 1] - 1] == '#': i = back[i - 1] - 1
        return text(i, a - 1) if a > i else None
    def add(kind, i, a, h, b, name):
        out.append({'kind': kind, 'file': path, 'line': line(i), 'name': name, 'in': owner(i),
                    'attributes': attrs(i, a), 'signature': text(a, h), 'body': text(b, match[b]) if b else None})
    for i, x in enumerate(w):
        if x == '#' and w[i + 1] in ('[', '!'):
            o = i + 1 if w[i + 1] == '[' else i + 2
            at = w[o + 1:match[o]]
            for k in ('external_body', 'external', 'external_type_specification', 'external_trait_specification',
                      'exec_allows_no_decreases_clause', 'trusted'):
                if k in at and at[0] in ('verifier', 'verus_verify', 'verus_spec', 'cfg_attr', 'verus'):
                    if w[i + 1] == '!': add(k + ' (inner)', i, i, match[o], None, None); continue
                    a, kw, h, b = item(i)
                    add(k, i, a, h, b, w[kw + 1] if kw else None)
        elif x in ('assume', 'admit') and w[i + 1] == '(' and w[i - 1] not in ('fn', '.', ':'):
            f = [g for g in fns if g[3] and g[3] < i < g[4]]
            out.append({'kind': x, 'file': path, 'line': line(i), 'name': f[-1][1] if f else None, 'in': owner(i),
                        'signature': None, 'body': text(i, match[i + 1])})
        elif x == 'assume_specification':
            a, kw, h, b = item_spec(w, match, i, n)
            out.append({'kind': x, 'file': path, 'line': line(i), 'name': text(a, b), 'in': None,
                        'signature': text(i, h), 'body': None})
        elif x == 'axiom' and w[i + 1] == 'fn':
            j = i
            while w[j] != ';': j = match[j] + 1 if w[j] in OPEN else j + 1
            out.append({'kind': 'axiom', 'file': path, 'line': line(i), 'name': w[i + 2], 'in': owner(i),
                        'signature': text(i, j), 'body': None})
        elif x == 'uninterp' and w[i + 1] in ('spec', 'pub'):
            j = i
            while w[j] != ';': j = match[j] + 1 if w[j] in OPEN else j + 1
            k = w.index('fn', i)
            out.append({'kind': x, 'file': path, 'line': line(i), 'name': w[k + 1], 'in': owner(i),
                        'signature': text(i, j), 'body': None})
    return out

def item_spec(w, match, i, n):
    j = i + 1
    while w[j] != '[': j += 1
    e = match[j]; h = e
    while w[h] != ';': h = match[h] + 1 if w[h] in OPEN else h + 1
    return j + 1, None, h, e - 1

skipped = []  # `fn` tokens that are not items, e.g. in macro patterns
root, dst = sys.argv[1:]
files = subprocess.run(['git', '-C', root, 'ls-files', '*.rs'], capture_output=True, text=True, check=True).stdout.split()
res = []
for f in files:
    s = open(f'{root}/{f}', encoding='utf8').read()
    if not re.search(r'external|assume|admit|axiom|uninterp|no_decreases|trusted', s): continue
    try: res += scan(f, s)
    except AssertionError as e: sys.exit(f'cannot parse {f}: {e}')
with open(dst, 'w', encoding='utf8', newline='\n') as o: json.dump(res, o, indent=1, ensure_ascii=False); o.write('\n')
for x in skipped: print('not an item:', *x, file=sys.stderr)
