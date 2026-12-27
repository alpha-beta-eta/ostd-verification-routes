"""vspec.py: evaluate the `spec fn`s of the .rs files on concrete values.

The test does not copy the instruction semantics by hand: it reads the spec text itself. This is a
parser and tree-walking evaluator for the part of Verus' spec language those functions use.
Anything it does not know is an error, never a guess.

Values: V(n, t) for integers (t is None for an unsuffixed literal, else 'int', 'nat', 'u8'...),
bool, str, tuple, Map, Set, Struct, Variant, or a Python callable for a spec_fn.
"""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
BITS = {f'{s}{n}': (n, s == 'i') for s in 'ui' for n in (8, 16, 32, 64, 128)}
BITS |= {'usize': (64, False), 'isize': (64, True)}

class Undefined(Exception): "the spec leaves this value unspecified (e.g. index outside the domain)"
class Unsupported(Exception): "the evaluator does not know this construct"

class V:
    __slots__ = ('n', 't')
    def __init__(s, n, t=None): s.n, s.t = n, t
    def __eq__(s, o): return isinstance(o, V) and s.n == o.n
    def __hash__(s): return hash(s.n)
    def __repr__(s): return f'{s.n:#x}' if s.n >= 0 else str(s.n)
def u64(n): return V(n & (1 << 64) - 1, 'u64')
U8 = [V(n, 'u8') for n in range(256)]              # shared, so that equal bytes are the same object
def Int(n): return V(n, 'int')

class Struct:
    def __init__(s, name, f): s.name, s.f = name, f
    def __repr__(s): return f'{s.name}{s.f}'
class Variant:
    def __init__(s, name, args=()): s.name, s.args = name, args   # args: tuple, or dict for named fields
    def __repr__(s): return f'{s.name}{s.args or ""}'
NONE = Variant('None')
def Some(x): return Variant('Some', (x,))

def key(v): return tuple(key(x) for x in v) if isinstance(v, tuple) else v.n     # an element of a set
def unkey(k): return tuple(unkey(x) for x in k) if isinstance(k, tuple) else Int(k)

class Set:
    def __init__(s, has, elems=None): s.has, s.elems = has, elems
    @staticmethod
    def of(xs): xs = frozenset(xs); return Set(lambda k: k in xs, xs)
class Map:
    """`base` is a dict or a function; `dom` a predicate; `over` holds later insertions."""
    def __init__(s, base, dom=None, over=None):
        s.base, s.over = base, over or {}
        s.indom = dom or ((lambda k: k in base) if isinstance(base, dict) else (lambda k: True))
    def has(s, k): return k in s.over or s.indom(k)
    def get(s, k):
        if k in s.over: return s.over[k]
        if not s.indom(k): raise Undefined(f'map index {k} outside the domain')
        return s.base[k] if isinstance(s.base, dict) else s.base(k)
    def insert(s, k, v): return Map(s.base, s.indom, {**s.over, k: v})
    def keys(s): return set(s.over) | (set(s.base) if isinstance(s.base, dict) else set())

# ---------------------------------------------------------------- lexer, parser
TOK = re.compile(r'''\s+|//[^\n]*|(?P<num>0x[0-9a-fA-F_]+(?:u8|u16|u32|u64|int|nat|i32|i64)?|0b[01_]+(?:u64|u32)?|\d[\d_]*(?:u8|u16|u32|u64|int|nat|i32|i64)?)
 |(?P<str>"[^"]*")|(?P<id>[A-Za-z_]\w*)|(?P<op><==>|==>|=~=|&&&|\|\|\||&&|\|\||==|!=|<=|>=|<<|>>|=>|->|::|\.\.|[-+*/%&|^!<>=.,;:(){}\[\]\#@?])''', re.X)
def lex(s):
    out, i = [], 0
    while i < len(s):
        m = TOK.match(s, i)
        if not m: raise Unsupported(f'lex: {s[i:i+30]!r}')
        if m.lastgroup: out.append((m.lastgroup, m[0]))
        i = m.end()
    return out + [('end', '')]

PREC = [['<==>'], ['==>'], ['||'], ['&&'], ['==', '=~=', '!=', '<', '>', '<=', '>='], ['|'], ['^'], ['&'], ['<<', '>>'], ['+', '-'], ['*', '/', '%']]

class P:
    def __init__(s, text): s.t, s.i = lex(text), 0
    def pk(s, k=0): return s.t[min(s.i + k, len(s.t) - 1)][1]
    def kind(s): return s.t[s.i][0]
    def nx(s): s.i += 1; return s.t[s.i - 1][1]
    def eat(s, x):
        if s.pk() == x and s.kind() != 'str': s.i += 1; return True
        return False
    def want(s, x):
        if not s.eat(x): raise Unsupported(f'expected {x!r} at {" ".join(t for _, t in s.t[max(0, s.i-8):s.i+8])!r}')
    def ty(s, stop):
        """Skip a type; return its text."""
        d, out = 0, []
        while not (d == 0 and s.pk() in stop):
            x = s.nx(); out.append(x)
            if x in '<([': d += 1
            if x in '>)]': d -= 1
            if x == '>>': d -= 2
            if x == '' : raise Unsupported('type')
        return ''.join(out)
    def attrs(s):
        while s.pk() == '#':
            s.nx(); s.eat('!'); s.want('['); d = 1
            while d: x = s.nx(); d += (x == '[') - (x == ']')
    def fn(s):
        while s.nx() != 'fn': pass
        name, ps = s.nx(), []
        if s.eat('<'): s.ty(['>']); s.want('>')
        s.want('(')
        while not s.eat(')'):
            ps.append(s.nx()); s.want(':'); s.ty([',', ')']); s.eat(',')
        s.want('->'); s.ty(['{', 'decreases', 'recommends', ';'])
        while s.pk() not in '{;': s.nx()
        return name, ps, (s.block() if s.pk() == '{' else None)
    def block(s):
        s.want('{'); lets = []
        while True:
            s.attrs()
            if s.eat('let'):
                p = s.pat()
                if s.eat(':'): s.ty(['='])
                s.want('='); e = s.expr(); s.want(';'); lets.append((p, e))
            else: break
        e = s.expr(); s.want('}')
        return ('let', lets, e) if lets else e
    def pat(s):
        if s.eat('('):
            ps = []
            while not s.eat(')'): ps.append(s.pat()); s.eat(',')
            return ('ptuple', ps)
        if s.kind() == 'num': return ('plit', num(s.nx()))
        if s.pk() in ('true', 'false'): return ('plit', s.nx() == 'true')
        n = s.nx()
        while s.eat('::'): n = s.nx()
        if s.eat('('):
            ps = []
            while not s.eat(')'): ps.append(s.pat()); s.eat(',')
            return ('pvar', n, ps)
        if s.eat('{'):
            fs = []
            while not s.eat('}'):
                if s.eat('..'): continue
                f = s.nx(); fs.append((f, s.pat() if s.eat(':') else ('pid', f))); s.eat(',')
            return ('prec', n, fs)
        return ('pvar', n, []) if n[0].isupper() else ('pid', n)
    def expr(s, st=True):
        s.attrs()
        for op, tag in (('&&&', 'and'), ('|||', 'or')):
            if s.pk() == op:
                es = []
                while s.eat(op): es.append(s.expr(st))
                return (tag, es)
        return s.bin(0, st)
    def bin(s, l, st):
        if l == len(PREC): return s.cast(st)
        if PREC[l] == ['==>']:                       # right associative
            a = s.bin(l + 1, st)
            return ('bin', '==>', a, s.bin(l, st)) if s.eat('==>') else a
        a = s.bin(l + 1, st)
        while s.pk() in PREC[l] and s.kind() == 'op' or (PREC[l][0] == '==' and s.pk() in ('is', 'matches')):
            op = s.nx()
            if op == 'is':
                n = s.nx()
                while s.eat('::'): n = s.nx()
                a = ('is', a, n)
            elif op == 'matches': a = ('matches', a, s.pat())
            else:
                b = s.bin(l + 1, st)
                # chained comparison a <= i < b
                if PREC[l][0] == '==' and op in ('<', '<=', '>', '>=') and a[0] == 'cmpchain': a = ('cmpchain', a[1] + [(op, b)])
                elif PREC[l][0] == '==' and op in ('<', '<=', '>', '>='): a = ('cmpchain', [(None, a), (op, b)])
                else: a = ('bin', op, a, b)
        return a
    def cast(s, st):
        a = s.un(st)
        while s.eat('as'):
            a = ('as', a, s.nx())
        return a
    def un(s, st):
        s.attrs()
        if s.eat('!'): return ('not', s.un(st))
        if s.eat('-'): return ('neg', s.un(st))
        if s.eat('*') or s.eat('&'): return s.un(st)
        return s.post(s.atom(st), st)
    def args(s, close):
        out = []
        while not s.eat(close): out.append(s.expr()); s.eat(',')
        return out
    def post(s, a, st):
        while True:
            if s.pk() == '.' :
                s.nx(); f = s.nx()
                if s.pk() == '::': s.nx(); s.want('<'); s.ty(['>']); s.want('>')
                a = ('meth', a, f, s.args(')')) if s.eat('(') else ('fld', a, f)
            elif s.eat('['): e = s.expr(); s.want(']'); a = ('idx', a, e)
            elif s.eat('('): a = ('call', a, s.args(')'))
            elif s.eat('@'): pass
            else: return a
    def atom(s, st):
        k = s.kind()
        if k == 'num': return ('num', num(s.nx()))
        if k == 'str': return ('str', s.nx()[1:-1])
        if s.eat('('):
            es, tup = [], False
            while not s.eat(')'):
                es.append(s.expr()); tup |= s.eat(',')
            return ('tuple', es) if tup or not es else es[0]
        if s.pk() == '{': return s.block()
        if s.eat('|'):                                # closure
            ps = []
            while not s.eat('|'):
                ps.append(s.nx())
                if s.eat(':'): s.ty([',', '|'])
                s.eat(',')
            return ('lam', ps, s.expr(st))
        if s.eat('||'): return ('lam', [], s.expr(st))
        if k != 'id': raise Unsupported(f'atom {s.pk()!r}')
        x = s.nx()
        if x in ('true', 'false'): return ('bool', x == 'true')
        if x in ('forall', 'exists', 'choose'):
            s.want('|'); ps = []
            while not s.eat('|'):
                ps.append(s.nx())
                if s.eat(':'): s.ty([',', '|'])
                s.eat(',')
            s.attrs(); return (x, ps, s.expr(st))
        if x == 'if':
            c = s.expr(False); a = s.block(); s.want('else')
            return ('if', c, a, s.atom(st) if s.pk() == 'if' else s.block())
        if x == 'match':
            e = s.expr(False); s.want('{'); arms = []
            while not s.eat('}'):
                p = s.pat(); s.want('=>'); arms.append((p, s.expr())); s.eat(',')
            return ('match', e, arms)
        if x in ('iset', 'seq', 'imap') and s.pk() == '!':
            s.nx(); s.want('['); return (x, s.args(']'))
        path = [x]
        while s.eat('::'):
            if s.eat('<'): s.ty(['>']); s.want('>')
            else: path.append(s.nx())
        n = '::'.join(path)
        if s.pk() == '{' and st and x[0].isupper():
            s.nx(); fs, base = [], None
            while not s.eat('}'):
                if s.eat('..'): base = s.expr()
                else:
                    f = s.nx(); fs.append((f, s.expr() if s.eat(':') else ('id', f)))
                s.eat(',')
            return ('struct', path[-1], fs, base)
        return ('id', n)

def num(x):
    m = re.fullmatch(r'(0x[0-9a-fA-F_]+?|0b[01_]+?|\d[\d_]*?)_*(u8|u16|u32|u64|int|nat|i32|i64)?', x)
    return V(int(m[1].replace('_', ''), 0), m[2])

# ---------------------------------------------------------------- evaluator
def wrap(n, t):
    b, sg = BITS[t]; n &= (1 << b) - 1
    return n - (1 << b) if sg and n >> (b - 1) else n

class Module:
    """The spec functions and constants of `name`.rs and what it imports from the crate."""
    def __init__(s, *names, override=None, universe=(), text=None):
        s.src, s.ast, s.consts, s.clipped = {}, {}, {}, []
        s.over, s.universe = override or {}, list(universe)
        s.diff = []                     # where the last failing `==` on states differed
        s.used, s.twice = set(), set()
        s.ghost = set()                 # fields no machine has; `==` on states skips them
        s.witness = {}                  # name of a bound variable -> how to find the value an `exists` asks for
        for n in names: s.load((text or {}).get(n) or (HERE / f'{n}.rs').read_text(encoding='utf8'))
    def load(s, text):
        L = text.split('\n'); i = 0
        while i < len(L):
            m = re.match(r'(?:pub )?(?:open |closed |uninterp )?spec (fn|const) (\w+)', L[i])
            if m:
                j = i
                while not (L[j].startswith('}') or re.search(r';\s*(//.*)?$', L[j]) and (m[1] == 'const' or 'uninterp' in L[i])): j += 1
                d = (m[1], '\n'.join(L[i:j + 1]))
                if s.src.get(m[2], d) != d: s.twice.add(m[2])     # two modules define it differently
                s.src[m[2]] = d; i = j
            i += 1
    def const(s, n):
        if n not in s.consts:
            p = P(s.src[n][1])
            while p.nx() != '=': pass
            t = re.search(r':\s*(\w+)', s.src[n][1])[1]
            v = s.ev(p.expr(), {})
            s.consts[n] = V(v.n, t) if isinstance(v, V) else v
        return s.consts[n]
    def call(s, n, args):
        s.used.add(n)
        if n in s.over: return s.over[n](*args)
        if n not in s.src or n in s.twice: raise Unsupported(f'function {n}')
        if n not in s.ast: s.ast[n] = P(s.src[n][1]).fn()
        _, ps, body = s.ast[n]
        if body is None: raise Unsupported(f'uninterpreted {n}')
        if len(ps) != len(args): raise Unsupported(f'{n}: {len(args)} arguments, expects {len(ps)}')
        return s.ev(body, dict(zip(ps, args)))
    def run(s, text, env):
        """Evaluate a spec expression given as text, with `env` for its free variables."""
        s.diff, s.clipped = [], []
        p = P(text); e = p.expr()
        if p.kind() != 'end': raise Unsupported(f'trailing {p.pk()!r}')
        return s.ev(e, dict(env))
    # -- equality of states, reporting every difference
    def eq(s, a, b, at=''):
        if a is b: return True                       # the same ghost value, carried along
        if isinstance(a, V) and isinstance(b, V):
            if a.n != b.n: s.diff.append((at, a, b)); return False
            return True
        if isinstance(a, Struct) and isinstance(b, Struct):
            if a.f.keys() != b.f.keys(): raise Unsupported(f'fields {a.f.keys()} {b.f.keys()}')
            return all([s.eq(a.f[k], b.f[k], f'{at}.{k}') for k in a.f if k not in s.ghost])
        if isinstance(a, Map) and isinstance(b, Map):
            # only keys the harness captured (concrete dicts) or the spec wrote are comparable
            if isinstance(a.base, dict) and isinstance(b.base, dict):
                g = lambda m, k: m.over.get(k) or m.base.get(k)
                ks = [k for k in a.keys() | b.keys() if g(a, k) is not g(b, k)]
            else: ks = a.keys() | b.keys()
            return all([s.eq1(a, b, k, at) for k in sorted(ks)])
        if isinstance(a, Set) and isinstance(b, Set):
            if a.elems is None or b.elems is None:
                r = all(a.has(k) == b.has(k) for k in s.universe)
            else: r = a.elems == b.elems
            if not r: s.diff.append((at, a, b))
            return r
        if isinstance(a, Variant) and isinstance(b, Variant): return a.name == b.name and s.eq(a.args, b.args, at)
        if isinstance(a, dict): return a.keys() == b.keys() and all(s.eq(a[k], b[k], at) for k in a)
        if isinstance(a, tuple): return len(a) == len(b) and all([s.eq(x, y, f'{at}[{i}]') for i, (x, y) in enumerate(zip(a, b))])
        if type(a) is type(b) and isinstance(a, (bool, str)): return a == b
        raise Unsupported(f'== on {type(a).__name__}, {type(b).__name__}')
    def eq1(s, a, b, k, at):
        if a.has(k) != b.has(k): s.diff.append((f'{at}[{k:#x}]', a.has(k), b.has(k))); return False
        return not a.has(k) or s.eq(a.get(k), b.get(k), f'{at}[{k:#x}]')
    def bind(s, p, v, env):
        t = p[0]
        if t == 'pid':
            if p[1] != '_': env[p[1]] = v
            return True
        if t == 'ptuple': return all([s.bind(q, w, env) for q, w in zip(p[1], v)])
        if t == 'plit': return p[1] == v
        if v.name.split('::')[-1] != p[1]: return False
        if t == 'pvar': return all([s.bind(q, w, env) for q, w in zip(p[2], v.args)])
        return all([s.bind(q, v.args[f], env) for f, q in p[2]])
    def ev(s, e, env):
        t = e[0]
        if t in ('num', 'bool', 'str'): return e[1]
        if t == 'id':
            n = e[1]
            if n in env: return env[n]
            if n in s.src and s.src[n][0] == 'const': return s.const(n)
            if n == 'None': return NONE
            m = re.fullmatch(r'([iu]\d+)::(MAX|MIN)', n)
            if m:
                b, sg = BITS[m[1]]
                return V((1 << (b - sg)) - 1 if m[2] == 'MAX' else -(1 << (b - 1)) if sg else 0, m[1])
            if '::' in n: return Variant(n.split('::')[-1])
            raise Unsupported(f'name {n}')
        if t == 'let':
            env = dict(env)
            for p, x in e[1]:
                if not s.bind(p, s.ev(x, env), env): raise Unsupported('let pattern')
            return s.ev(e[2], env)
        if t == 'if': return s.ev(e[2] if s.ev(e[1], env) else e[3], env)
        if t == 'and': return s.conj(e[1], env)
        if t == 'or': return any(s.ev(x, env) for x in e[1])
        if t == 'match':
            v = s.ev(e[1], env)
            for p, x in e[2]:
                en = dict(env)
                if s.bind(p, v, en): return s.ev(x, en)
            raise Unsupported('no arm matches')
        if t == 'matches': return s.bind(e[2], s.ev(e[1], env), env)
        if t == 'is': return s.ev(e[1], env).name.split('::')[-1] == e[2]
        if t == 'tuple': return tuple(s.ev(x, env) for x in e[1])
        if t == 'seq': return tuple(s.ev(x, env) for x in e[1])
        if t == 'iset': return Set.of(key(s.ev(x, env)) for x in e[1])
        if t == 'lam':
            ps, b = e[1], e[2]
            return lambda *a: s.ev(b, {**env, **dict(zip(ps, a))})
        if t in ('forall', 'exists'):
            if t == 'exists' and len(e[1]) == 1 and e[1][0] in s.witness:
                return s.ev(e[2], {**env, e[1][0]: s.witness[e[1][0]](env)})
            # over the finite universe the harness declares: a bounded check, not a proof
            def go(ps, en):
                if not ps: return s.ev(e[2], en)
                def one(k):
                    try: return go(ps[1:], {**en, ps[0]: Int(k)})
                    except Undefined: return t == 'forall'   # an index the harness did not capture
                it = (one(k) for k in s.universe)
                return all(it) if t == 'forall' else any(it)
            return go(e[1], env)
        if t == 'cmpchain':
            v = [s.ev(x, env) for _, x in e[1]]
            f = {'<': lambda a, b: a < b, '<=': lambda a, b: a <= b, '>': lambda a, b: a > b, '>=': lambda a, b: a >= b}
            return all(f[e[1][i][0]](v[i - 1].n, v[i].n) for i in range(1, len(v)))
        if t == 'struct':
            f = {k: s.ev(x, env) for k, x in e[2]}
            if e[3] is None: return Struct(e[1], f)
            b = s.ev(e[3], env)
            if f.keys() - b.f.keys(): raise Unsupported(f'unknown fields {f.keys() - b.f.keys()}')
            return Struct(b.name, {**b.f, **f})
        if t == 'fld':
            a = s.ev(e[1], env)
            if isinstance(a, tuple): return a[int(e[2])]
            return a.f[e[2]] if isinstance(a, Struct) else a.args[e[2]]
        if t == 'idx':
            a, k = s.ev(e[1], env), s.ev(e[2], env).n
            if isinstance(a, tuple):
                if not 0 <= k < len(a): raise Undefined(f'seq index {k}')
                return a[k]
            return a.get(k)
        if t == 'not':
            a = s.ev(e[1], env)
            if isinstance(a, bool): return not a
            return V(~a.n, None) if a.t is None else V(wrap(~a.n, a.t), a.t)
        if t == 'neg': return V(-s.ev(e[1], env).n, 'int')
        if t == 'as': return s.cast(s.ev(e[1], env), e[2])
        if t == 'bin': return s.binop(e, env)
        if t == 'call':
            args = [s.ev(x, env) for x in e[2]]
            if e[1][0] != 'id': return s.ev(e[1], env)(*args)
            n = e[1][1]
            if n in env: return env[n](*args)
            if n == 'Some': return Some(*args)
            if n in ('IMap::total', 'ISet::new', 'IMap::new', 'IMap::empty', 'ISet::empty', 'Seq::empty', 'Seq::new'):
                if n == 'IMap::total': return Map(lambda k, f=args[0]: f(Int(k)))
                if n == 'IMap::new': return Map(lambda k, f=args[1]: f(Int(k)), lambda k, d=args[0]: d(Int(k)))
                if n == 'ISet::new': return Set(lambda k, f=args[0]: f(unkey(k)))
                if n == 'IMap::empty': return Map({})
                if n == 'ISet::empty': return Set.of(())
                if n == 'Seq::empty': return ()
                return tuple(args[1](Int(i)) for i in range(args[0].n))
            if '::' in n: return Variant(n.split('::')[-1], tuple(args))
            return s.call(n, args)
        if t == 'meth': return s.meth(s.ev(e[1], env), e[2], [s.ev(x, env) for x in e[3]])
        raise Unsupported(t)
    def conj(s, es, env):
        """Evaluate every conjunct, so that all differences are reported."""
        ok = True
        for x in es:
            try: ok = bool(s.ev(x, env)) and ok
            except Undefined:
                if ok: raise
        return ok
    def cast(s, a, t):
        if t in ('int', 'nat'):
            if t == 'nat' and a.n < 0: s.clipped.append((a.n, a.t, t)); raise Undefined('negative nat')
            return V(a.n, t)
        n = wrap(a.n, t)
        # Verus fixes `int as u64` only when the value fits; between machine types it truncates
        if n != a.n and a.t in (None, 'int', 'nat'): s.clipped.append((a.n, a.t, t))
        return U8[n] if t == 'u8' else V(n, t)
    def binop(s, e, env):
        op = e[1]
        if op == '&&': return bool(s.ev(e[2], env)) and bool(s.ev(e[3], env))
        if op == '||': return bool(s.ev(e[2], env)) or bool(s.ev(e[3], env))
        if op == '==>': return not s.ev(e[2], env) or bool(s.ev(e[3], env))
        a, b = s.ev(e[2], env), s.ev(e[3], env)
        if op in ('==', '=~=', '<==>'): return s.eq(a, b)
        if op == '!=': d = s.diff[:]; r = not s.eq(a, b); s.diff = d; return r
        if isinstance(a, bool): return {'&': a & b, '|': a | b}[op]
        if op == '+' and isinstance(a, tuple): return a + b
        if op in '+-*/%':
            t = None if a.t is None and b.t is None else 'int'
            if op in '/%' and b.n <= 0: raise Unsupported('division by a non-positive number')
            return V({'+': lambda: a.n + b.n, '-': lambda: a.n - b.n, '*': lambda: a.n * b.n, '/': lambda: a.n // b.n, '%': lambda: a.n % b.n}[op](), t)
        if op in ('<<', '>>'):
            if a.t in BITS and not 0 <= b.n < BITS[a.t][0]: raise Undefined('shift by the width or more')
            if a.t is None: return V(a.n << b.n if op == '<<' else a.n >> b.n)
            return V(wrap(a.n << b.n, a.t) if op == '<<' else a.n >> b.n, a.t)
        t = a.t or b.t
        if t in ('int', 'nat') or (a.t and b.t and a.t != b.t): raise Unsupported(f'{a.t} {op} {b.t}')
        n = {'&': a.n & b.n, '|': a.n | b.n, '^': a.n ^ b.n}[op]
        return V(n if t is None else wrap(n, t), t)
    def meth(s, a, f, r):
        if isinstance(a, Map):
            if f == 'insert': return a.insert(r[0].n, r[1])
            if f == 'dom': return Set(a.has, a.keys() if isinstance(a.base, dict) else None)
            if f == 'contains_key': return a.has(r[0].n)
        if isinstance(a, Set):
            if f in ('contains', 'insert', 'remove'): e = key(r[0])
            if f == 'contains': return a.has(e)
            if f == 'insert': return Set(lambda k: k == e or a.has(k), None if a.elems is None else a.elems | {e})
            if f == 'remove': return Set(lambda k: k != e and a.has(k), None if a.elems is None else a.elems - {e})
            if f == 'difference': return Set(lambda k: a.has(k) and not r[0].has(k), None if a.elems is None else {k for k in a.elems if not r[0].has(k)})
            if f == 'subset_of': return all(r[0].has(k) for k in (a.elems if a.elems is not None else s.universe) if a.has(k))
        if isinstance(a, tuple):
            if f == 'len': return V(len(a), 'nat')
            if f == 'last': return a[-1]
            if f == 'drop_last': return a[:-1]
            if f == 'drop_first': return a[1:]
            if f == 'push': return a + (r[0],)
            if f == 'map_values': return tuple(r[0](x) for x in a)
        raise Unsupported(f'.{f} on {type(a).__name__}')
