"""tmpl.py [files..]: repeated term patterns (with up to 2 operands) in the syntax trees of td/*.json.gz: what notations could save"""
import bisect, collections, glob, gzip, itertools, json, os, sys, time
import golf
LT = {'Lean.Parser.Term.' + x for x in 'app proj paren typeAscription anonymousCtor fun tuple hole explicit dotIdent type sort prop forall arrow depArrow show let byTactic pipeProj subst structInst cdot syntheticHole match have suffices if inaccessible'.split()}
def isterm(k): return k in LT or k in ('ident', 'num', 'str', 'scientific') or k.startswith('term') or k.startswith('«term') or '.«term' in k or '.term' in k or k in ('BigOperators.bigsum', 'BigOperators.bigprod', 'Set.image2') or k.startswith('Mathlib.Meta.setBuilder') or k.startswith('Lean.«term')
class N:
    __slots__ = ('k', 'b', 'e', 'c', 'i', 'j', 'v', 'p', 'cls')
def build(t, raw2ch, starts, parent):
    if t is None: return None
    n = N(); n.k = t[0] or 'atom'; n.b = raw2ch[t[1]]; n.e = raw2ch[t[2]]; n.p = parent; n.cls = None
    n.i = bisect.bisect_left(starts, n.b); n.j = bisect.bisect_left(starts, n.e); n.c = []; n.v = None
    if t[0] in ('', 'ident'): n.v = t[3]; return n
    if t[0] == 'choice': t = t[:4]                     # several readings: the first
    for x in t[3:]:
        y = build(x, raw2ch, starts, n)
        if y is not None and y.j > y.i: n.c.append(y)
    return n
def root(s):
    if s.startswith('«'): return s[:s.index('»') + 1]
    return s.split('.')[0]
ATOMIC = set()
def load(p):
    D = json.load(gzip.open(p, 'rt', encoding='utf-8')); out = []; scopes = [{'id': 0, 'v': {}}]; sid = 0
    for d in D:
        text = d['text']; ts = golf.ltoks(text)
        if not ts: out.append(None); continue
        raw2ch = {}; k = 0
        for q, ch in enumerate(text): raw2ch[k] = q; k += len(ch.encode('utf-8'))
        raw2ch[k] = len(text); starts = [x[0] for x in ts]
        for q in range(k + 1):
            if q not in raw2ch: raw2ch[q] = raw2ch[q - 1]
        w = [x[3] for x in ts]; T = build(d['tree'], raw2ch, starts, None) if d['tree'] else None
        # scopes: sections and their variables
        if w[0] in ('section', 'namespace') or w[:2] == ['noncomputable', 'section'] : sid += 1; scopes.append({'id': sid, 'v': {}})
        elif w[0] == 'end' and len(scopes) > 1: scopes.pop()
        elif w[0] == 'variable':
            q = 1
            while q < len(w):
                if w[q] in golf.OPEN:
                    dd = 1; r = q + 1; names = []; typed = False
                    while r < len(w) and dd:
                        dd += (w[r] in golf.OPEN) - (w[r] in golf.CLOSE)
                        if dd == 1 and w[r] == ':': typed = True
                        if dd == 1 and not typed and w[r] not in golf.CLOSE: names.append(w[r])
                        r += 1
                    if w[q] == '[' and not typed: names = []
                    for x in names:
                        if typed or not any(x in s['v'] for s in scopes): scopes[-1]['v'][x] = scopes[-1]['id']
                    q = r
                else:
                    if not any(w[q] in s['v'] for s in scopes): scopes[-1]['v'][w[q]] = scopes[-1]['id']
                    q += 1
        V = {}
        for s in scopes: V.update(s['v'])
        depth = {s['id']: x for x, s in enumerate(scopes)}
        loc = set(); binder = set()
        for x, y, c, hd, pr, bi in d.get('idents') or []:
            nm = text[raw2ch[x]:raw2ch[y]]
            if bi: binder.add(nm)
            elif not c: loc.add(nm)
        out.append({'d': d, 'ts': ts, 'T': T, 'V': V, 'depth': depth, 'binder': binder, 'loc': loc, 'w': w})
    return out
def classify(c, n):
    """'c' constant, ('s', scope) section variable, 'l' local"""
    if n.cls is None:
        r = root(n.v)
        if r in c['binder']: n.cls = 'l'
        elif r in c['V']: n.cls = ('s', c['V'][r])
        elif r in c['loc']: n.cls = 'l'
        else: n.cls = 'c'
    return n.cls
MAXH = int(os.environ.get('MAXH', '2')); LIM = 40
def variants(c, n, top, memo):
    """[(tokens with None for an operand, operands, scope)]"""
    key = (id(n), top)
    if key in memo: return memo[key]
    out = []
    if not top and isterm(n.k): out.append(((None,), (n,), 0))
    if n.k == 'ident':
        x = classify(c, n)
        if x == 'c': out.append(((n.v if False else c['w'][n.i],), (), 0))
        elif x != 'l': out.append(((c['w'][n.i],), (), x[1]))
    elif n.k == 'atom' or not n.c: out.append((tuple(c['w'][n.i:n.j]), (), 0))
    elif n.k == 'Lean.Parser.Term.byTactic': pass
    else: out += product(c, n.c, n.i, n.j, memo)
    memo[key] = out
    return out
def deeper(c, a, b): return a if c['depth'].get(a, 0) >= c['depth'].get(b, 0) else b
def product(c, ch, i, j, memo):
    cur = [((), (), 0)]; at = i
    for x in ch:
        if x.i != at: return []                      # tokens that belong to no child
        at = x.j; vs = variants(c, x, False, memo)
        if not vs: return []
        nx = []
        for a in cur:
            for b in vs:
                if len(a[1]) + len(b[1]) <= MAXH: nx.append((a[0] + b[0], a[1] + b[1], deeper(c, a[2], b[2])))
        nx.sort(key=lambda z: len(z[1])); cur = nx[:LIM]
        if not cur: return []
    if at != j: return []
    return cur
def cost(c, i, j): return sum(x[2] for x in c['ts'][i:j])
def spots(c):
    """(node, children, i, j, kind of use) of all terms"""
    st = [c['T']] if c['T'] else []
    while st:
        n = st.pop(); st += n.c
        if n.j - n.i < 2 or not isterm(n.k): continue
        if n.k in ('Lean.Parser.Term.paren', 'Lean.Parser.Term.byTactic', 'Lean.Parser.Term.hole'): continue
        yield n, n.c, n.i, n.j, 'whole'
        if n.k == 'Lean.Parser.Term.app' and len(n.c) == 2 and n.c[1].k == 'null':
            f, a = n.c
            for q in range(1, len(a.c)): yield n, [f] + a.c[:q], n.i, a.c[q - 1].j, 'prefix'
if __name__ == '__main__':
    t0 = time.time(); F = {}
    for p in sorted(glob.glob('td/*.gz')):
        f = os.path.basename(p)[:-8]
        if len(sys.argv) > 1 and f not in sys.argv[1:]: continue
        F[f] = load(p)
    print('loaded', len(F), round(time.time() - t0)); 
    for cs in F.values():
        for c in cs:
            if c and c['T']:
                st = [c['T']]
                while st:
                    n = st.pop(); st += n.c
                    if n.k == 'Lean.Parser.Term.app' and len(n.c) == 2 and n.c[1].k == 'null':
                        for a in n.c[1].c: ATOMIC.add(a.k)
    ATOMIC.discard('Lean.Parser.Term.fun'); ATOMIC.discard('Lean.Parser.Term.ellipsis')
    G = collections.defaultdict(lambda: [0, 0, set()]); Lc = collections.defaultdict(lambda: [0, 0, None])
    for f, cs in F.items():
        for ci, c in enumerate(cs):
            if not c or not c['T']: continue
            if c['w'][0] in ('local', 'notation'): continue
            memo = {}
            for n, ch, i, j, kind in spots(c):
                full = cost(c, i, j)
                if full < 3: continue
                par = 2 if kind == 'whole' and n.p is not None and n.p.k == 'Lean.Parser.Term.paren' else 0
                for toks, holes, sc in (product(c, ch, i, j, memo)):
                    s = full + par - 1
                    for h in holes: s -= cost(c, h.i, h.j) + (0 if h.k in ATOMIC else 2)
                    if s <= 0: continue
                    if sc == 0: g = G[toks]; g[0] += 1; g[1] += s; g[2].add(f)
                    g = Lc[f, sc, toks]; g[0] += 1; g[1] += s
                    if g[2] is None: g[2] = []
                    if len(g[2]) < 400: g[2].append((ci, i, j, s))
        print(f, round(time.time() - t0), len(G), len(Lc), flush=True)
    tk = lambda s: golf.count(s) if s is not None else 1
    def defcost(t, glob):
        h = sum(1 for x in t if x is None); return (2 if h == 0 else 4) + (0 if glob else 1) + 1 + 3 * h + sum(tk(x) for x in t)
    print('--- global')
    R = sorted(((g[1] - defcost(t, True), g[0], len(g[2]), t) for t, g in G.items() if g[1] > 12), key=lambda x: -x[0])
    for r in R[:60]: print(r[0], r[1], r[2], ' '.join('□' if x is None else x for x in r[3]))
    print('--- local')
    R = []
    for (f, sc, t), g in Lc.items():
        if g[1] > 12:
            v = g[1] - defcost(t, False)
            if v > 4: R.append((v, g[0], f, sc, t, g[2]))
    R.sort(key=lambda x: -x[0])
    # greedy, without overlapping uses
    used = collections.defaultdict(set); tot = 0; nn = 0; shown = 0; per = collections.Counter()
    for v, n, f, sc, t, sp in R:
        s = 0; m = 0; tak = []
        for ci, i, j, x in sp:
            u = used[f, ci]
            if any(q in u for q in range(i, j)): continue
            s += x; m += 1; tak.append((ci, i, j))
        net = s - defcost(t, False)
        if net < 6: continue
        for ci, i, j in tak: used[f, ci].update(range(i, j))
        tot += net; nn += 1; per[f] += 1
        if shown < 70: shown += 1; print(net, m, f[-30:], sc, ' '.join('□' if x is None else x for x in t))
    print('greedy total', tot, 'notations', nn, per.most_common(8), round(time.time() - t0))
