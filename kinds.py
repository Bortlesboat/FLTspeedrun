"""kinds.py: which binders of a header have which brackets"""
import golf
def header(t):
    ts = golf.ltoks(t); d = 0; i0 = None; out = []
    KW = {'theorem', 'lemma', 'def', 'abbrev', 'instance', 'structure', 'class', 'inductive', 'opaque'}
    for i, x in enumerate(ts):
        s = x[3]
        if i0 is None:
            if s in KW and not (s == 'instance' and False): i0 = i; kw = s
            continue
        if d == 0 and s in (':=', 'where', '|'): break
        d += (s in golf.OPEN) - (s in golf.CLOSE); out.append(s)
    return (kw if i0 is not None else None), out
def binders(t):
    """{name: 'e' | 'i' | 's'} for the binders in front of the first top-level colon"""
    kw, h = header(t); r = {}; i = 0
    if kw is None: return None, r
    if h and h[0] not in golf.OPEN and h[0] != ':': i = 1       # the name
    if i < len(h) and h[i] == '.{':
        while h[i] not in ('}',): i += 1
        i += 1
    while i < len(h):
        s = h[i]
        if s == ':': break
        if s in golf.OPEN:
            d = 1; j = i + 1; names = []; col = False
            while j < len(h) and d:
                if h[j] in golf.OPEN: d += 1
                elif h[j] in golf.CLOSE: d -= 1
                elif d == 1 and h[j] == ':': col = True
                if d == 1 and not col and h[j] not in golf.OPEN and h[j] not in golf.CLOSE: names.append(h[j])
                j += 1
            k = {'(': 'e', '{': 'i', '⦃': 's', '[': 'c'}.get(s, '?')
            if k != 'c':
                for n in names: r[n] = k
            i = j
        else: r[s] = 'e'; i += 1
    return kw, r
def differs(old, new):
    """do explicit and implicit arguments differ? (names that both have, explicit ones that one of them lacks)"""
    ka, a = binders(old); kb, b = binders(new); br = lambda t: [sum(x[3] == s for x in golf.ltoks(t)) for s in '{⦃']
    if ka not in ('theorem', 'lemma') and br(old) != br(new): return 'number of { }'
    for n in set(a) | set(b):
        x, y = a.get(n), b.get(n)
        if x == y: continue
        if n == '_' : continue
        if x and y: return f'{n}: {x} -> {y}'
        if (x or y) == 'e': return f'{n}: {x} -> {y}'
    return None
if __name__ == '__main__':
    import json, collections, store
    C = collections.Counter(); g = collections.Counter(); ex = []
    for kind in ('mv', 'gd', 'gd3', 'gd4'):
        for h, x in store.load(kind).items():
            if not x['new']: continue
            kw, _ = binders(x['new'])
    import cut
    T = {}
    for d in ('best4', 'best3', 'best2'):
        for f in golf.files():
            import os
            q = d + '/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf8').read()
            for a, b, nm in cut.commands(t): T.setdefault(store.key(t[a:b]), t[a:b])
    for kind in ('gd3', 'gd4'):
        S = store.load(kind)
        for h, x in S.items():
            if x['new'] and h in T:
                kw, _ = binders(T[h]); C[kind, kw] += 1; r = differs(T[h], x['new'])
                if r: g[kind, kw] += 1; ex.append((kind, kw, r, ' '.join(T[h].split())[:150], ' '.join(x['new'].split())[:150]))
            elif x['new']: C[kind, 'unknown'] += 1
    print(C); print(g)
    for e in ex:
        if e[1] not in ('theorem', 'lemma'): print(*e[:3], '\n   ', e[3], '\n   ', e[4])
