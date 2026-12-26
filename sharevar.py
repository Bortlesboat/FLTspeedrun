"""sharevar.py DIR: how much could shared `variable`s save?  binder groups of headers that come back within a file"""
import collections, os, sys
import golf, cut
D = sys.argv[1]; tot = 0; first = 0; rows = []
KW = {'theorem', 'lemma', 'def', 'abbrev', 'instance'}
def groups(t):
    """leading binder groups of a declaration (text, cost, index)"""
    ts = golf.ltoks(t); i = 0
    while i < len(ts) and ts[i][3] not in KW: i += 1
    if i >= len(ts): return []
    i += 1
    if ts[i - 1][3] != 'instance' and i < len(ts): i += 1
    out = []; 
    while i < len(ts):
        s = ts[i][3]
        if s in '([{⦃' and s:
            d = 0; j = i
            while j < len(ts):
                if ts[j][3] in golf.OPEN: d += 1
                elif ts[j][3] in golf.CLOSE: d -= 1
                j += 1
                if d == 0: break
            out.append((' '.join(x[3] for x in ts[i:j]), sum(x[2] for x in ts[i:j]))); i = j
        elif s in (':', ':=', '|', 'where'): break
        else: out.append((s, ts[i][2])); i += 1
    return out
for f in golf.files():
    q = D + '/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
    C = collections.Counter(); FI = collections.Counter(); cost = {}
    for a, b, n in cut.commands(t):
        g = groups(t[a:b]); expl = 0
        for x, c in g:
            C[x] += 1; cost[x] = c
            if not expl: FI[x] += 1
            if x[0] == '(' or x[0] not in '([{⦃': expl += 1
    s = sum((k - 1) * cost[x] - 1 for x, k in C.items() if k > 1 and cost[x] > 2 and (k - 1) * cost[x] > 3); s1 = sum((k - 1) * cost[x] - 1 for x, k in FI.items() if k > 1 and cost[x] > 2 and (k - 1) * cost[x] > 3)
    tot += s; first += s1; rows.append((s, s1, f, [(x, k, cost[x]) for x, k in C.most_common(400) if cost[x] > 2 and k > 1][:4]))
rows.sort(reverse=True); print('upper bound', tot, 'leading only', first)
for r in rows[:25]: print(r[0], r[1], r[2][-40:], r[3])
