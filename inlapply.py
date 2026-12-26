"""inlapply.py DIR OUTDIR [skip.json]: put the edits found by inl.py (inla_out/*.jsonl) into the texts of DIR and take the lemmas out.
A lemma goes only if every use of it has an edit; of two lemmas of which one is used in the other only one goes at a time."""
import collections, json, os, sys
import golf, cut, comp
from inl import COMP, plain
TI = os.environ.get('TINFO', 'tinfo2'); INL = os.environ.get('INL', 'inl2_out'); D, O = sys.argv[1], sys.argv[2]; SKIP = set(json.load(open(sys.argv[3], encoding='utf-8'))) if len(sys.argv) > 3 else set(); MIN = int(os.environ.get('MIN', '2'))
info = {}
for f in os.listdir(TI):
    for x in json.load(open(TI + '/' + f, encoding='utf-8'))['decls']: x['dot'] = f[:-5] if f.endswith('.json') else f; info[x['name']] = x
frozen = golf.frozen(); TX = {}
for f in golf.files():
    q = D + '/' + f.replace('/', '.'); TX[f] = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
dots = {f.replace('/', '.'): f for f in TX}
S = collections.defaultdict(list); seenfiles = set()
for f in os.listdir(INL):
    seenfiles.add(dots[f[:-6]])
    for l in open(INL + '/' + f, encoding='utf-8'):
        r = json.loads(l); r['file'] = dots[f[:-6]]; S[r['T']].append(r)
# every token that ends in the short name of a lemma, by file
short = collections.defaultdict(set)
for n in S: short[plain(n).split('.')[-1]].add(n)
tokuse = collections.defaultdict(list)
for f, t in TX.items():
    for a, b, c, s in golf.ltoks(t):
        for z in COMP.findall(s):
            if plain(z) in short: tokuse[plain(z)].append((f, a, s))
CMD = {f: cut.commands(t) for f, t in TX.items()}
own = {f: {nm: (a, b) for a, b, nm in CMD[f] if nm} for f in TX}
where = {nm: f for f in TX for nm in own[f]}
gain = {}; why = collections.Counter()
for T, v in S.items():
    if T in SKIP: why['skipped']+=1; continue
    if any(not r['edit'] for r in v): why['a use without an edit'] += 1; continue
    n = plain(T); f0 = where.get(n)
    if f0 is None or f0 in frozen or any(r['file'] in frozen for r in v): why['no place'] += 1; continue
    a, b = own[f0][n]; done = {(r['file'], r['i'], r['a']) for r in v}
    # other tokens with this last name that may stand for it
    k = 0
    for f, p, s in tokuse[n.split('.')[-1]]:
        if f == f0 and a <= p < b: continue
        q = plain(s); full = q in own[where.get(q, f)] if q in where else False
        if full and q != n: continue                                   # the whole name of another lemma
        k += 1
        if f not in seenfiles: k += 100
    if k > len(v): why['more uses than edits' if k < 100 else 'uses in files not done'] += 1; continue
    g = info[T]['cost'] - sum(r['edit'][0] for r in v)
    if g < MIN: why['no gain'] += 1; continue
    gain[T] = g
users = {T: {plain(r['U']) for r in S[T]} for T in gain}; used = collections.defaultdict(set)
for T in gain:
    for u in users[T]: used[u].add(T)
pick = []; ban = set()
for T in sorted(gain, key=lambda z: -gain[z]):
    n = plain(T)
    if n in ban: why['next round'] += 1; continue
    pick.append(T); ban |= users[T]; ban |= {plain(z) for z in used[n]}
print(len(S), 'lemmas', len(gain), 'can go', sum(gain.values()), 'picked', len(pick), sum(gain[T] for T in pick), dict(why))
P = {plain(T): T for T in pick}; E = collections.defaultdict(list); clash = 0
for T in pick:
    for r in S[T]: E[r['file'], r['U'], r['i']].append((r['edit'][1], r['edit'][2], r['edit'][3], T))
os.makedirs(O, exist_ok=True); tot = 0; bad = set(); LOG = collections.defaultdict(list)
for f, t in TX.items():
    out = []; e = 0; ch = False
    # the number of a command counts every command of the file, as Lean splits it: find the command by the name it declares
    for a, b, nm in CMD[f]:
        if nm in P and where[nm] == f and P[nm] not in bad:
            out.append(t[e:a]); e = b; ch = True
            while e < len(t) and t[e] == ' ': e += 1
            if t[e:e + 1] == '\n': e += 1
            continue
        hits = [x for (g, u, i), v in E.items() if g == f and plain(u) == nm for x in v] if nm else []
        if not hits: continue
        x = t[a:b]; hits.sort(); last = None; ok = []
        for h in hits:
            if last is not None and h[0] < last: clash += 1; bad.add(h[3]); continue
            ok.append(h); last = h[1]
        for h in reversed(ok): x = x[:h[0]] + h[2] + x[h[1]:]
        LOG[f].append([nm, [h[3] for h in ok]]); out.append(t[e:a]); out.append(x); e = b; ch = True
    out.append(t[e:]); u = ''.join(out)
    if ch:
        u = comp.wrap(u); d = golf.count(t) - golf.count(u); tot += d; open(O + '/' + f.replace('/', '.'), 'w', encoding='utf-8', newline='\n').write(u)
    elif os.path.exists(D + '/' + f.replace('/', '.')): open(O + '/' + f.replace('/', '.'), 'w', encoding='utf-8', newline='\n').write(t)
json.dump({'removed': [T for T in pick if T not in bad], 'edits': LOG}, open(O + '/_applied.json', 'w', encoding='utf-8'), ensure_ascii=False)
print('overlapping', clash, 'must stay', len(bad), sorted(bad)[:5], 'tokens saved', tot)
