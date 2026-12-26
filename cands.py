"""cands.py: lemmas whose proof could go to the places that use them, with an estimate of the gain -> cand.json"""
import collections, json, os, re, sys
import golf, cut
from inl import COMP, plain
D = sys.argv[1] if len(sys.argv) > 1 else 'best'; TI = os.environ.get('TINFO', 'tinfo2')
info = {}; nh = collections.Counter()
for f in os.listdir(TI):
    for x in json.load(open(TI + '/' + f, encoding='utf-8'))['decls']: x['rel'] = f[:-5]; info[plain(x['name'])] = x
use = collections.Counter(); frozen = golf.frozen(); have = set()
for f in golf.files():
    q = D + '/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
    decl = {}
    for a, b, nm in cut.commands(t):
        if nm: decl[a] = nm; have.add(nm)
        own = nm.split('.')[-1] if nm else None; seen = False
        for x, y, c, s in golf.ltoks(t[a:b]):
            for z in COMP.findall(s):
                z = plain(z)
                if z == own and not seen and plain(s) == nm: seen = True; continue
                use[z] += 1
C = {}; tot = 0
for n, x in info.items():
    if n not in have: continue
    k = use[n.split('.')[-1]]; p = golf.count(x['P']); at = '@[' in x['head']
    ex = sum(1 for z in x['params'][:x['nh']] if z[1] == 0)
    g = x['cost'] - k * p + k * (1 + ex) - 2 * k if k else x['cost']
    if k == 0 or g < 4 or k > 8: continue
    C[x['name']] = {'k': k, 'est': g, 'attr': at, 'p': p, 'cost': x['cost']}; tot += g; nh[min(k, 5), at] += 1
json.dump(C, open('cand.json', 'w', encoding='utf-8'), ensure_ascii=False); print(len(info), 'read', len(C), 'candidates, estimate', tot, dict(nh))
