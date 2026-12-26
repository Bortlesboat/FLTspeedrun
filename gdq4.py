"""gdq4.py DIR "benches" SIZE [only=f1,f2] [skip=f1,f2]: share out the commands of DIR that the long search has not seen.
Writes searched.json['gd4'] (keys of everything in found/gd3.json, before and after) and gd4<bench>.txt (`file k n`)."""
import json, os, sys
import golf, cut
from store import key
d, bs, size = sys.argv[1], sys.argv[2].split(), float(sys.argv[3])
O = {a.split('=')[0]: a.split('=')[1].split(',') for a in sys.argv[4:]}
D = {}
for k in ('gd3', 'gd4'):
    if os.path.exists(f'found/{k}.json'): D.update(json.load(open(f'found/{k}.json', encoding='utf-8')))
SEEN = set(D) | {key(x['new']) for x in D.values() if x['new']}
S = json.load(open('searched.json')) if os.path.exists('searched.json') else {}
S['gd4'] = sorted(SEEN); json.dump(S, open('searched.json', 'w'))
P = []; tot = all_ = 0
for f in golf.files():
    q = d + '/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
    if not t.strip() or f in golf.frozen() or f.startswith('FLT/'): continue
    all_ += golf.count(t); n = sum(golf.count(t[a:b]) for a, b, c in cut.commands(t) if key(t[a:b]) not in SEEN)
    # headers, variables and so on are never searched: count only real commands
    r = sum(golf.count(t[a:b]) for a, b, c in cut.commands(t) if key(t[a:b]) not in SEEN and golf.count(t[a:b]) > 25)
    b = f.replace('/', '.')[:-5]
    if 'only' in O and b not in O['only'] or 'skip' in O and b in O['skip']: continue
    if r < 40: continue
    tot += r; k = max(1, round(r / size)); P += [(r / k, f, i, k) for i in range(k)]
P.sort(reverse=True); load = {b: 0 for b in bs}; out = {b: [] for b in bs}
for r, f, i, k in P:
    if not bs: break
    c = [x for x in bs if not any(y[0] == f for y in out[x])] or bs; b = min(c, key=load.get)
    load[b] += r; out[b].append((f, i, k))
for b in bs: open(f'gd4{b}.txt', 'w', newline='\n').write(''.join(f'{f} {i} {k}\n' for f, i, k in out[b]))
print('all', all_, 'not searched', tot, 'parts', len(P), {b: (round(load[b]), len(out[b])) for b in bs})
if not bs or '-v' in sys.argv:
    for r, f, i, k in P:
        if i == 0: print(round(r * k), f)
