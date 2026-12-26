"""dpq.py DIR SIZE "benches" N [skip=..] [only=..]: the next N parts of the pair search for each bench -> dp<bench>.txt; what was given out is kept in dpstate.json"""
import json, os, sys
import golf, cut
d, size, bs, n = sys.argv[1], float(sys.argv[2]), sys.argv[3].split(), int(sys.argv[4]); O = {a.split('=')[0]: a.split('=')[1].split(',') for a in sys.argv[5:] if '=' in a}
S = json.load(open('dpstate.json')) if os.path.exists('dpstate.json') else {}
def weight(t):
    ts = [x for x in golf.ltoks(t)]; i = next((k for k, x in enumerate(ts) if x[3] == 'by'), None)
    return 0 if i is None else sum(x[2] for x in ts[i:])
P = []
for f in golf.files():
    q = d + '/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
    if not t.strip() or f in golf.frozen() or f.startswith('FLT/'): continue
    b = f.replace('/', '.')[:-5]
    r = sum(weight(t[x:y]) for x, y, c in cut.commands(t))
    if r < 30: continue
    if f not in S: S[f] = {'n': max(1, round(r / size)), 'given': {}}
    k = S[f]['n']
    if 'only' in O and b not in O['only'] or 'skip' in O and b in O['skip']: continue
    P += [(r / k, f, i, k) for i in range(k) if str(i) not in S[f]['given']]
P.sort(reverse=True); tot = sum(p[0] for p in P); out = {b: [] for b in bs}; load = {b: 0 for b in bs}
for _ in range(n):
    for b in sorted(bs, key=load.get):
        c = [p for p in P if not any(y[0] == p[1] for y in out[b])] or P
        if not c: continue
        p = c[0]; P.remove(p); out[b].append((p[1], p[2], p[3])); load[b] += p[0]; S[p[1]]['given'][str(p[2])] = b
for b in bs: open(f'dp{b}.txt', 'w', newline='\n').write(''.join(f'{f} {i} {k}\n' for f, i, k in out[b]))
if bs: json.dump(S, open('dpstate.json', 'w'), indent=0)
print('left before', round(tot), 'parts left', len(P), 'tokens left', round(sum(p[0] for p in P)), {b: (round(load[b]), len(out[b])) for b in bs})
