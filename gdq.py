"""gdq.py PREFIX DIR SIZE "benches": share out the commands for the proof-step search.
Big files are cut into parts of about SIZE tokens (every n-th command); a line of PREFIX<bench>.txt is `file k n`."""
import json, os, sys
import golf, cut
from store import key
pre, d, size, bs = sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4].split()
S = set(json.load(open('searched.json')).get('gd2', [])) if os.path.exists('searched.json') else set()
P = []; tot = 0; READY = set(open(sys.argv[5]).read().split()) if len(sys.argv) > 5 else None
for f in golf.files():
    if f in golf.frozen() or not f.startswith('OAI/') and f != 'FLT.lean': continue
    if READY and f not in READY: continue
    q = d + '/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
    n = sum(golf.count(t[a:b]) for a, b, c in cut.commands(t) if key(t[a:b]) not in S)
    if n < 20: continue
    tot += n; k = max(1, round(n / size))
    for i in range(k): P.append((n / k, f, i, k))
P.sort(reverse=True); load = {b: 0 for b in bs}; out = {b: [] for b in bs}
for n, f, i, k in P:
    b = min((x for x in bs if not any(y[0] == f for y in out[x])) if any(not any(y[0] == f for y in out[x]) for x in bs) else bs, key=load.get)
    load[b] += n; out[b].append((f, i, k))
for b in bs: open(f'{pre}{b}.txt', 'w', newline='\n').write(''.join(f'{f} {i} {k}\n' for f, i, k in out[b]))
print('tokens', tot, 'parts', len(P), {b: (round(load[b]), len(out[b])) for b in bs})
