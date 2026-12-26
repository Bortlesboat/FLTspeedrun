"""mkpart.py DIR OUT FILE KIND..: the stored results for the commands of FILE as a part file, so that `gdrun.py OUT DIR 1 FILE` merges them"""
import json, os, sys
import golf, cut
from store import key, load
d, out, f = sys.argv[1:4]; S = {}
for k in sys.argv[4:]:
    for h, x in load(k).items():
        if x['new']: S.setdefault(h, []).append(x)
q = d + '/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read(); D = {}; a = b = 0
for x, y, nm in cut.commands(t):
    c = t[x:y]; h = key(c); steps = []; cur = c
    for _ in range(6):
        if h not in S: break
        cur = min(S[h], key=lambda z: z['to'])['new']; steps.append(cur); h = key(cur)
    if steps: D[h0 := key(c)] = steps; a += golf.count(c); b += golf.count(cur)
os.makedirs(out + '/new', exist_ok=True)
json.dump(D, open(out + '/new/' + f.replace('/', '.') + '.keys.json', 'w', encoding='utf-8'), ensure_ascii=False); print(f, 'results for', len(D), 'commands', a, '->', b, a - b)
