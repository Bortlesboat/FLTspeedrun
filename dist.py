"""dist.py PREFIX BENCHES FILES..: split files over benches by compile time (largest first)"""
import json, sys
pre, bs = sys.argv[1], sys.argv[2].split()
W = json.load(open('weights.json')); L = sys.argv[3:] or [l.strip() for l in open('files.txt') if l.strip()]
L.sort(key=lambda f: -W.get(f, 60)); q = {b: [] for b in bs}; s = {b: 0 for b in bs}
for f in L:
    b = min(bs, key=lambda b: s[b]); q[b].append(f); s[b] += W.get(f, 60)
for b in bs: open(pre + b + '.txt', 'w', newline='\n').write('\n'.join(q[b]) + '\n'); print(b, s[b], len(q[b]))
