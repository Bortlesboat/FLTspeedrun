"""split.py PREFIX "benches" DIR [skip=a,b] [only=a,b] [base=1500]: whole files shared out by size -> PREFIX<bench>.txt"""
import os, sys, golf
p, bs, d = sys.argv[1], sys.argv[2].split(), sys.argv[3]; O = {a.split('=')[0]: a.split('=')[1].split(',') for a in sys.argv[4:]}; S = []
for f in golf.files():
    q = d + '/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read(); b = f.replace('/', '.')[:-5]; s = b.split('.')[-1]
    if not t.strip() or f == 'FLT/Terms.lean' or f in golf.frozen(): continue
    if 'only' in O and b not in O['only'] and s not in O['only'] or 'skip' in O and (b in O['skip'] or s in O['skip']): continue
    S.append((golf.count(t), f))
S.sort(reverse=True); B = {b: [0, []] for b in bs}; base = int(O.get('base', ['1500'])[0])
for n, f in S: b = min(B, key=lambda x: B[x][0]); B[b][0] += n + base; B[b][1].append(f)
for b, (n, l) in B.items(): open(f'{p}{b}.txt', 'w', newline='\n').write('\n'.join(l) + '\n'); print(b, n, len(l), [x.split('/')[-1][:-5] for x in l[:4]])
