"""mkq.py PREFIX BENCHES [skip files..]: spread the files over the benches by size -> PREFIX<bench>.txt"""
import os, sys
import golf
pre, bs = sys.argv[1], sys.argv[2].split(); skip = set(sys.argv[3:]); d = os.environ.get('DIR', 'best')
sz = []
for f in golf.files():
    if f in golf.frozen() or f in skip or not f.startswith('OAI/') and f != 'FLT.lean': continue
    q = d + '/' + f.replace('/', '.'); sz.append((golf.count(open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()), f))
sz.sort(reverse=True); load = {b: 0 for b in bs}; out = {b: [] for b in bs}
for n, f in sz:
    b = min(load, key=load.get); load[b] += n; out[b].append(f)
for b in bs: open(f'{pre}{b}.txt', 'w', newline='\n').write('\n'.join(out[b]) + '\n')
print({b: (load[b], len(out[b])) for b in bs}, sz[:6])
