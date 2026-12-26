"""collect.py SUB OUT BASE "benches": the checked files (SUB/new/<file>) of the benches, the smallest of each, over BASE -> OUT"""
import os, shutil, subprocess, sys
import golf
sub, out, base, bs = sys.argv[1:5]
g = lambda *a: subprocess.run(['git', *a], cwd='E:/oss/flt-cmd', capture_output=True).stdout
os.makedirs(out, exist_ok=True); best = {}
for b in bs.split():
    r = 'fork/lab-out-' + b
    for f in g('ls-tree', '-r', '--name-only', r, sub + '/new/').decode().split('\n'):
        if not f.endswith('.lean'): continue
        t = g('show', r + ':' + f).decode('utf-8'); n = golf.count(t); d = os.path.basename(f)
        if d not in best or n < best[d][0]: best[d] = (n, t, b)
A = B = 0; miss = []
for f in golf.files():
    d = f.replace('/', '.'); q = os.path.join(base, d); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read(); a = golf.count(t); A += a
    if d in best and best[d][0] < a: t = best[d][1]
    elif d not in best and a > 300 and f not in golf.frozen(): miss.append(f'{d[:-5]} {a}')
    B += golf.count(t)
    if d in best or os.path.exists(q): open(os.path.join(out, d), 'w', encoding='utf-8', newline='\n').write(t)
print('checked files', len(best), 'tokens', A, '->', B, A - B); print('not there:', ', '.join(miss))
