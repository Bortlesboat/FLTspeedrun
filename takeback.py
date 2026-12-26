"""takeback.py NEW BENCH OUTDIR DEST: fetch the checked texts OUTDIR/* of a bench into DEST (plus the files of NEW that were not checked);
the texts that the check took back go into excl.json, so that no later `put` brings them in again"""
import json, os, subprocess, sys
import golf, cut
from store import key
new, benches, od, dest = sys.argv[1:5]
g = lambda *a: subprocess.run(['git', *a], cwd='E:/oss/flt-cmd', capture_output=True).stdout.decode('utf-8', 'replace')
X = set(json.load(open('excl.json'))); n0 = len(X); os.makedirs(dest, exist_ok=True); got = set(); n = 0
for b in benches.split():
    for f in g('ls-tree', '-r', '--name-only', 'fork/lab-out-' + b, od + '/').split('\n'):
        if not f.endswith('.lean'): continue
        u = g('show', 'fork/lab-out-%s:%s' % (b, f)); dot = os.path.basename(f); t = open(new + '/' + dot, encoding='utf-8').read(); got.add(dot)
        A = [t[a:b_] for a, b_, _ in cut.commands(t)]; B = [u[a:b_] for a, b_, _ in cut.commands(u)]
        if len(A) != len(B): print('!! commands', dot, len(A), len(B))
        k = [key(x) for x, y in zip(A, B) if key(x) != key(y)]
        if k: print(dot, 'taken back', len(k), golf.count(t), '->', golf.count(u)); n += len(k); X |= set(k)
        open(dest + '/' + dot, 'w', encoding='utf-8', newline='\n').write(u)
left = [f for f in os.listdir(new) if f.endswith('.lean') and f not in got]
for f in left: open(dest + '/' + f, 'w', encoding='utf-8', newline='\n').write(open(new + '/' + f, encoding='utf-8').read())
json.dump(sorted(X), open('excl.json', 'w')); print('checked', len(got), 'taken back', n, 'excluded', n0, '->', len(X), 'copied unchecked', left)
