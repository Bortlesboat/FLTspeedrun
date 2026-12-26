"""collect.py [DIR]: fetch finished files (DIR/new/*) from all benches and keep the shortest version of each in best/"""
import json, os, subprocess, sys
import golf
d = sys.argv[1] if len(sys.argv) > 1 else 'fix'
W = 'E:/oss/flt-cmd'; os.makedirs('best', exist_ok=True)
g = lambda *a: subprocess.run(['git', *a], cwd=W, capture_output=True).stdout
subprocess.run(['git', 'fetch', '-q', 'fork', '+refs/heads/lab-out*:refs/remotes/fork/lab-out*'], cwd=W)
names = {f.replace('/', '.'): f for f in golf.files()}; new = 0
for b in g('for-each-ref', '--format=%(refname:short)', 'refs/remotes/fork/').decode().split():
    if 'lab-out' not in b: continue
    for p in g('ls-tree', '-r', '--name-only', b).decode().split('\n'):
        if not p.startswith(d + '/new/') or not p.endswith('.lean'): continue
        n = p.split('/')[-1]
        if n not in names: continue
        t = g('show', f'{b}:{p}'); q = 'best/' + n; c = golf.count(t.decode('utf-8'))
        if os.path.exists(q) and golf.count(open(q, encoding='utf-8').read()) <= c: continue
        open(q, 'wb').write(t); new += 1
A = B = 0
for n in sorted(os.listdir('best')):
    a = golf.count(open(golf.PROOF + '/' + names[n], encoding='utf-8').read()); b = golf.count(open('best/' + n, encoding='utf-8').read()); A += a; B += b
    if '-v' in sys.argv: print(f'{n:80s} {a:6d} {b:6d} {a-b:5d}')
print('new', new, 'files', len(os.listdir('best')), 'of 58, saved', A - B, 'of', A)
