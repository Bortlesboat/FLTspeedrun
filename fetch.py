"""fetch.py DIR OUTDIR [SUFFIX]: copy DIR/* from the outputs of all benches to OUTDIR (newest bench commit wins)"""
import os, subprocess, sys
W = 'E:/oss/flt-cmd'; d, o = sys.argv[1], sys.argv[2]; suf = sys.argv[3] if len(sys.argv) > 3 else ''; os.makedirs(o, exist_ok=True)
g = lambda *a: subprocess.run(['git', *a], cwd=W, capture_output=True).stdout
subprocess.run(['git', 'fetch', '-q', 'fork', '+refs/heads/lab-out*:refs/remotes/fork/lab-out*'], cwd=W); T = {}
for l in g('for-each-ref', '--format=%(refname:short) %(committerdate:unix)', 'refs/remotes/fork/').decode().split('\n'):
    if 'lab-out' not in l: continue
    b, t = l.split()
    for p in g('ls-tree', '-r', '--name-only', b, d + '/').decode().split('\n'):
        if p and p.endswith(suf) and '/work/' not in p:
            n = p[len(d) + 1:]
            if n not in T or int(t) > T[n][0]: T[n] = (int(t), b, p)
for n, (t, b, p) in T.items():
    q = os.path.join(o, n); os.makedirs(os.path.dirname(q), exist_ok=True); open(q, 'wb').write(g('show', f'{b}:{p}'))
print(len(T), 'files')
