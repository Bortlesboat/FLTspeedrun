"""gdst.py BENCHES: what the proof-step search has found so far (from the part files)"""
import json, subprocess, sys
import golf
g = lambda *a: subprocess.run(['git', *a], cwd='E:/oss/flt-cmd', capture_output=True).stdout.decode('utf-8', 'replace')
A = B = N = 0
for b in sys.argv[1].split():
    r = 'fork/lab-out-' + b
    for f in g('ls-tree', '-r', '--name-only', r, 'gd2/new/').split('\n'):
        if not f.endswith('.part.json'): continue
        try: D = json.loads(g('show', r + ':' + f))
        except Exception: continue
        x = sum(golf.count(k) for k in D); y = sum(golf.count(v[-1] if v else k) for k, v in D.items()); A += x; B += y; N += len(D)
        print(b, f.split('/')[-1][:-10], 'commands', len(D), x, '->', y, x - y, f'{(x-y)/max(1,x):.1%}')
print(N, A, B, A - B, f'{(A-B)/max(1,A):.2%}')
