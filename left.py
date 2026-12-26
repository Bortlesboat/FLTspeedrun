"""left.py: which files are not queued yet for the long search, and how many tokens they have"""
import json, os, golf
Q = json.load(open('queued.json')); T = 0; U = 0
for f in sorted(golf.files(), key=lambda f: f):
    if f in golf.frozen(): continue
    n = f.replace('/', '.'); q = 'best2/' + n
    t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf8').read(); c = golf.count(t)
    if f in Q: T += c
    else: U += c; print(c, f, 'in best2' if os.path.exists(q) else '')
print('queued', T, 'left', U)
