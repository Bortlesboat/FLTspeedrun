"""usedead.py DIR: take the declarations listed in dead_out/new/*.dead.json out of the files of DIR"""
import json, os, sys
import cut, comp, golf
T = 0
for f in sorted(os.listdir('dead_out/new')):
    if not f.endswith('.dead.json'): continue
    n = f[:-10]; q = sys.argv[1] + '/' + n; names = {x.replace('/', '.'): x for x in golf.files()}
    t = open(q if os.path.exists(q) else golf.PROOF + '/' + names[n], encoding='utf-8').read(); u, hit = cut.without(t, json.load(open('dead_out/new/' + f)))
    d = golf.count(t) - golf.count(u); T += d; print(n, len(hit), 'saved', d); open(q, 'w', encoding='utf-8', newline='\n').write(comp.wrap(u))
print(T)
