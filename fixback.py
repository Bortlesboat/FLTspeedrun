"""fixback.py BASE DIR FILE NAME..: put the BASE version of these declarations back into DIR's FILE; their new texts go to excl.json"""
import json, os, sys
import golf, cut, comp
from store import key
base, d, f = sys.argv[1:4]; dot = f.replace('/', '.'); names = set(sys.argv[4:]); X = json.load(open('excl.json')) if os.path.exists('excl.json') else []
rd = lambda p: open(p if os.path.exists(p) else golf.PROOF + '/' + f, encoding='utf-8').read()
a = rd(base + '/' + dot); b = rd(d + '/' + dot); old = {n: a[x:y] for x, y, n in cut.commands(a) if n}; out = []; e = 0
for x, y, n in cut.commands(b):
    out.append(b[e:x]); c = b[x:y]; e = y
    if n in names and n in old:
        if key(c) != key(old[n]): X.append(key(c))
        print(n, golf.count(c), '->', golf.count(old[n])); c = old[n]; names.discard(n)
    out.append(c)
out.append(b[e:]); open(d + '/' + dot, 'w', encoding='utf-8', newline='\n').write(''.join(out)); json.dump(sorted(set(X)), open('excl.json', 'w')); print('not found', names) if names else None
