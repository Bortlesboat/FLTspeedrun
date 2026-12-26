"""lay4.py DIR TARGET: write the whole project text (old record's files with DIR laid over them; empty = deleted) to TARGET/proof-tokens"""
import os, sys, golf
d, tgt = sys.argv[1], sys.argv[2] + '/proof-tokens'; n = tot = gone = 0
have = {os.path.relpath(os.path.join(r, f), tgt).replace('\\', '/') for r, _, fs in os.walk(tgt) if '.lake' not in r for f in fs if f.endswith('.lean')}
for f in golf.files():
    q = d + '/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read(); p = tgt + '/' + f
    if not t.strip():
        if os.path.exists(p): os.remove(p); gone += 1
        continue
    if not t.endswith('\n'): t += '\n'
    os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'w', encoding='utf-8', newline='\n').write(t); n += 1; tot += golf.count(t); have.discard(f)
print('files', n, 'tokens', tot, 'deleted', gone, 'in target only', sorted(have)[:10])
