"""laybase.py DIR: put the files of DIR over the contest's current token record in E:/oss/flt-base (empty file = delete)"""
import os, subprocess, sys
import golf
E = 'E:/oss/flt-base'; names = {f.replace('/', '.'): f for f in golf.files()}; n = d = 0
subprocess.run(['git', 'checkout', '-q', 'HEAD', '--', 'proof-tokens'], cwd=E, check=True)
for f in golf.files():                                     # the same starting text as the tools use
    a = open(golf.PROOF + '/' + f, encoding='utf-8').read(); q = E + '/proof-tokens/' + f
    os.makedirs(os.path.dirname(q), exist_ok=True); open(q, 'w', encoding='utf-8', newline='\n').write(a)
for x in sorted(os.listdir(sys.argv[1])):
    if x not in names: print('??', x); continue
    t = open(sys.argv[1] + '/' + x, encoding='utf-8').read(); q = E + '/proof-tokens/' + names[x]
    if not t.strip(): os.remove(q); d += 1; continue
    if not t.endswith('\n'): t += '\n'
    open(q, 'w', encoding='utf-8', newline='\n').write(t); n += 1
c = 0
for r, _, fs in os.walk(E + '/proof-tokens'):
    if '.lake' in r: continue
    for f in fs:
        if f.endswith('.lean'): c += golf.count(open(r + '/' + f, encoding='utf-8').read())
print('files', n, 'deleted', d, 'tokens', c)
