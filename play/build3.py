"""build3.py: best2 + the new Rate + the call sites -> best3"""
import os, re, shutil, sys
sys.path.insert(0, '..'); import golf
exec(open('edit.py', encoding='utf8').read().split('for f, L in E.items():')[0])
exec(open('sites2.py', encoding='utf8').read())
O = '../best3'; os.makedirs(O, exist_ok=True)
for f in os.listdir(O): os.remove(O + '/' + f)
for f in os.listdir('../best2'): shutil.copy('../best2/' + f, O + '/' + f)
for f, L in E.items():
    t = load(f)
    for old, new in L:
        n = len(pat(old).findall(t))
        if n != 1: print('!!', f, n, 'matches for', old[:90]); continue
        t = pat(old).sub(lambda m: new, t)
    open(O + '/' + f, 'w', encoding='utf8', newline='\n').write(t)
t = open(golf.PROOF + '/FLT/Terms.lean', encoding='utf8').read().rstrip('\n') + '\n' + open('rate_block.lean', encoding='utf8').read()
open(O + '/FLT.Terms.lean', 'w', encoding='utf8', newline='\n').write(t)
for x in ('', '.Ladder', '.Pair', '.Upper', '.Tactic'): open(O + '/OAI.NumberTheory.Beal.Rate' + x + '.lean', 'w').write('')
A = B = 0
for f in golf.files():
    a = golf.count(open(golf.PROOF + '/' + f, encoding='utf8').read()); d = f.replace('/', '.')
    q2 = '../best2/' + d; q3 = O + '/' + d
    x = golf.count(open(q2, encoding='utf8').read()) if os.path.exists(q2) else a
    y = golf.count(open(q3, encoding='utf8').read()) if os.path.exists(q3) else a
    A += x; B += y
    if x != y: print(d[-40:], x, '->', y)
print('tokens', A, '->', B, A - B)
