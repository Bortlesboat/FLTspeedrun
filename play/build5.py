"""build4.py: best3 + the new Scale (in FLT/Terms.lean) + By.bound at every call -> best4"""
import os, re, shutil, sys
sys.path.insert(0, '..'); sys.path.insert(0, '.')
import golf, bsites
O = '../best6'; os.makedirs(O, exist_ok=True)
for f in os.listdir(O): os.remove(O + '/' + f)
for f in os.listdir('../best3'): shutil.copy('../best3/' + f, O + '/' + f)
D = 'OAI.NumberTheory.Transcendence.Tensor.Diagonal.'
import cut
def back(f, names):                                          # these declarations as in the tested base (base3/)
    a = open('../base3/' + f, encoding='utf8').read(); b = open(O + '/' + f, encoding='utf8').read(); old = {n: a[x:y] for x, y, n in cut.commands(a) if n}; out = []; e = 0
    for x, y, n in cut.commands(b):
        out.append(b[e:x]); c = b[x:y]; e = y
        if n in names: print('back', n, golf.count(c), '->', golf.count(old[n])); c = old[n]
        out.append(c)
    open(O + '/' + f, 'w', encoding='utf8', newline='\n').write(''.join(out) + b[e:])
back('OAI.M147.lean', ['Spectral.Input.Scene.Settled.bound', 'PrimeEstimate.Result.spectralBoundBound'])
def edit(f, L):
    t = open(O + '/' + f, encoding='utf8').read()
    for old, new in L:
        k = re.compile(r'\s+'.join(re.escape(x) for x in old.split())); m = len(k.findall(t))
        if m != 1: print('!!', f, m, 'matches for', old[:100]); continue
        t = k.sub(lambda _: new, t)
    open(O + '/' + f, 'w', encoding='utf8', newline='\n').write(t)
for f in bsites.FILES:
    t = open(O + '/' + f, encoding='utf8').read(); t2, n, rep = bsites.convert(f, t)
    for old, new in bsites.SPECIAL.get(f, []):
        k = re.compile(r'\s+'.join(re.escape(x) for x in old.split())); m = len(k.findall(t2))
        if m != 1: print('!!', f, m, 'matches for', old[:100]); continue
        t2 = k.sub(lambda _: new, t2)
    o = 'set_option exponentiation.threshold 6000\n'; t2 = t2.replace(o, '')
    t2 = re.sub(r'((?:^import .*\n)+)', lambda m: m.group(1) + o + (bsites.HB.replace('400000', '1000000') if f == 'OAI.M31.lean' else ''), t2, count=1, flags=re.M)
    open(O + '/' + f, 'w', encoding='utf8', newline='\n').write(t2)
edit(D + 'SoupFast.lean', [('import ' + D + 'Bound\n', ''), ('s.T_pos', bsites.TPOS)] if hasattr(bsites, 'TPOS') else [('import ' + D + 'Bound\n', '')])
edit(D + 'DiskBasic.lean', [('import ' + D + 'Scale\n', '')])
exec(open('edits4.py', encoding='utf8').read())
t = open(O + '/FLT.Terms.lean', encoding='utf8').read(); i = t.index('noncomputable def l :='); i = t.rindex('section\nopen Filter Real', 0, i)
t = t[:i] + open('rate4.lean', encoding='utf8').read() + open('scale6.lean', encoding='utf8').read()
open(O + '/FLT.Terms.lean', 'w', encoding='utf8', newline='\n').write(t)
exec(open('edits5.py', encoding='utf8').read())
for x in ('Scale', 'BoundCore', 'Bound'): open(O + '/' + D + x + '.lean', 'w').write('')
A = B = 0
for f in golf.files():
    a = golf.count(open(golf.PROOF + '/' + f, encoding='utf8').read()); d = f.replace('/', '.')
    q3 = '../best3/' + d; q4 = O + '/' + d
    x = golf.count(open(q3, encoding='utf8').read()) if os.path.exists(q3) else a
    y = golf.count(open(q4, encoding='utf8').read()) if os.path.exists(q4) else a
    A += x; B += y
    if x != y: print(d[-40:], x, '->', y)
print('tokens', A, '->', B, A - B)
