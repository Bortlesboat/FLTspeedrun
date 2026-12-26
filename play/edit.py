"""edit.py: the call sites of the rates tactic, new form.  Works on ../best2 (or the entry), writes here"""
import re, os, sys
def pat(old):
    ts = old.split()
    return re.compile(r'\s+'.join(re.escape(t) for t in ts))
def load(f):
    q = '../best2/' + f
    return open(q if os.path.exists(q) else '../../flt-entry/proof-tokens/' + f[:-5].replace('.', '/') + '.lean', encoding='utf8').read()
E = {}
exec(open('sites.py', encoding='utf8').read())
for f, L in E.items():
    t = load(f); bad = 0
    for old, new in L:
        n = len(pat(old).findall(t))
        if n != 1: print('!!', f, n, 'matches for', old[:90]); bad += 1; continue
        t = pat(old).sub(lambda m: new, t)
    left = len(re.findall(r'\brates\b(?<!By\.rates)', t))
    if len(sys.argv) > 1 and sys.argv[1] == 'old': t = re.sub(r'^import', 'import RatesOld\nimport', t, count=1, flags=re.M)
    open(f, 'w', encoding='utf8', newline='\n').write(t); print(f, 'edits', len(L) - bad, 'rates left', left)
