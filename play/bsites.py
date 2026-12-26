"""bsites.py [old]: every diag_bound call -> By.bound / By.bounds (kind from the goal list), hints as local facts.
Reads ../best3 (falls back to ../best2), writes here; with 'old' the files import BoundOld"""
import re, sys, os
sys.path.insert(0, '.')
from tryall import calls, FILES
def goals(f):
    G = {}
    for l in open('../loc/goals/' + f[:-5] + '.txt', encoding='utf8'):
        m = re.match(r'@ (\d+) (.*)', l)
        if m: G.setdefault(int(m.group(1)), []).append(m.group(2))
    return G
def kind(g):
    r = re.split(r' [≤<] ', g)[-1]
    return 'By.bounds' if re.match(r'2 \^ ', r) else 'By.bound'
def ind(t, a):
    s = t.rfind('\n', 0, a) + 1; return len(t[s:a]) - len(t[s:a].lstrip(' ')) if t[s:a].strip() else a - s
def convert(f, t):
    G = goals(f); out = []; p = 0; n = 0; rep = []
    for a, b, s, H in calls(t):
        if a < p: continue                                   # a call inside the hints of another call
        ln = t.count('\n', 0, a) + 1; gs = G.get(ln, []); K = kind(gs.pop(0)) if gs else 'By.bound'
        if len(set(map(kind, gs))) > 1: rep.append((ln, 'mixed'))
        st = t.rfind('\n', 0, a) + 1; pre = t[st:a]; H = [h.strip() for h in H]; H = [h for h in H if not re.fullmatch(r"[\w«»₁₂']+", h)]
        if not pre.strip():                                  # a tactic on its own line
            new = ''.join(f'have := {h}\n{pre}' for h in H) + 'exact ' + K; q = a
        elif re.search(r'\bby\s*$', t[p:a]):
            m = re.search(r'\bby\s*$', t[:a]); q = m.start()
            if not H:
                new = K
                if t[q - 1] == '(' and t[b] == ')': q -= 1; b += 1
            else:
                i = '\n' + ' ' * (len(pre) - len(pre.lstrip(' ')) + 4)
                new = 'by' + ''.join(f'{i}have := {h}' for h in H) + i + 'exact ' + K
        else:                                                # after <;>, all_goals or ;
            q = a; new = 'exact ' + K if not H else '(' + ''.join(f'have := {h}; ' for h in H) + 'exact ' + K + ')'
        out.append(t[p:q] + new); p = b; n += 1
    return ''.join(out) + t[p:], n, rep
SPECIAL = {}
HB = 'set_option maxHeartbeats 400000\n'
if os.path.exists('bspecial.py'): exec(open('bspecial.py', encoding='utf8').read())
if __name__ == '__main__':
    import golf
    for f in FILES:
        q = '../best3/' + f; t = open(q if os.path.exists(q) else '../best2/' + f, encoding='utf8').read(); c = golf.count(t)
        t2, n, rep = convert(f, t)
        for old, new in SPECIAL.get(f, []):
            k = re.compile(r'\s+'.join(re.escape(x) for x in old.split())); m = len(k.findall(t2))
            if m != 1: print('!!', f, m, 'matches for', old[:100]); continue
            t2 = k.sub(lambda _: new, t2)
        o = 'set_option exponentiation.threshold 6000\n'; k = t2.count(o); t2 = t2.replace(o, '')
        t2 = re.sub(r'((?:^import .*\n)+)', lambda m: m.group(1) + o + (HB if f == 'OAI.M31.lean' else ''), t2, count=1, flags=re.M)
        print(f, 'options', k, 'calls', n, 'left', len(re.findall(r'\bdiag_bound\b', t2)), 'tokens', c, '->', golf.count(t2), rep)
        if len(sys.argv) > 1: t2 = re.sub(r'^import', 'import BoundOld\nimport', t2, count=1, flags=re.M)
        open(f, 'w', encoding='utf8', newline='\n').write(t2)
