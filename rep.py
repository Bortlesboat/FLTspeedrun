"""rep.py: how much would file-local abbreviations for repeated phrases save (rough upper bound)"""
import golf, collections, sys
from model import root
tot = 0; best = []
STOPS = {':=', 'by', '=>', 'theorem', 'lemma', 'def', 'variable', 'end', 'section', 'have', 'let', 'exact', 'refine', 'simp', 'rw', 'at', 'with', ';', '·', '|', 'fun', 'intro', 'apply', 'open', 'namespace', '|>.', '<|', '$', ',', ':', '←', '∀', '∃', 'using', 'from', 'only', '@[', 'convert', 'obtain', 'rcases', 'where', 'instance', 'abbrev', 'structure', 'calc', 'show', 'suffices', 'if', 'then', 'else', 'match', 'local', 'notation', 'noncomputable', 'set_option', 'in', 'simpa', '<;>', '=', '≤', '<', '≠', '∧', '∨', '→', '↔', '∈', '+', '-', '*', '/', '^', '•', '∘', '⁻¹'}
def balanced(s):
    st = []
    for x in s:
        if x in golf.OPEN: st.append(golf.OPEN[x])
        elif x in golf.CLOSE:
            if not st or st.pop() != x: return False
    return not st
for f in golf.files():
    ts = [t[3] for t in golf.ltoks(open(golf.PROOF + '/' + f, encoding='utf-8').read())]
    n = len(ts); c = collections.defaultdict(list)
    for L in range(3, 24):
        for i in range(n - L + 1):
            s = tuple(ts[i:i + L])
            if s[0] in STOPS or s[-1] in STOPS or s[0].startswith('.'): continue
            if s[0] in golf.CLOSE or s[-1] in golf.OPEN: continue
            c[s].append(i)
    cand = []
    for s, p in c.items():
        if len(p) < 3: continue
        if any(x in STOPS and not (x in ('=', '≤', '<', '+', '-', '*', '/', '^', '•', ',', ':', '∈', '→') ) for x in s): continue
        depth0 = [x for x in s if x in (',', ':')]
        if depth0 and s[0] not in golf.OPEN: continue
        if not balanced(s): continue
        k = 0; last = -99
        for i in p:
            if i >= last: k += 1; last = i + len(s)
        g = k * (len(s) - 1) - (len(s) + 4)
        if g > 3: cand.append((g, k, s, p))
    cand.sort(key=lambda z: (-z[0], z[2])); used = [False] * n; got = 0; m = 0
    for g, k, s, p in cand:
        q = 0
        for i in p:
            if not any(used[i:i + len(s)]): q += 1
        g2 = q * (len(s) - 1) - (len(s) + 4)
        if g2 <= 3: continue
        for i in p:
            if not any(used[i:i + len(s)]): used[i:i + len(s)] = [True] * len(s)
        got += g2; m += 1; best.append((g2, q, f, ' '.join(s)))
    tot += got
print('rough total', tot)
best.sort(key=lambda z: -z[0])
for g, k, f, s in best[:70]: print(g, k, f.split('/')[-1], s[:150])
