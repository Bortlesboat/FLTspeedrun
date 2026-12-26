"""tryall.py: at every diag_bound call try By.bound and By.bounds first (hints as local facts); trace BAD where both fail"""
import re, os
FILES = ['OAI.M31.lean', 'OAI.M38.lean', 'OAI.M40.lean', 'OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast.lean']
def calls(t):
    """(start, end, scale, hints) of every diag_bound call"""
    for m in re.finditer(r"\bdiag_bound\s+([\w.«»₁₂']+)", t):
        e = m.end(); H = []
        k = re.compile(r'\s*\[').match(t, e)
        if k:
            i = k.end(); d = 0; st = i
            while True:
                c = t[i]
                if c in '([⟨': d += 1
                elif c == ']' and d == 0: H.append(t[st:i]); e = i + 1; break
                elif c in ')]⟩': d -= 1
                elif c == ',' and d == 0: H.append(t[st:i]); st = i + 1
                i += 1
        yield m.start(), e, m.group(1), [' '.join(h.split()) for h in H]
if __name__ == '__main__':
    for f in FILES:
        t = open('../best2/' + f, encoding='utf8').read(); out = []; p = 0; n = 0
        for a, b, s, H in calls(t):
            hs = ''.join(f'have := ({h}); ' for h in H); n += 1
            new = f'first | ({hs}exact By.bound) | ({hs}exact By.bounds) | (trace "BAD"; ' + ' '.join(t[a:b].split()) + ')'
            out.append(t[p:a] + new); p = b
        t = ''.join(out) + t[p:]
        t = re.sub(r'^import', 'import BoundOld\nimport', t, count=1, flags=re.M)
        open(f, 'w', encoding='utf8', newline='\n').write(t); print(f, n)
    open('files.txt', 'w', newline='\n').write('\n'.join(FILES) + '\n')
