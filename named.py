"""named.py: (last component of a function, name) for every `f .. (name := ..)` in the project"""
import golf, model
from model import root
STOP = {'by', 'exact', 'refine', 'apply', 'rw', 'simp', 'have', 'fun', '=>', ':=', ',', '<|', '|>.', '$', 'at', 'with', 'from', 'show', 'let', 'if', 'then', 'else', 'do', 'return', ';', '·', '|', '=', '<', '>', '≤', '≥', '∈', '∀', '∃', '+', '-', '*', '/', '^', '←', '↔', '→', '∧', '∨', '¬', '@[', 'in', 'of', 'using', 'only'}


def named(skip=None):
    """pairs from all files, or from all files but one"""
    if not CACHE: scan()
    return set().union(*(v for f, v in CACHE.items() if f != skip))


CACHE = {}


def scan():
    n = 0
    for f in golf.files():
        out = CACHE[f] = set()
        ts = golf.ltoks(open(golf.PROOF + '/' + f, encoding='utf-8').read()); st = []; op = {}
        for j, t in enumerate(ts):
            if t[3] in golf.OPEN: st.append(j)
            elif t[3] in golf.CLOSE and st: op[j] = st.pop()
        for j in range(len(ts) - 2):
            if ts[j][3] == '(' and ts[j + 2][3] == ':=' and root(ts[j + 1][3]):
                nm = root(ts[j + 1][3]); k = j - 1; n += 1
                while k >= 0 and j - k < 200:
                    s = ts[k][3]
                    if s in golf.CLOSE and k in op: k = op[k] - 1; continue
                    if s in STOP or s in golf.OPEN: break
                    if root(s) or s.startswith('.'): out.add((s.split('.')[-1].strip('«»'), nm))
                    k -= 1



def with_at():
    """last components of names written with @ or explicit universes: their arguments must keep their order"""
    out = set()
    for f in golf.files():
        ts = golf.ltoks(open(golf.PROOF + '/' + f, encoding='utf-8').read())
        for a, b in zip(ts, ts[1:]):
            if a[3] == '@' and root(b[3]) and a[1] == b[0]: out.add(b[3].split('.')[-1].strip('«»'))
            if b[3] == '.{' and root(a[3]): out.add(a[3].split('.')[-1].strip('«»'))
    return out


if __name__ == '__main__':
    y = with_at(); print(len(y), sorted(y)[:100])
    x = named(); print(len(x)); print(sorted(x)[:80])
