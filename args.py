"""args.py: where an argument of an application ends, for texts with this project's notations"""
import os, re
import golf
from p1 import ATOMS
from model import root
NAME = re.compile(r"(«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*)")


def table():
    """atom (or 'J atom') -> [(number of operands, does the last one go on to the end)], longest first"""
    T = {}
    for l in open(os.path.join(golf.PROOF, 'FLT/Terms.lean'), encoding='utf-8'):
        m = re.match(r'notation(?::\w+)?\s+(.*?)\s*=>', l)
        if not m: continue
        w = re.findall(r'"[^"]*"|[^\s"]+', m[1])
        if not w[0].startswith('"'): continue           # infix
        k = 1; key = w[0].strip('"')
        if len(w) > 1 and w[1].startswith('"'): key += ' ' + w[1].strip('"'); k = 2
        ps = w[k:]
        if any(p.startswith('"') for p in ps): continue
        T.setdefault(key, []).append((len(ps), bool(ps) and not ps[-1].endswith(':arg')))
    for v in T.values(): v.sort(reverse=True)
    return T


TAB = table()
OPENW = {'fun', 'by', 'show', 'if', 'let', 'have', '∀', '∃', '∑', '∏', '∃!', '⋃', '⋂', '⨆', '⨅', '∫', 'match', 'calc', 'suffices', 'λ', 'do', '¬', '∫⁻', '∀ᶠ', '∃ᶠ'}


class Scan:
    def __init__(self, text, zero=()):
        """zero: atoms that a local notation gives a meaning without operands"""
        self.text = text; self.ts = golf.ltoks(text); self.n = len(self.ts); self.zero = set(zero); self.op = {}; st = []; self.memo = {}
        for j, t in enumerate(self.ts):
            if t[3] in golf.OPEN: st.append(j)
            elif t[3] in golf.CLOSE and st: self.op[st.pop()] = j

    def tail(self, j):
        ts = self.ts
        while j < self.n and ts[j][3].startswith('.') and len(ts[j][3]) > 1 and ts[j][3] != '..' and ts[j][0] == ts[j - 1][1]: j += 1
        return j

    def arg(self, j):
        """(end of the argument that begins at token j, True if it takes everything up to the end); None if none begins there"""
        if j >= self.n: return None
        if j in self.memo: return self.memo[j]
        self.memo[j] = None; ts = self.ts; s = ts[j][3]; r = None
        if s in golf.OPEN: r = (self.tail(self.op[j] + 1), False) if j in self.op else None
        elif s in ATOMS:
            if s in self.zero: r = (self.tail(j + 1), False)
            else:
                key = s; k = j + 1
                if s == 'J': r = (j + 1, False)
                if s == 'J' and k < self.n and 'J ' + ts[k][3] in TAB: key = 'J ' + ts[k][3]; k += 1
                for c, op in TAB.get(key, ()):
                    if c == 0: r = (k, False); break
                    e = self.many(k, c)
                    if e is not None: r = (self.n, True) if op or e[1] else e; break
        elif s in OPENW: r = (self.n, True)
        elif NAME.match(s) or s[0].isdigit() or s in ('_', '·', '?_', '⊤', '⊥', '∅') or s[0] == '"': r = (self.tail(j + 1), False)
        elif s in ('↑', '√', '⇑', '@', '𝓞', '𝓝', '#'): r = self.arg(j + 1)
        elif s.startswith('.') and len(s) > 1 and s != '..': r = (self.tail(j + 1), False)
        self.memo[j] = r; return r

    def many(self, j, c):
        for _ in range(c):
            r = self.arg(j)
            if r is None: return None
            j = r[0]
            if r[1]: return r if _ == c - 1 else None
        return j, False

    def split(self, j=0):
        """the texts of the arguments from token j on; None if something else stands there.  `F x` is an ordinary argument"""
        out = []; ts = self.ts
        while j < self.n:
            if ts[j][3] in ('<|', '$'): out.append(self.text[ts[j + 1][0]:].strip() if j + 1 < self.n else ''); return out
            if ts[j][3] == '..': out.append('..'); j += 1; continue
            r = self.arg(j)
            if r is None: return None
            out.append(self.text[ts[j][0]:ts[r[0] - 1][1]] if r[0] > j else ''); j = r[0]
        return out

    def closed(self):
        """is the whole text one argument that can stand anywhere without brackets?"""
        r = self.arg(0) if self.n else None
        return r is not None and r == (self.n, False)


def split(text, zero=()): return Scan(text, zero).split()


def closed(text, zero=()): return Scan(text, zero).closed()


def ident(s): return s not in ATOMS and bool(re.fullmatch(r"«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*", s))


if __name__ == '__main__':
    for t in ["hg.socketCharge_sparse P₁.key", "F x y z", "ν i g i j", "f F x y ν i b c", "(a b).c d", "mk a ha", "J L j v he", "fun x => y", "_ .. x", "a + b", "K x", "eK h", "G f x y", "w f g x", "J", "J OVal r x"]:
        print(repr(t), split(t), closed(t))
