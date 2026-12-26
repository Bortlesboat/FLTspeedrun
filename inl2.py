"""inl2.py OUT DIR SECS FILE: for every place of FILE where a lemma from cand.json is used: the shortest text that does without
the lemma (its proof put there), each checked by Lean on its own.  One json line per place in OUT/<file>.jsonl."""
import collections, json, os, re, sys, threading, time, traceback
from concurrent.futures import ThreadPoolExecutor
import golf
from model import root
from p1 import ATOMS, write_name
import p2
from args import Scan, split, closed, ident
from inl import COMP, LISTS, plain, names, tactics, from_proof, readable, No

NAME = p2.NAME; TI = os.environ.get('TINFO', 'tinfo2'); MAXF = int(os.environ.get('MAXF', '26'))


def put(v, rest, zero=()):
    """a value where a name stood, with the projections that followed the name"""
    if not rest: return v if closed(v, zero) else '(' + v + ')'
    if re.fullmatch(r"(«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*)(\.(«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*|\d+))*", v) and v not in ATOMS: return v + rest
    if v[0] == '(' and Scan(v).op.get(0) == Scan(v).n - 1: return v + rest
    return '(' + v + ')' + rest


def subst(text, mp, zero=()):
    """replace the variables mp (name -> text) in a term or a tactic block"""
    if not mp: return text
    out = []; last = 0; ts = golf.ltoks(text); spots = p2.field_spots(text)
    for k, (a, b, c, s) in enumerate(ts):
        if s.startswith('.') or s in ATOMS or a in spots: continue
        m = NAME.match(s)
        if not m or root(s) not in mp: continue
        if k + 1 < len(ts) and ts[k + 1][3] == ':=' and k and ts[k - 1][3] in ('(', '{', ',', 'with'): continue      # a named argument or a field
        v = mp[root(s)]
        if v is None and not s[m.end():] and len(s) == m.end(): v = '_'
        if v is None or v == '_' and s[m.end():]: raise No('value of ' + s)
        out.append(text[last:a]); out.append(put(v, s[m.end():], zero)); last = b
    out.append(text[last:]); return ''.join(out)


def expand(text, nt, nu, changed, d=0):
    """write out the local notations in force at the lemma that mean something else (or nothing) at the place of use"""
    need = {k: v for k, v in nt.items() if nu.get(k, 0) != v or v is None or names(v) & changed}
    if not need or d > 6: return text
    ts = golf.ltoks(text); out = []; last = 0; skip = False
    for k, (a, b, c, s) in enumerate(ts):
        if skip: skip = False; continue
        two = s + ' ' + ts[k + 1][3] if k + 1 < len(ts) else ''; key = two if two in need else s if s in need else None
        if key is None: continue
        if need[key] is None: raise No('local notation with operands')
        v = expand(need[key], nt, nu, changed, d + 1); e = b
        if key == two: e = ts[k + 1][1]; skip = True
        out.append(text[last:a]); out.append(v if closed(v) else '(' + v + ')'); last = e
    out.append(text[last:]); return ''.join(out)


def strip_pi(S, val):
    """the statement S without its first variable or hypothesis (the value goes in for the variable); None if there is none in sight"""
    sc = Scan(S); ts = sc.ts; n = sc.n
    if not n: return None
    txt = lambda i, j: S[ts[i][0]:ts[j - 1][1]]; rest = lambda j: S[ts[j][0]:] if j < n else None
    def nm(t):
        if t == '_': return None
        if ident(t): return root(t)
        m = re.match(r"\(\s*(«[^»]*»|[^\W\d][\w'₀-₉]*)\s*:", t); return root(m[1]) if m else 0
    s = ts[0][3]
    if s == 'Q' and (sc.arg(0) or (0, 0))[1]:
        r = sc.arg(1); x = nm(txt(1, r[0]))
        if x == 0: return None
        B = rest(r[0]); return subst(B, {x: val}) if x else B
    if s == 'R' and (sc.arg(0) or (0, 0))[1]:
        r = sc.arg(1); x = nm(txt(1, r[0]))
        if x == 0: return None
        B = 'Q ' + rest(r[0]); return subst(B, {x: val}) if x else B
    if s == 'J' and n > 1 and ts[1][3] in ('OVal', 'Local', 'Q') and (sc.arg(0) or (0, 0))[1]:
        r = sc.arg(2); x = nm(txt(2, r[0]))
        if not x: return None
        if ts[1][3] == 'OVal': B = '0 < ' + txt(2, r[0]) + ' → ' + rest(r[0])
        else:
            q = sc.arg(r[0]); A = txt(r[0], q[0]); B = (txt(2, r[0]) + ' ∈ ' + A if ts[1][3] == 'Local' else A + ' ' + txt(2, r[0])) + ' → ' + rest(q[0])
        return subst(B, {x: val})
    if s == '∀':
        j = 1; bs = []
        while j < n and ts[j][3] not in (',', ':', '∈', '<', '>', '≤', '≥', '⊆'):
            e = sc.op[j] + 1 if ts[j][3] in golf.OPEN else j + 1; bs.append((j, e)); j = e
        if j >= n or ts[j][3] != ',' or not bs: return None
        a, e = bs[0]; g = [ts[i][3] for i in range(a, e)]; left = [S[ts[x][0]:ts[y - 1][1]] for x, y in bs[1:]]
        if len(g) == 1: x = g[0]
        else:
            inn = g[1:-1]; c = inn.index(':') if ':' in inn else len(inn)
            if g[0] == '[': x = '_'
            elif c == 1: x = inn[0]
            elif c > 1: x = inn[0]; left = [g[0] + ' ' + S[ts[a + 2][0]:ts[e - 1][1]]] + left
            else: return None
        B = S[ts[j + 1][0]:]; B = ('∀ ' + ' '.join(left) + ', ' + B) if left else B
        return subst(B, {root(x): val}) if x != '_' else B
    j = 0
    while j < n:
        t = ts[j][3]
        if t == '→': return S[ts[j + 1][0]:]
        if t in ('↔', ',', ':='): return None
        if t in ('OVal', 'Z') and t not in sc.zero: j += 1; continue
        r = sc.arg(j)
        if t == 'S' and r and r[1]: j = sc.arg(j + 1)[0]; continue
        if r is None: j += 1; continue
        if r[1]: return None
        j = r[0]
    return None


def lam(P):
    """(pattern of the first variable, body) of a function; pattern '_' if it has no name"""
    sc = Scan(P); ts = sc.ts; n = sc.n
    if n < 2: return None
    s = ts[0][3]; txt = lambda i, j: P[ts[i][0]:ts[j - 1][1]]
    key = 'J P' if s == 'J' and ts[1][3] == 'P' else s; r0 = sc.arg(0)
    if key in ('ν', 'μ', 'names', 'Local', 'J P') and r0 and r0[1]:
        k = 2 if key == 'J P' else 1; r = sc.arg(k)
        if key == 'J P': return '_', 'ν _ ν ' + P[ts[k][0]:]
        cnt = {'ν': 1, 'μ': 2, 'names': 3, 'Local': 1}[key]; e = r[0]; more = []
        # a shorter form of the same sign?
        q = sc.many(1, cnt)
        if q is None or q[0] >= n: return None
        for i in range(cnt - 1): z = sc.arg(e); more.append(txt(e, z[0])); e = z[0]
        body = P[ts[e][0]:]
        if key == 'Local': body = 'k ' + body
        for m in reversed(more): body = 'ν ' + m + ' ' + body
        return txt(1, r[0]), body
    if key == 'k': return '_', P[ts[1][0]:]
    if key == 'cap': return '_', 'k ' + P[ts[1][0]:]
    if key == 'fun':
        j = 1; bs = []
        while j < n and ts[j][3] not in ('=>', '|', ':'):
            if ts[j][3] in golf.OPEN: e = sc.op[j] + 1
            else: e = j + 1
            bs.append((j, e)); j = e
        if j >= n or ts[j][3] != '=>' or not bs: return None
        a, e = bs[0]; pat = txt(a, e); body = P[ts[j + 1][0]:]
        m = re.match(r"\(\s*(«[^»]*»|[^\W\d][\w'₀-₉]*)\s*:[^=]", pat)
        if m: pat = m[1]
        elif pat[0] == '{': return None
        return pat, ('fun ' + P[ts[bs[1][0]][0]:] if len(bs) > 1 else body)
    return None


def reindent(P, col):
    l = P.split('\n'); m = min([len(x) - len(x.lstrip()) for x in l[1:] if x.strip()], default=0)
    return '\n'.join([l[0]] + [' ' * (col + len(x) - len(x.lstrip()) - m) + x.lstrip() for x in l[1:]])


def rpats(s):
    """the patterns of rintro"""
    out = []; j = 0
    while j < len(s):
        if s[j].isspace(): j += 1; continue
        e = j; d = 0
        while e < len(s) and (d or not s[e].isspace()):
            d += s[e] in '([{⟨'; d -= s[e] in ')]}⟩'; e += 1
        out.append(s[j:e]); j = e
    return out


def all_proof(T, u, occ):
    """every way in which the finished proof applies T that can belong to this place"""
    norm = lambda x: ' '.join(str(x[3]).split()); args = u['args']; out = {}
    for o in occ:
        if all(i >= len(o) or args[i][4] or '?' in args[i][3] or norm(args[i]) == norm(o[i]) or args[i][1] == 3 for i in range(len(args))): out.setdefault(tuple(norm(x) for x in o if x[1] != 3), o)
    return list(out.values())[:5]


class Site:
    def __init__(self, w, c, base, T, u, a, b, nota, occ=()):
        self.occs = all_proof(T, u, occ) if occ else []; self.occ = self.occs[0] if len(self.occs) == 1 else None; self.w, self.c, self.T, self.u, self.nota = w, c, T, u, nota
        self.text = c['text']; self.a, self.b = a, b; self.steps = base['csteps']; self.zero = [k for k in nota if ' ' not in k]
        self.changed = set(); self.source()

    # ---- the arguments as they are written
    def source(self):
        """self.src: parameter -> text; self.order: False if the way the lemma is applied could not be read"""
        T = self.T; reg = self.text[self.a:self.b]; sc = Scan(reg, self.zero); ts = sc.ts; self.src = {}; self.read = False; n = plain(T['name']); last = n.split('.')[-1]
        def isT(s): cs = [plain(z) for z in COMP.findall(s)]; return bool(cs) and cs[-1] == last
        txt = lambda i, j: reg[ts[i][0]:ts[j - 1][1]] if j > i else ''
        def head(j):
            """(receiver or None, arguments, next token) of the application that begins at token j"""
            if j >= sc.n: return None
            s = ts[j][3]
            if s not in ATOMS and isT(s):
                cs = [plain(z) for z in COMP.findall(s)]; recv = None
                if len(cs) > 1 and '.'.join(cs) != n and not n.endswith('.' + '.'.join(cs)): recv = s[:s.rfind('.')]
                return recv, [], j + 1
            if s == '(' and j in sc.op:
                r = head(j + 1)
                return None if r is None or r[2] != sc.op[j] else (r[0], r[1], r[2] + 1)
            add = {'P': ['_', '_'], 'eK': ['_'], 'Res': ['..']}.get(s)
            if add:
                r = head(j + 1); return None if r is None else (r[0], r[1] + add, r[2])
            if s in ('V', 'X'):
                k = 2 if s == 'V' else 3; q = sc.many(j + 1, k)
                if q and q[0] < sc.n and isT(ts[q[0]][3]): return '(' + txt(j + 1, q[0]) + ')', [], q[0] + 1
                return None
            k = {'F': 1, 'G': 2, 'W': 3, 'w': 2}.get(s)
            if k:
                r = head(j + 1)
                if r is None: return None
                e = r[2]; xs = []
                for _ in range(k):
                    z = sc.arg(e)
                    if z is None: return None
                    xs.append(txt(e, z[0])); e = z[0]
                return r[0], r[1] + (['F ' + ' '.join(xs)] if s == 'w' else xs), e
            return None
        r = head(0)
        if r is None:                                    # x |>.lemma args,  x K lemma args
            for j in range(1, sc.n):
                if ts[j - 1][3] in ('|>', '|>.') and isT(ts[j][3]) or ts[j - 1][3] == 'K' and ts[j][3] not in ATOMS and isT(ts[j][3]) or ts[j][3] == '|>.' and j + 1 < sc.n and isT(ts[j + 1][3]):
                    q = j + 1 if ts[j][3] == '|>.' else j; e = q - 1 if ts[q - 1][3] in ('|>', '|>.', 'K') else q; r = ('(' + txt(0, e) + ')', [], q + 1); break
        if r is None: return
        more = sc.split(r[2])
        if more is None: return
        xs = r[1] + more; pr = T['params']; E = [i for i, p in enumerate(pr) if p[1] == 0]; args = self.u['args']; self.read = True
        if r[0] is not None:
            v = r[0][1:-1] if r[0][0] == '(' and Scan(r[0]).op.get(0) == Scan(r[0]).n - 1 else r[0]; h = None
            for i in E:
                if i < len(args) and plain(args[i][3]) == plain(v): h = i; break
            if h is None:
                pre = n.rsplit('.', 1)[0].split('.')[-1]                     # the namespace of the lemma is the head of the receiver's type
                h = next((i for i in E if plain(pr[i][2]).split(' ')[0].split('.')[-1] == pre or '.' + pre in ' ' + plain(pr[i][2]).split(' ')[0]), None)
            if h is None and E: h = E[0]
            if h is not None: self.src[h] = v; E = [i for i in E if i != h]
        pos = []
        for x in xs:
            m = re.match(r'\((«?[^\W\d][\w\']*»?)\s*:=\s*(.*)\)$', x, re.S)
            if m:
                for i, p in enumerate(pr):
                    if p[0] == plain(m[1]): self.src[i] = m[2]; E = [e for e in E if e != i]
            else: pos.append(x)
        for i, x in zip(E, pos):
            if x == '..': self.read = 'open'; break
            if x != '_': self.src[i] = x
            else: self.src.setdefault(i, None)

    def values(self, first):
        """header variable -> text"""
        T = self.T; args = self.u['args']; M = {}
        for i, p in enumerate(T['params'][:T['nh']]):
            v = args[i] if i < len(args) else None; o = self.occ[i] if self.occ and i < len(self.occ) else None; loc = pp = None
            if v is not None:
                if v[2] == 1: loc = write_name(v[3]) if not v[4] and re.match(r"[^\W\d][\w'₀-₉]*$", v[3]) else None
                elif not v[4] and '?' not in v[3] and '✝' not in v[3] and len(v[3]) < 160: pp = v[3]
            oc = readable(o) if o else None; s = self.src.get(i)
            c = [loc, s, pp, oc] if first == 0 else [loc, pp, s, oc] if first == 1 else [oc, loc, pp, s]
            c = [z for z in c if z]; M[p[0]] = c[0] if c else None
        return M

    def versions(self):
        """(lines or None, term or None, statement or None, arguments that are still to come)"""
        T = self.T; nh = T['nh']; pr = T['params']; by = T['by']; P0, S0 = T['P'], T['S']; H = T['H']; seen = set()
        given = [i for i in range(nh, len(pr)) if self.src.get(i)] if self.read else [i for i in range(nh, min(len(pr), len(self.u['args'])))]
        k = max(given) - nh + 1 if given else 0
        ex = [(self.src.get(nh + j) if self.read else None) or self.pretty(nh + j) for j in range(k)]
        bound = {plain(P0[x[0]:x[1]]).split('.')[0] for x in T['ids'] if x[3]}
        for first, self.occ in [(0, self.occ), (1, self.occ)] + [(2, o) for o in self.occs or [None]]:
            M = self.values(first)
            miss = [p for i, p in enumerate(pr[:nh]) if p[1] == 0 and M[p[0]] is None and i not in self.src and self.read != 'open' and i >= len(self.u['args'])]        # not given: a function is wanted here
            for hv in (0, 1):
                try: got = self.version(M, miss, ex, k, hv, bound)
                except No: got = []
                except (IndexError, AssertionError, KeyError, TypeError): got = []; self.trouble = traceback.format_exc()[-300:]
                for z in got:
                    key = json.dumps(z, ensure_ascii=False)
                    if key not in seen: seen.add(key); yield z

    def pretty(self, i):
        args = self.u['args']; v = args[i] if i < len(args) else None
        if v is None: return None
        if v[2] == 1: return write_name(v[3]) if not v[4] else None
        return v[3] if not v[4] and '?' not in v[3] and '✝' not in v[3] and len(v[3]) < 200 else None

    def version(self, M, miss, ex, k, hv, bound):
        T = self.T; by = T['by']; nh = T['nh']; H = {h[0]: h for h in T['H']}; mis = [p[0] for p in miss]
        mp = {n: v for n, v in M.items() if n not in mis}; changed = {n for n, v in mp.items() if v is None or plain(v) != n}
        P = expand(T['P'], T.get('nota', {}), self.nota, changed); S = expand(T['S'], T.get('nota', {}), self.nota, changed) if T['S'] else None
        mp = {n: v for n, v in mp.items() if n in changed}; pre = []
        if hv:                                           # hypotheses stay hypotheses
            ch = False
            for n, v in list(mp.items()):
                if v and H.get(n) and H[n][2] and not (ident(v) and '.' not in v): pre.append((write_name(n), v)); mp.pop(n); ch = True
            if not ch and not any(ex): return []
        hdr = set(mp) | set(mis); P1 = P
        if hdr & bound: P1 = self.freshen(P1, hdr & bound, names(P1) | set(mp))
        inval = {z for v in list(mp.values()) + ex if v for z in names(v)}; clash = bound & inval
        if clash: P1 = self.freshen(P1, clash, names(P1) | inval)
        used = names(P1) & set(mp); P1 = subst(P1, {n: v for n, v in mp.items() if n in used}, self.zero)
        try: S1 = subst(S, {n: v if v else '_' for n, v in mp.items()}, self.zero) if S else None
        except No: S1 = None
        full = S1; out = []; cut = S1
        for v in ex: cut = strip_pi(cut, v or '_') if cut else None
        Pw = P1; L = tactics(P1) if by else None; ok = True; pl = [('have', a, v) for a, v in pre]
        if by:
            pats = None; m = re.match(r'(intro|rintro)(?: +(.*))?$', L[0]); mode = None
            if m:
                mode = m[1]; pats = (split(m[2]) if mode == 'intro' else rpats(m[2])) if m[2] else ['_']
            if k and (not pats or len(pats) < k):
                if hv and not pats and all(ex):          # the proof takes them from the context
                    pl += [('have', '', v) for v in ex]; body = L
                else: ok = False; body = None
            elif k:
                mp2 = {}; body = L[1:]
                for v, p in zip(ex, pats):
                    if p == '_':
                        if hv and v: pl.append(('have', '', v))
                    elif ident(p):
                        if hv and v and not ident(v): pl.append(('have', p, v))
                        else: mp2[root(p)] = v
                    elif v: pl.append(('let' if mode == 'intro' else 'obtain', p, v))
                    else: ok = False
                left = pats[k:]
                if ok:
                    body = subst('\n'.join(body), mp2, self.zero).split('\n') if body else []
                    if left: body = [mode + ' ' + ' '.join(left)] + body
                    if not body: ok = False
            else: body = L
            if ok:
                body = [f"{w} {p + ' ' if p else ''}:= {v}" for w, p, v in pl] + body
                if mis: body = ['intro ' + ' '.join(write_name(z) for z in mis)] + body
                if cut and mis: cut = ''.join('Q ' + write_name(z) + ' ' for z in mis) + cut
                out.append((sum((x.split('\n') for x in body), []), None, cut, ''))
        else:
            B = P1; ok = True
            for j, v in enumerate(ex):
                z = lam(B)
                if z is None:
                    if all(ex[j:]):
                        xs = split(B, self.zero); tl = ' '.join(x if closed(x, self.zero) or i == len(ex[j:]) - 1 else '(' + x + ')' for i, x in enumerate(ex[j:]))
                        last = Scan(B, self.zero); opn = xs is None or '..' in xs or any((Scan(x, self.zero).arg(0) or (0, True))[1] for x in xs)
                        B = ('(' + B + ')' if opn else B) + ' ' + tl
                    else: ok = False
                    break
                p, rest = z
                if p == '_': B = rest
                elif ident(p):
                    if hv and v and not ident(v): pl.append(('have', p, v)); B = rest
                    else: B = subst(rest, {root(p): v}, self.zero)
                elif v: pl.append(('let', p, v)); B = rest
                else: ok = False; break
            if ok:
                if mis: B = ''.join('ν ' + write_name(z) + ' ' for z in mis) + B; cut = ''.join('Q ' + write_name(z) + ' ' for z in mis) + cut if cut else cut
                for w, p, v in reversed(pl): B = f"{w} {p + ' ' if p else ''}:= {v}\n{B}"
                out.append((None, B, cut, ''))
        if k and full and not hv and all(ex) and not mis:
            tl = ' '.join(x if closed(x, self.zero) or i == len(ex) - 1 else '(' + x + ')' for i, x in enumerate(ex)); out.append((tactics(Pw) if by else None, None if by else Pw, full, tl))
        return out

    def freshen(self, P, clash, taken):
        ren = {}
        for c in clash:
            for s in "₁₂₃₄₅₆₇₈₉":
                n = c.rstrip('₀₁₂₃₄₅₆₇₈₉') + s
                if n not in taken: ren[c] = n; taken = taken | {n}; break
        return subst(P, {k: write_name(v) for k, v in ren.items()})

    # ---- where the texts go
    def line(self, p): return self.text.rfind('\n', 0, p) + 1
    def col(self, p): return p - self.line(p)

    def forms(self):
        """[(cost, start, end, text)]"""
        t = self.text; a, b = self.a, self.b; T = self.T; out = []
        inside = [s for s in self.steps if s[0] <= a and b <= s[1]]
        ncol = max([self.col(s[0]) for s in inside if 'Tactic' in s[2] and 'tacticSeq' not in s[2]], default=2) + 2
        lcol = len(t[self.line(a):]) - len(t[self.line(a):].lstrip(' ')); ncol = max(ncol, lcol + 2) if inside else lcol + 4
        toks = golf.ltoks(t); k0 = next(k for k, z in enumerate(toks) if z[0] >= a); k1 = next(k for k in range(k0, len(toks)) if toks[k][1] >= b)
        prev = toks[k0 - 1][3] if k0 else ''; nxt = toks[k1 + 1][3] if k1 + 1 < len(toks) else ''; par = prev == '(' and nxt == ')'
        lst = self.inlist(toks, k0)
        if lst: out += self.listforms(toks, k0, k1, lst, inside)
        # `have h : type := lemma`: from where on the text can be replaced, and the step
        hs = None
        if prev == ':=':
            d = 0; k = k0 - 2; col = None
            while k >= 0:
                s = toks[k][3]
                if s in golf.CLOSE: d += 1
                elif s in golf.OPEN:
                    if not d: break
                    d -= 1
                elif not d and s == ':' and col is None: col = k
                elif not d and s in ('have', 'let'): hs = (toks[k][0], toks[col][0] if col is not None else toks[k0 - 1][0]); break
                elif not d and s in (':=', ';', 'by', '=>'): break
                k -= 1
        for L, Pt, S1, tail in self.versions():
            def term(col): return reindent(Pt, col) if L is None else 'by ' + L[0] if len(L) == 1 else 'by\n' + '\n'.join(' ' * col + x for x in L)
            X = term(ncol); S2 = ' '.join(S1.split()) if S1 else None; one = L is not None or '\n' not in X
            if tail:
                for y in (f'({X} : {S2}) {tail}', f"(show {S2} {'from ' if L is None else ''}{X}) {tail}"): out.append((a, b, '(' + y + ')' if not par and nxt not in ('',) else y)); out.append((a, b, y))
                continue
            for s in inside:                             # the whole step
                h = t[s[0]:a].strip()
                if s[1] == b and h in ('exact', 'apply', 'refine') and L is not None:
                    c = self.col(s[0]); out.append((s[0], s[1], '\n'.join([L[0]] + [' ' * c + x for x in L[1:]])))
            out.append((a, b, X)); out.append((a, b, '(' + X + ')'))
            if S2:
                sh = f"show {S2} {'from ' if L is None else ''}{X}"
                out.append((a, b, f'{X} : {S2}' if par else f'({X} : {S2})')); out.append((a, b, sh)); out.append((a, b, '(' + sh + ')'))
                if hs:
                    out.append((hs[1], b, f': {S2} := {X}'))
                    if L is not None and any(s[0] == hs[0] and s[1] == b for s in self.steps):
                        c = self.col(hs[0]); out.append((hs[1], b, f': {S2}\n' + '\n'.join(' ' * c + x for x in L)))
        old = golf.count(t); res = []; seen = set()
        for x, y, z in out:
            n = t[:x] + z + t[y:]
            if n in seen: continue
            seen.add(n)
            try: res.append((golf.count(n) - old, x, y, z))
            except Exception: pass
        res.sort(key=lambda z: z[0]); return res

    def inlist(self, toks, k0):
        """is the place inside the [ ] of simp, rw, ..? then (number of the opening bracket, head word)"""
        d = 0
        for k in range(k0 - 1, -1, -1):
            s = toks[k][3]
            if s in golf.CLOSE: d += 1
            elif s in golf.OPEN:
                if d: d -= 1; continue
                if s != '[': return None
                j = k - 1
                while j >= 0 and toks[j][3] in ('only', '*', '!', '?'): j -= 1
                w = toks[j][3].rstrip('!?') if j >= 0 else ''
                return (k, w) if w in LISTS or w in ('using', ']') else None
        return None

    def listforms(self, toks, k0, k1, lst, inside):
        t = self.text; T = self.T; k, w = lst; out = []; l = k0 - 1 if toks[k0 - 1][3] in ('←', '<-', '-') else k0
        if toks[k1 + 1][3] == ',': x, y = toks[l][0], toks[k1 + 2][0]
        elif toks[l - 1][3] == ',': x, y = toks[l - 1][0], toks[k1][1]
        else: x, y = toks[l][0], toks[k1][1]
        if toks[l - 1][3] == '[' and toks[k1 + 1][3] == ']':
            if w not in ('rw', 'erw', 'nth_rw', 'simp_rw', 'rwa'): out.append((toks[k][0], toks[k1 + 1][1], ''))
            for s in inside:                             # nothing else in the list: the step goes
                if t[s[0]:s[0] + len(w)] == w and s[1] >= toks[k1 + 1][1]:
                    e = s[1]
                    while e < len(t) and t[e].isspace(): e += 1
                    if e < len(t) and self.col(e) == self.col(s[0]): out.append((s[0], e, ''))
        else: out.append((x, y, ''))
        P = T['P']; hs = []; bound = {plain(P[z[0]:z[1]]).split('.')[0] for z in T['ids'] if z[3]}; hdr = {p[0] for p in T['params']}
        for z in T['ids']:
            s = P[z[0]:z[1]]
            if z[3] or not z[2] or plain(s).split('.')[0] in bound | hdr or s in hs: continue
            hs.append(s if '.' in s else z[2] if '«' not in z[2] else s)
        hs = [h for h in dict.fromkeys(hs) if h not in ('id',)]
        if 1 <= len(hs) <= 6:
            out.append((toks[l][0], toks[k1][1], ', '.join(hs)))
            if len(hs) > 1:
                for h in hs: out.append((toks[l][0], toks[k1][1], h))
        return out


def main():
    out, d, secs, rel = sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4]
    from tinfo2 import local_notations
    dot = rel.replace('/', '.'); os.makedirs(out, exist_ok=True); src = os.path.join(d, dot); src = src if os.path.exists(src) else os.path.join(golf.PROOF, rel)
    cand = json.load(open('cand.json', encoding='utf-8')); INFO = {}; short = collections.defaultdict(list)
    for f in os.listdir(TI):
        for x in json.load(open(TI + '/' + f, encoding='utf-8'))['decls']:
            if x['name'] in cand: INFO[x['name']] = x; short[plain(x['name']).split('.')[-1]].append(x['name'])
    t0 = time.time(); w = golf.Worker(rel, threads=int(os.environ.get('GOLF_THREADS', '3')), path=os.path.abspath(src)); log = open(os.path.join(out, dot + '.jsonl'), 'w', encoding='utf-8'); lk = threading.Lock(); st = collections.Counter()
    print(f"{rel} loaded {time.time()-t0:.0f}s", flush=True); LN = local_notations(w.cmds)
    own = {n: c['i'] for c in w.cmds for n in c['consts']}; todo = []
    for c in w.cmds:
        if not c['consts'] or c['errs']: continue
        ts = golf.ltoks(c['text']); hit = [(a, b, s, n) for a, b, q, s in ts if NAME.match(s) or s.startswith('.') for n in {n for z in COMP.findall(s) for n in short.get(plain(z), ())}]
        hit = [h for h in hit if own.get(h[3]) != c['i']]
        if hit: todo.append((c, hit))
    only = os.environ.get('ONLY')
    if only: todo = [(c, h) for c, h in todo if any(only in z[3] for z in h)]
    pool = ThreadPoolExecutor(int(os.environ.get('GOLF_JOBS', '4')))

    def tryit(c, x, y, z):
        try: return w.ask({'op': 'try', 'i': c['i'], 'text': c['text'][:x] + z + c['text'][y:], 'hb': 0, 'ms': 60000}).result(150)
        except Exception: return {'ok': False, 'why': 'stuck'}

    def one(item):
        c, hit = item
        if time.time() - t0 > secs or w.p.poll() is not None: return
        r = w.ask({'op': 'base', 'i': c['i'], 'text': c['text']}).result(900)
        if not r.get('ok'): st['base failed'] += 1; return
        raw = c['text'].encode('utf-8'); ch = {}; k = 0
        for j, x in enumerate(raw):
            if x & 0xC0 != 0x80: ch[j] = k; k += 1
        ch[len(raw)] = k; inv = {v: q for q, v in ch.items()}
        r['csteps'] = [(ch[s[0]], ch[s[1]], s[2]) for s in r['steps'] if s[0] in ch and s[1] in ch]
        ns = sorted({h[3] for h in hit}); o = w.ask({'op': 'occ', 'i': c['i'], 'names': ns, 'ms': 90000}).result(150).get('occ') or []
        OCC = {n: z for n, z in zip(ns, o) if isinstance(z, list)}
        u = w.ask({'op': 'uses', 'i': c['i'], 'spots': [[inv[a], [inv[b], n]] for a, b, s, n in hit]}).result(300)['uses']
        for (a, b, s, n), v in zip(hit, u):
            if not isinstance(v, dict): continue
            T = INFO[n]; x, y = ch[v['a']], ch[v['b']]; best = None; tried = 0; err = ''; cs = COMP.findall(s); sh = plain(n).split('.')[-1]; site = None
            if plain(cs[-1]) != sh:                      # a projection of the lemma in the same word
                j = max(i for i, z in enumerate(cs) if plain(z) == sh); p = 0
                for i in range(j + 1): p = s.index(cs[i], p) + len(cs[i])
                x, y = a, a + p; dotnext = True
            else: dotnext = False
            try:
                site = Site(w, c, r, T, v, x, y, LN[c['i']], OCC.get(n) or ()); site.trouble = ''; fs = site.forms(); err = site.trouble
                if dotnext: fs = [z for z in fs if z[3].startswith('(')]
            except Exception: fs = []; err = traceback.format_exc()[-400:]
            nf = len(fs); fs = [f for f in fs if f[0] < T['cost']][:MAXF]; ferr = []
            for i in range(0, len(fs), 4):
                part = fs[i:i + 4]; rs = list(pool.map(lambda f: tryit(c, f[1], f[2], f[3]), part)); tried += len(part)
                for f, q in zip(part, rs):
                    if q.get('ok'): best = f; break
                    ferr.append([f[3][:400], f[0], str(q.get('err') or q.get('why'))[:260]])
                if best: break
            st['sites'] += 1; st['done'] += bool(best)
            with lk:
                log.write(json.dumps({'T': n, 'U': c['consts'][0], 'i': c['i'], 'a': a, 'b': b, 'edit': best, 'tried': tried, 'err': err, 'forms': nf, 'first': [] if best else ferr, 'src': None if best or not site else {str(q): z for q, z in site.src.items()}, 'read': site.read if site else None,
                                      'occ': None if best or not site else [[z[0], z[1], z[3][:50], z[4]] for z in (site.occ or [])], 'u': None if best else [x, y, [[z[0], z[1], z[3][:60]] for z in v['args']]], 'pre': None if best else c['text'][max(0, x - 40):y + 25]}, ensure_ascii=False) + '\n'); log.flush()
        w.send({'op': 'forget', 'i': c['i']})
    with ThreadPoolExecutor(int(os.environ.get('GOLF_CMDS', '3'))) as ex:
        for f in [ex.submit(one, z) for z in todo]:
            try: f.result()
            except Exception: print('problem', traceback.format_exc()[-400:], flush=True)
    print(f"{rel} commands {len(todo)} places {st['sites']} worked {st['done']} in {time.time()-t0:.0f}s {dict(st)}", flush=True); w.close()


if __name__ == '__main__': main()
