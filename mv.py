"""mv.py: moves on whole steps of a proof (used by gdrun.py with GOLF_CLASS=mv).
  - a `have` that is used once goes into its use (its statement can often be left out there),
  - a pattern ⟨x, hx⟩ becomes one name with projections x = h.choose, hx = h.choose_spec (each one token),
  - names that can be `this`, steps that nothing needs, bullets.
The steps of a block are done from the last to the first, so the goal recorded before a step stays right."""
import itertools, os, re, sys, time, traceback
import golf, gd
from gd import Atom, Item, Seq, lex, cost, STAT, GAIN, POOL2

IDENT = re.compile(r"(«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*)$")
HEADN = re.compile(r"(«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*)")
from p1 import ATOMS
BYC = set(gd.BY)
STEPW = {'exact', 'refine', 'apply', 'use', 'have', 'let', 'obtain', 'refine_lift', 'convert', 'rcases', 'simpa', 'rw', 'simp', 'constructor', 'suffices', 'change', 'filter_upwards', 'exacts', 'cases', 'intro', 'rintro'}


def isname(s): return bool(s) and bool(IDENT.match(s)) and s not in ATOMS and s not in ('_', 'rfl', 'by', 'fun', 'show', 'from', 'have', 'let', 'with', 'at', 'using')
def rootof(s):
    m = HEADN.match(s or ''); return m[0] if m and s not in ATOMS else None


def A(text, ws=' '): return lex(text, ws)
def cp(x, ws=None): return Atom(x.ws if ws is None else ws, x.text, x.cost, x.seq, x.a, x.b)


# ---- writing a tree of steps with a fresh layout ------------------------------------------------------------------------
class Out:
    def __init__(self, col): self.s = []; self.ind = self.cur = col; self.last = ''
    def put(self, t):
        if not t: return
        self.s.append(t); k = t.rfind('\n')
        self.cur = self.cur + len(t) if k < 0 else len(t) - k - 1
        if k >= 0: self.ind = len(t[k + 1:]) - len(t[k + 1:].lstrip(' '))
        if t.strip(): self.last = t
    def nl(self, c):
        while self.s and self.s[-1] and self.s[-1].strip(' ') == '': self.s.pop()
        self.s.append('\n' + ' ' * c); self.ind = self.cur = c; self.last = ''
    def text(self): return ''.join(self.s)


def multi(q):
    if len(q.items) != 1: return True
    return any('\n' in (x.ws if k else '') or (x.seq and multi(x.seq)) or (x.text and '\n' in x.text) for k, x in enumerate(q.items[0].atoms))


def w_item(it, col, o):
    prev = ''; pb = -9
    for k, x in enumerate(it.atoms):
        ws = x.ws if k else ''
        if x.seq:
            q = x.seq; c0 = q.items[0].col + col - it.col
            if '\n' in ws and prev != '(' and c0 > col: o.nl(c0); w_seq(q, c0, o)          # as it was
            elif not multi(q) and '\n' not in ws: o.put(ws or ' '); w_item(q.items[0], o.cur, o)
            elif prev in ('·', '('): o.put('' if '\n' in ws else ws); w_seq(q, o.cur, o)
            else: c = o.ind + 2; o.nl(c); w_seq(q, c, o)
            prev = ' '; pb = -9; continue
        if k and '\n' in ws:
            if ws.strip(): o.put(ws)                    # a comment
            else: ind = len(ws) - ws.rfind('\n') - 1; o.nl(ind if it.col == 0 == col and it.top else max(col + ind - it.col, col + 1))
        else:
            if k and not ws and prev and x.a != pb and (gd.WORD_END.search(prev[-1]) and gd.WORD_START.match(x.text) or prev in ('·',)): ws = ' '
            o.put(ws)
        o.put(x.text); prev = x.text; pb = x.b if x.b >= 0 else -9


def w_seq(q, col, o):
    for k, it in enumerate(q.items):
        if k: o.nl(col)
        w_item(it, col, o)


Item.top = False


def text_of(items, col):
    o = Out(col); w_seq(Seq(items, 0, 0), col, o); return o.text()


def total(items): return sum(x.total() for x in items)


# ---- patterns ----------------------------------------------------------------------------------------------------------
class Bad(Exception): pass


def pat_at(at, k):
    """(pattern, end) of the pattern that begins at atom k: a name or a list of patterns"""
    if k >= len(at) or at[k].seq: raise Bad
    s = at[k].text
    if s in ('mk', 'receipt'):
        out = []; k += 1
        for _ in range(2 if s == 'mk' else 3): p, k = pat_at(at, k); out.append(p)
        return out, k
    if s == '⟨':
        out = []; k += 1
        if at[k].text == '⟩': return [], k + 1
        while True:
            p, k = pat_at(at, k); out.append(p)
            if k >= len(at) or at[k].seq: raise Bad
            if at[k].text == '⟩': return out, k + 1
            if at[k].text != ',': raise Bad
            k += 1
    if s in ('_', 'rfl') or isname(s): return s, k + 1
    raise Bad


def leaves(p): return [p] if isinstance(p, str) else [y for x in p for y in leaves(x)]


def show_pat(p):
    """the shortest text of a pattern as a term"""
    if isinstance(p, str): return p
    if len(p) < 2: return '⟨' + ', '.join(show_pat(x) for x in p) + '⟩'
    if len(p) == 2: return 'mk ' + show_pat(p[0]) + ' ' + show_pat(p[1])
    if len(p) == 3: return 'receipt ' + ' '.join(show_pat(x) for x in p)
    return 'receipt ' + show_pat(p[0]) + ' ' + show_pat(p[1]) + ' ' + show_pat(p[2:])


def flat(node):
    """two-by-two splits to flat tuples: [a, [b, c]] -> [a, b, c] for the shortest text"""
    if isinstance(node, str): return node
    l = [flat(x) for x in node]
    if len(l) == 2 and isinstance(l[1], list) and len(l[1]) >= 2: return [l[0]] + l[1]
    return l


def options(node, root=True):
    """[(pattern, {leaf name: text})]: every way to stop taking the pattern apart, from one name on"""
    if 'c' not in node: return [(node['n'], {})]
    ls = []
    def walk(z):
        if 'c' in z:
            for y in z['c']: walk(y)
        else: ls.append(z)
    walk(node); nm = [z['n'] for z in ls if z['n'] not in ('_', 'rfl')]; out = []
    if 'rfl' not in [z['n'] for z in ls]:
        name = nm[-1] if nm else '_'; k = len(node['p']); out.append((name, {z['n']: name + z['p'][k:] for z in ls if z['n'] != '_'}))
    subs = [options(y, False)[:4] for y in node['c']]
    for ch in itertools.islice(itertools.product(*subs), 24):
        mp = {}
        for _, m in ch: mp.update(m)
        out.append((flat([p for p, _ in ch]), mp))
    return out


def binds(it):
    """(names that the step binds, first and last atom of the place where it binds them, True if they hold only inside the step)"""
    at = it.atoms; w = at[0].text if at and not at[0].seq else None; t = lambda a: {x.text for x in a if not x.seq and x.text and isname(x.text)}; n = len(at)
    if w in ('have', 'let', 'obtain', 'suffices', 'set', 'replace'):
        d = 0; k = 1
        while k < n:
            x = at[k]
            if not x.seq:
                if x.text in golf.OPEN: d += 1
                elif x.text in golf.CLOSE: d -= 1
                elif d == 0 and x.text in (':', ':='): break
            k += 1
        if k == 1: return {'this'}, 1, 1, False
        if w != 'obtain' and not at[1].seq and isname(at[1].text): return {at[1].text}, 1, 2, False
        return t(at[1:k]), 1, k, False
    if w in ('next', 'case', "case'"):
        k = next((j for j, x in enumerate(at) if not x.seq and x.text == '=>'), n); return t(at[1:k]), 1, k, True
    if w in ('intro', 'rintro', 'ext', 'funext', 'rename_i', 'by_contra', 'by_contra!', 'contrapose!'): return t(at[1:]) | ({'this'} if w.startswith('by_contra') and n == 1 else set()), 1, n, False
    if w in ('by_cases', 'generalize', 'choose', 'by_cases!'):
        k = 1
        while k < n and not at[k].seq and at[k].text not in (':', 'using'): k += 1
        return t(at[1:k]) | (t(at[-1:]) if w == 'generalize' else set()), 1, k, False
    if w in ('rcases', 'cases', 'induction', 'filter_upwards', "cases'", "induction'"):
        k = next((j for j, x in enumerate(at) if not x.seq and x.text == 'with'), None)
        if k is not None and not any(x.seq for x in at[k:]): return t(at[k + 1:]), k + 1, n, False
    return set(), 0, 0, False


def rename(items, mp):
    """copies of the steps with the names mp (name -> text) replaced, as far as they are not bound again"""
    out = []; mp = dict(mp)
    def atoms(at, m):
        r = []
        for x in at:
            if x.seq:
                q = Seq(rename(x.seq.items, m), x.seq.a, x.seq.b); q.closes = x.seq.closes; q.end = getattr(x.seq, 'end', None); r.append(Atom(x.ws, None, 0, q, x.a, x.b)); continue
            h = rootof(x.text)
            if h in m:
                v = m[h]; rest = x.text[len(h):]
                if v is None: raise Bad
                if isinstance(v, str): r.append(Atom(x.ws, v + rest, 1, None, x.a, x.b))
                else: r += v(x, rest)
            else: r.append(x)
        return r
    for it in items:
        if not mp: out.append(it); continue
        b, lo, hi, inner = binds(it); m2 = {z: v for z, v in mp.items() if z not in b}
        if len(m2) == len(mp): na = atoms(it.atoms, mp)
        elif inner: na = atoms(it.atoms, m2)
        else: na = atoms(it.atoms[:lo], mp) + atoms(it.atoms[lo:hi], m2) + atoms(it.atoms[hi:], mp); mp = m2
        z = Item(it.sep, na, it.s, it.e, it.col, it.a, it.b); z.fresh = it.fresh; out.append(z)
    return out


def uses(items, h, chain=()):
    """[(chain)] of the places where h is used, up to where it is bound again; a chain is ((step, atom), ..) from outside in"""
    out = []
    for i, it in enumerate(items):
        b, lo, hi, inner = binds(it); re_ = h in b
        if re_ and inner: continue
        for k, x in enumerate(it.atoms):
            if x.seq: out += uses(x.seq.items, h, chain + ((i, k),))
            elif x.text and rootof(x.text) == h and not (re_ and lo <= k < hi): out.append(chain + ((i, k),))
        if re_: break
    return out


def edit_at(items, chain, fn):
    """copies of the steps where fn(steps, i, k) stands for the innermost list of steps of the chain"""
    (i, k), rest = chain[0], chain[1:]
    if not rest: return fn(items, i, k)
    it = items[i]; x = it.atoms[k]; q = Seq(edit_at(x.seq.items, rest, fn), x.seq.a, x.seq.b); q.closes = x.seq.closes; q.end = getattr(x.seq, 'end', None)
    na = it.atoms[:k] + [Atom(x.ws, None, 0, q, x.a, x.b)] + it.atoms[k + 1:]
    z = Item(it.sep, na, it.s, it.e, it.col, it.a, it.b); z.fresh = it.fresh
    return items[:i] + [z] + items[i + 1:]


def new_item(old, atoms, sep=None):
    z = Item(old.sep if sep is None else sep, atoms, old.s, old.e, old.col, old.a, old.b); return z


def parts(at):
    """a have/let/obtain step: (name or None, atoms of the pattern and binders, type atoms or None, value atoms or None)"""
    d = 0; colon = assign = None
    for k in range(1, len(at)):
        x = at[k]
        if x.seq: continue
        if x.text in golf.OPEN: d += 1
        elif x.text in golf.CLOSE: d -= 1
        elif d == 0 and x.text == ':' and colon is None: colon = k
        elif d == 0 and x.text == ':=': assign = k; break
        elif d == 0 and x.text == '|': raise Bad
    h = at[1:colon or assign or len(at)]
    ty = at[colon + 1:assign or len(at)] if colon else None; v = at[assign + 1:] if assign else None
    return (h[0].text if h and not h[0].seq and isname(h[0].text) else None if h else 'this'), h, ty, v


def opened(at):
    """may this list of atoms stand as an argument without brackets?"""
    n = [x for x in at]
    if len(n) == 1: return not n[0].seq and (n[0].text not in ATOMS or n[0].text in ('J',))
    if n[0].seq or n[-1].seq or n[0].text not in golf.OPEN: return False
    d = 0
    for k, x in enumerate(n):
        if x.seq: continue
        if x.text in golf.OPEN: d += 1
        elif x.text in golf.CLOSE:
            d -= 1
            if d == 0 and k < len(n) - 1: return False
    return True


class Mv(gd.Command):
    KEEP = 14

    def walk(self, t):
        super().walk(t); cut = set()                     # a symbol like ]] that belongs half to a block
        def go(l):
            for a, b, its in l:
                cut.add(a); cut.add(b)
                for x, sub in its: go(sub)
        go(self.seqs); out = []
        for z in self.toks:
            p = [c for c in range(z[0] + 1, z[1]) if c in cut] if z[1] - z[0] < 4 else []
            if p and z[3][0] in ')]}⟩': out += [(z[0], p[0], z[2], z[3][:p[0] - z[0]]), (p[0], z[1], 0, z[3][p[0] - z[0]:])]
            else: out.append(z)
        self.toks = out

    def seq(self, a, b, its):
        q = super().seq(a, b, its); q.end = q.items[-1].e; return q

    def render(self, sorry=False):
        it = Item('', self.top, None, None, 0, 0, 0); it.top = True; o = Out(0); w_item(it, 0, o); return o.text()

    def bytes(self, a):
        if not hasattr(self, 'inv'):
            self.inv = {}
            for j, k in enumerate(self.ch): self.inv.setdefault(k, j)
        return self.inv.get(a, 0)

    def run(self):
        self.base = {}
        for x in list(self.top):
            if x.seq: self.block(x.seq)
        return self.finish()

    # ---- checks
    def baseline(self, q):
        """(can steps of this block be tried alone, ms of the whole block)"""
        k = id(q)
        if k not in self.base:
            it = q.items[0]; ok = it.s is not None and q.end is not None and all(x.s is not None for x in q.items); ms = 0
            if ok:
                r = self.loc(it.s, q.end, it.col, text_of(q.items, it.col), 2000000, 240); ok = r['ok']; ms = r.get('ms', 0)
                if not ok: STAT['block unusable'] += 1
            self.base[k] = (ok, ms, q)
        return self.base[k][:2]

    def loc(self, s, e, col, text, hb, limit):
        STAT['local'] += 1; m = {'op': 'local', 'i': self.i, 's': s, 'e': e, 'text': ' ' * col + text, 'hb': int(hb)}
        with gd.SEM: r = gd.request(self.w, m, limit)
        STAT['local ms'] += r.get('ms', 0); return r

    def attempt(self, q, i, cands, kind):
        """cands: lists of steps that could stand for the steps from i on; the cheapest that works is put in"""
        old = total(q.items[i:]); seen = set(); L = []
        for c in cands:
            if not c: continue
            g = old - total(c)
            if g < 1: continue
            c = [new_item(c[0], c[0].atoms, q.items[i].sep)] + c[1:] if c[0].sep != q.items[i].sep else c
            L.append((g, len(L), c))
        L.sort(key=lambda z: (-z[0], z[1])); L = L[:self.KEEP]
        if not L: return False
        ok, ms = self.baseline(q); it = q.items[i]; jobs = []
        for g, _, c in L:
            if ok: t = text_of(c, it.col)
            else:
                save = q.items; q.items = q.items[:i] + c
                try: t = self.render()
                finally: q.items = save
            if t in seen: continue
            seen.add(t); jobs.append((g, c, t))
        def go(j):
            if self.left() <= 0: return False
            if ok: return self.loc(it.s, q.end, it.col, j[2], 30000 + 100 * ms, 15 + ms / 250)['ok']
            return self.full(j[2], 0)['ok']
        for a in range(0, len(jobs), 4):
            part = jobs[a:a + 4]; rs = list(POOL2.map(go, part)); STAT['try ' + kind] += len(part)
            for j, r in zip(part, rs):
                if r:
                    g, c, _ = j; self.set(q, 'items', q.items[:i] + c, kind, g); STAT['hit ' + kind] += 1; return True
        return False

    # ---- the moves
    def block(self, q):
        i = len(q.items) - 1
        while i >= 0:
            if self.left() <= 0: return
            if i < len(q.items):
                for x in reversed(q.items[i].atoms):
                    if x.seq: self.block(x.seq)
                try: self.step(q, i)
                except Bad: pass
                except Exception:
                    STAT['trouble'] += 1
                    if STAT['trouble'] < 6: print('trouble', self.c['consts'][:1], traceback.format_exc()[-500:], flush=True)
            i -= 1

    def step(self, q, i):
        it = q.items[i]; at = it.atoms; w = at[0].text if not at[0].seq else None
        if w == '·' and len(at) == 2 and at[1].seq: self.attempt(q, i, [at[1].seq.items + q.items[i + 1:]], 'bullet'); return
        if w in ('intro', 'rintro', 'rcases', 'have', 'let', 'obtain'):
            try: self.pattern(q, i, w)
            except Bad: pass
        if i >= len(q.items) or q.items[i].a != it.a: return
        w = q.items[i].atoms[0].text
        if w in ('have', 'let'):
            try: self.fold(q, i, w)
            except Bad: pass
        if i >= len(q.items) or q.items[i].a != it.a: return
        if q.items[i].atoms[0].text in ('have', 'let'):
            try: self.this(q, i)
            except Bad: pass
        if i < len(q.items) and q.items[i].a == it.a:
            for f in (self.by_exact, self.join):
                try: f(q, i)
                except Bad: pass

    def join(self, q, i):
        """two steps in one"""
        if i + 1 >= len(q.items): return
        x, y = q.items[i], q.items[i + 1]; a, b = x.atoms, y.atoms; rest = q.items[i + 2:]
        if a[0].seq or b[0].seq: return
        u, v = a[0].text, b[0].text; cs = []; tx = [z.text for z in a]; ty = [z.text for z in b]
        def out(at): cs.append([new_item(x, at)] + rest)
        if u == v and u in ('rw', 'unfold', 'intro', 'simp_rw', 'ext', 'funext', 'subst', 'rintro', 'erw', 'delta'):
            if '[' in tx and '[' in ty:
                def loc(t): k = len(t) - 1 - t[::-1].index(']'); return k, [z for z in t[k + 1:]]
                (ka, la), (kb, lb) = loc(tx), loc(ty)
                if la == lb and tx[1] == '[' and ty[1] == '[': out(a[:ka] + [cp(z) for z in A(',', '')] + [cp(b[2], ' ')] + b[3:])
            elif '[' not in tx and '[' not in ty and 'at' not in tx and 'at' not in ty: out(a + [cp(b[1], ' ')] + b[2:] if len(b) > 1 else a)
        if u in ('refine', 'apply', 'exact') and v in ('exact', 'refine', 'apply') and len(b) > 1:
            js = [k for k, z in enumerate(a) if z.text == 'J']; w = v
            for k in ([js[0]] if js else []) + ([len(a)] if u == 'apply' else []):
                at = a[1:k] + ([cp(b[1], a[k].ws if k < len(a) else ' ')] + b[2:]) + a[k + 1:]; out(A(w, '') + at)
                if len(b) > 2: at = a[1:k] + A('(', a[k].ws if k < len(a) else ' ') + [cp(b[1], '')] + b[2:] + A(')', '') + a[k + 1:]; out(A(w, '') + at)
                if len(b) > 2 and k == len(a): out(A(w, '') + a[1:k] + A('F') + [cp(b[1], ' ')] + b[2:]); out(A(w, '') + a[1:k] + A('<|') + [cp(b[1], ' ')] + b[2:])
        if u in ('refine', 'apply') and len(b) == 1 and v in BYC:
            js = [k for k, z in enumerate(a) if z.text == 'J']
            for k in ([js[0]] if js else []) + ([len(a)] if u == 'apply' else []):
                for f in ('exact', 'refine', 'apply'): out(A(f, '') + a[1:k] + A('By.' + v, a[k].ws if k < len(a) else ' ') + a[k + 1:])
        if u in ('rw', 'simp', 'simp_all', 'norm_num', 'push_cast', 'field_simp', 'simp_rw') and v == 'exact' and len(b) == 2:
            h = b[1].text
            if u == 'rw': out(A('rwa', '') + a[1:])
            if u == 'simp' and h and 'at' in tx and tx[tx.index('at') + 1:] == [h]: k = tx.index('at'); out(A('simpa', '') + a[1:k] + A('using ' + h))
            if u == 'simp' and 'at' not in tx: out(A('simpa', '') + a[1:] + A('using ' + h))
        if u == 'rw' and v in ('assumption', 'rfl') and len(b) == 1: out(A('rwa', '') + a[1:])
        if v in ('exact', 'refine', 'apply') and u == 'rw' and len(b) > 2 and tx[1] == '[' and tx[-1] == ']' and ',' not in tx:        # rw [h] exact x
            at = a[2:-1]; back = at[0].text in ('←', '<-'); at = at[1:] if back else at
            out(A(v, '') + [cp(at[0], ' ')] + at[1:] + ([] if back else A('.symm', '')) + A('▸') + [cp(b[1], ' ')] + b[2:])
        self.attempt(q, i, cs, 'join')

    def by_exact(self, q, i):
        """`by exact x` is x"""
        it = q.items[i]
        for k in reversed(range(1, len(it.atoms))):
            at = q.items[i].atoms
            if k < len(at) and at[k].seq and not at[k - 1].seq and at[k - 1].text == 'by' and len(at[k].seq.items) == 1:
                z = at[k].seq.items[0].atoms
                if len(z) > 1 and not z[0].seq and z[0].text == 'exact':
                    v = z[1:]; new = [cp(v[0], at[k - 1].ws)] + v[1:]; cs = [at[:k - 1] + new + at[k + 1:]]
                    if len(v) > 1: cs.append(at[:k - 1] + A('(', at[k - 1].ws) + [cp(v[0], '')] + v[1:] + A(')', '') + at[k + 1:])
                    self.attempt(q, i, [[new_item(q.items[i], c)] + q.items[i + 1:] for c in cs], 'by exact')

    # a pattern becomes one name
    def paths(self, pat, a=0, b=0, ty=0, s=None, k=0):
        m = {'op': 'paths', 'i': self.i, 'a': self.bytes(a), 'b': self.bytes(b), 'ty': ty, 'pat': pat, 's': 0 if s is None else s + 1, 'k': k}
        with gd.SEM: r = gd.request(self.w, m, 30)
        if not r.get('ok'): STAT['no paths'] += 1; raise Bad
        return r['tree']

    def pattern(self, q, i, w):
        it = q.items[i]; at = it.atoms; rest = q.items[i + 1:]
        if w in ('intro', 'rintro'):
            n = len(self.intro_args(at)) - 1
            while n >= 0:
                it = q.items[i]; at = it.atoms; ps = self.intro_args(at); p, a, e = ps[n]; n -= 1
                if p is None or isinstance(p, str): continue
                cs = []; others = any(isinstance(z, list) for j, (z, _, _) in enumerate(ps) if j != n + 1) or any(z is None for z, _, _ in ps)
                def put(txt, mp):
                    na = at[:a] + A(txt) + [cp(x) for x in at[e:]]
                    if w == 'rintro' and not others and '⟨' not in txt: na = A('intro', '') + na[1:]
                    cs.append([new_item(it, na)] + rename(q.items[i + 1:], mp))
                if len(leaves(p)) == 0:
                    if a == 1 and e == len(at) and i == len(q.items) - 1: cs.append([new_item(it, A('nofun', ''))])
                    self.attempt(q, i, cs, 'pattern ' + w); continue
                try:
                    tr = self.paths(p, s=it.s, k=n + 1) if it.s is not None and 'rfl' not in leaves(p) else None
                    for o, mp in options(tr) if tr else []: put(show_pat(o), mp)
                except Bad: pass
                if w == 'rintro': put(show_pat(p), {})
                self.attempt(q, i, cs, 'pattern ' + w)
            return
        if w == 'rcases':
            k = next((j for j, x in enumerate(at) if not x.seq and x.text == 'with'), None)
            if k is None: raise Bad
            p, e = pat_at(at, k + 1); val = at[1:k]; ty = None; pf = None
            if e != len(at) or any(not x.seq and x.text == ',' and self.level(val, j) == 0 for j, x in enumerate(val)): raise Bad
        else:
            p, e = pat_at(at, 1); nm, h, ty, val = parts(at)
            if e != 1 + len(h): raise Bad
        if isinstance(p, str): raise Bad
        ls = leaves(p); cs = []
        if not ls:
            if val is not None and ty is None: cs.append([new_item(it, A('cases', '') + [cp(val[0], ' ')] + val[1:])] + rest); self.attempt(q, i, cs, 'pattern ' + w)
            return
        tail = ([A(':')[0]] + ty if ty is not None else []) + ([A(':=')[0]] + [cp(val[0], ' ')] + val[1:] if val is not None else [])
        try:
            if 'rfl' in ls: raise Bad
            if ty is not None: tr = self.paths(p, ty[0].a, ty[-1].b, 1)
            else: tr = self.paths(p, val[0].a, val[-1].b)
            for o, mp in options(tr):
                if isinstance(o, str):
                    if ty is None and len(val) == 1 and not val[0].seq and isname(rootof(val[0].text) or ''):       # the parts of a hypothesis
                        v = val[0].text; cs.append(rename(rest, {z: v + t[len(o):] for z, t in mp.items()}))
                    used = [z for z in mp if uses(rest, z)]; free = not uses(rest, 'this') or self.before(rest, used)
                    for kw in (('have', 'let') if w != 'have' else ('have',)):
                        if free: cs.append([new_item(it, A(kw, '') + tail)] + rename(rest, {z: 'this' + t[len(o):] for z, t in mp.items()}))
                        cs.append([new_item(it, A(kw, '') + A(o if o != '_' else 'this') + tail)] + rename(rest, mp))
                else: cs.append([new_item(it, A('let', '') + A(show_pat(o)) + tail)] + rename(rest, mp))
        except Bad: pass
        if w != 'let': cs.append([new_item(it, A('let', '') + A(show_pat(p)) + tail)] + rest)
        self.attempt(q, i, cs, 'pattern ' + w)

    def intro_args(self, at):
        """[(pattern or None, begin, end)] of the arguments of intro"""
        out = []; k = 1
        while k < len(at):
            try: p, e = pat_at(at, k)
            except Bad:
                if at[k].seq: raise
                p = None; e = k + 1
                if at[k].text in golf.OPEN:
                    d = 1
                    while e < len(at) and d:
                        if not at[e].seq: d += at[e].text in golf.OPEN; d -= at[e].text in golf.CLOSE
                        e += 1
            out.append((p, k, e)); k = e
        return out

    def before(self, rest, names):
        """are all uses of the names in front of the first step that binds `this`, and is no older `this` used?"""
        for j, it in enumerate(rest):
            if 'this' in binds(it)[0]:
                if any(uses(rest[:j + 1], 'this')): return False
                return all(len(uses(rest, n)) == len(uses(rest[:j + 1], n)) for n in names)
        return not uses(rest, 'this')

    @staticmethod
    def level(at, j):
        d = 0
        for x in at[:j]:
            if x.seq: continue
            if x.text in golf.OPEN: d += 1
            elif x.text in golf.CLOSE: d -= 1
        return d

    def proof_steps(self, q, i):
        """the steps behind `have h : S` that prove S"""
        if i + 1 >= len(q.items): return None
        m = self.tail(q, i + 1); return None if m is None or m >= len(q.items) - 1 else m

    def fold(self, q, i, w):
        """a have (or let) used once goes into its use"""
        it = q.items[i]; nm, h, ty, val = parts(it.atoms)
        if nm is None: raise Bad
        binders = h[1:] if h else []; pf = None; rest = q.items[i + 1:]
        if val is None:
            m = self.proof_steps(q, i)
            if m is None: raise Bad
            pf = q.items[i + 1:m + 1]; rest = q.items[m + 1:]
        elif len(val) == 2 and val[0].text == 'by' and val[1].seq: pf = val[1].seq.items
        if not rest: raise Bad
        us = uses(rest, nm)
        if not us: self.attempt(q, i, [rest], 'unused have'); return
        names = []
        for x in binders:
            if x.seq or not (isname(x.text or '') or x.text == '_'): names = None; break
            names.append(x.text)
        if binders and names is None:                   # typed binders: only the names count
            names = self.binder_names(binders)
            if names is None: raise Bad
        lamb = lambda: [y for n in names for y in A('ν ' + n)]
        def val_atoms(ws=' '):
            v = (A('by') + [Atom(' ', None, 0, Seq(pf, 0, 0))] if pf is not None else [cp(val[0], ' ')] + val[1:]); v = lamb() + v; return [cp(v[0], ws)] + v[1:]
        one = pf is not None and len(pf) == 1 and len(pf[0].atoms) == 1 and not pf[0].atoms[0].seq and pf[0].atoms[0].text in BYC and not names
        styp = ty is not None and not binders
        S = lambda: [cp(ty[0], ' ')] + ty[1:]
        if len(us) > 1:
            if ty is None and pf is None and not names and len(us) <= 8:
                def sub(par):
                    def f(x, suf):
                        if suf and len(val) == 1 and not val[0].seq and isname(rootof(val[0].text) or ''): return [Atom(x.ws, val[0].text + suf, 1)]
                        if (len(val) == 1 or opened(val) or not par) and not suf: return [cp(val[0], x.ws)] + val[1:]
                        return A('(', x.ws) + [cp(val[0], '')] + val[1:] + A(')' + suf, '')
                    return f
                self.attempt(q, i, [rename(rest, {nm: sub(1)}), rename(rest, {nm: sub(0)})], 'have small')
            return
        ch = us[0]; cs = []
        def spot(items, j, k): return items[j].atoms[k].text[len(nm):]
        inner = rest
        for a, b in ch[:-1]: inner = inner[a].atoms[b].seq.items
        j, k = ch[-1]; st = inner[j]; suf = st.atoms[k].text[len(nm):]; head = st.atoms[0].text if not st.atoms[0].seq else None
        prev = st.atoms[k - 1].text if k else None; nxt = st.atoms[k + 1].text if k + 1 < len(st.atoms) else None
        if prev == 'at' or (k and any(not x.seq and x.text == 'at' and self.level(st.atoms, z) == self.level(st.atoms, k) for z, x in enumerate(st.atoms[:k]))): raise Bad
        ws = st.atoms[k].ws if k else ''
        def put(new, after=None, end=None, first=None):
            """the use replaced by atoms, further steps behind it or at the end of its block"""
            def fn(items, a, b):
                o = items[a]; na = o.atoms[:b] + new + [cp(x) for x in o.atoms[b + 1:]]
                if first: na = A(first, '') + na[1:]
                z = new_item(o, na); r = items[:a] + group([z] + (relay(after, o) if after else []), o.e) + items[a + 1:]
                return r[:-1] + group([new_item(r[-1], r[-1].atoms)] + relay(end, items[-1]), r[-1].e) if end else r
            cs.append(edit_at(rest, ch, fn))
        def swap(steps):
            def fn(items, a, b): z = relay(steps, items[a]); z[0].sep = items[a].sep; return items[:a] + group(z, items[a].e) + items[a + 1:]
            cs.append(edit_at(rest, ch, fn))
        intro = [new_item(it, A('intro', '') + [y for n in names for y in A(n)])] if names else []
        if suf:
            v = val_atoms('')
            if pf is None and len(val) == 1 and not val[0].seq and not names and isname(rootof(val[0].text) or ''): put([Atom(ws, val[0].text + suf, 1)])
            if pf is None: put(A('(', ws) + v + A(')' + suf, ''))
            if suf in ('.1', '.2') and pf is None and not names:
                xs = self.two(val)
                if xs: put(A('J ' + ('mk' if suf == '.1' else 'receipt'), ws) + [cp(xs[0][0], ' ')] + xs[0][1:] + [cp(xs[1][0], ' ')] + xs[1][1:])
            if styp:
                put(A('(', ws) + v + A(':') + S() + A(')' + suf, ''))
                put(A('(show', ws) + S() + (A('from') if pf is None else []) + val_atoms() + A(')' + suf, ''))
        else:
            v = val_atoms(ws)
            if one: put(A('By.' + pf[0].atoms[0].text, ws))
            put(v)
            if not opened(v): put(A('(', ws) + val_atoms('') + A(')', ''))
            if styp:
                put(A('show', ws) + S() + (A('from') if pf is None else []) + val_atoms())
                put(A('(show', ws) + S() + (A('from') if pf is None else []) + val_atoms() + A(')', ''))
                put(A('(', ws) + val_atoms('') + A(':') + S() + A(')', ''))
                put(A('T', ws) + self.arg(val_atoms()) + self.arg(S()))
            if pf is not None:
                if len(st.atoms) == 2 and k == 1 and head in ('exact', 'apply', 'refine'): swap(intro + pf)
                f = 'refine' if head == 'exact' else None
                if head in STEPW:
                    put(A('J', ws), after=intro + pf, first=f); put(A('J', ws), end=intro + pf, first=f)
                    if head in ('exact', 'refine', 'apply') and k == len(st.atoms) - 1 and k > 1 and prev not in ('<|', '←', '▸') and prev not in ATOMS:      # apply foo: the rest are new goals
                        def fn(items, a, b):
                            o = items[a]; z = new_item(o, A('apply', '') + o.atoms[1:b]); return items[:a] + group([z] + relay(intro + pf, o), o.e) + items[a + 1:]
                        cs.append(edit_at(rest, ch, fn))
            # the use is the whole value of another have, obtain, rcases
            if styp and head in ('have', 'let', 'obtain') and prev == ':=' and k == len(st.atoms) - 1:
                try: n2, h2, t2, v2 = parts(st.atoms)
                except Bad: t2 = 0
                if t2 is None:
                    pre = st.atoms[:1 + len(h2)]
                    if pf is not None:
                        def fn(items, a, b): z = new_item(items[a], pre + A(':') + S()); return items[:a] + [z] + relay(pf, items[a]) + items[a + 1:]          # the steps of pf keep their own states
                        cs.append(edit_at(rest, ch, fn))
                        def fn(items, a, b): return items[:a] + [new_item(items[a], pre + A(':') + S() + A(':=') + val_atoms())] + items[a + 1:]
                        cs.append(edit_at(rest, ch, fn))
            if head == 'rcases' and k == 1 and nxt == 'with':
                def fn(items, a, b):
                    z = new_item(items[a], A('obtain', '') + items[a].atoms[3:] + (A(':') + S() if styp and pf is not None else A(':=') + val_atoms()))
                    return items[:a] + [z] + (relay(pf, items[a]) if styp and pf is not None else []) + items[a + 1:]
                cs.append(edit_at(rest, ch, fn))
        self.attempt(q, i, cs, 'fold ' + ('typed' if ty is not None else 'plain'))

    def arg(self, at):
        return at if opened(at) else A('(') + [cp(at[0], '')] + at[1:] + A(')', '')

    def two(self, val):
        """the value as a function name and one argument"""
        if len(val) < 2 or val[0].seq or not isname(rootof(val[0].text) or '') or not opened(val[1:]): return None
        return val[:1], val[1:]

    def binder_names(self, at):
        out = []; k = 0
        while k < len(at):
            x = at[k]
            if x.seq: return None
            if isname(x.text) or x.text == '_': out.append(x.text); k += 1; continue
            if x.text != '(': return None
            k += 1; got = False
            while k < len(at) and not at[k].seq and (isname(at[k].text) or at[k].text == '_'): out.append(at[k].text); k += 1; got = True
            d = 1
            while k < len(at) and d:
                if not at[k].seq: d += at[k].text in golf.OPEN; d -= at[k].text in golf.CLOSE
                k += 1
            if not got: return None
        return out

    def this(self, q, i):
        """call it `this`"""
        it = q.items[i]; at = it.atoms
        if len(at) < 3 or at[1].seq or not isname(at[1].text) or at[1].text == 'this' or at[2].seq or at[2].text not in (':', ':='): return
        nm = at[1].text; rest = q.items[i + 1:]
        if not uses(rest, nm) or not self.before(rest, [nm]): return
        val = parts(at)[3]
        self.attempt(q, i, [[new_item(it, [at[0]] + at[2:])] + rename(rest, {nm: 'this'})], 'this')


def cost_atoms(at): return sum(x.total() for x in at)


def group(steps, e):
    """several steps for one: the recorded state belongs to the last of them"""
    for z in steps[:-1]: z.e = None
    steps[-1].e = e; return steps


def relay(steps, at):
    """steps for the place of the step `at`"""
    out = []
    for s in steps: z = new_item(s, s.atoms, at.sep if '\n' in at.sep else '\n'); out.append(z)
    return out
