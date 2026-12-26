"""p2.py: write a file again with every distinct variable declared once.

Input: the text, the commands (golf.Worker or the ctx files) and what p1.py found out about every
declaration.  A `Slot` is one variable of the new file.  Every declaration maps its binders to slots or
keeps them in its header."""
import collections, json, os, re, sys
import golf, align, model
from model import root, BR
from p1 import ATOMS, write_name

NAME = re.compile(r"«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*")
SUB = '₁₂₃₄₅₆₇₈₉'


def cost(text):
    return golf.count(text) if text else 0


class Item:
    __slots__ = ('j', 'kind', 'name', 'src', 'ty', 'typed', 'raw', 'o', 'u', 'key', 'deps', 'refs', 'refs0', 'forced', 'own', 'owner', 'canon', 'ment', 'tk', 'refd', 'n')


class Slot:
    __slots__ = ('id', 'kinds', 'key', 'ty', 'pos', 'end', 'fixed', 'names', 'uid', 'name', 'deps', 'free', 'uses', 'tk', 'orig')

    def kind(self, i):
        k = self.kinds[0][1]
        for c, z in self.kinds:
            if c <= i: k = z
        return k


def split_refs(text, env):
    """text as pieces: strings and (item, suffix) for the names in env"""
    out = []; last = 0
    for a, b, c, s in golf.ltoks(text):
        if s.startswith('.') or s in ATOMS: continue
        m = NAME.match(s)
        if not m: continue
        r = root(s)
        if r in env:
            out.append(text[last:a]); out.append((env[r], s[m.end():])); last = b
    out.append(text[last:])
    return out


ARITY = {'ν': (2, 1), 'μ': (3, 2, 1), 'names': (4, 3, 2, 1), 'k': (1,), 'Q': (2, 1), 'E': (2, 1), 'tail': (3, 2, 1), 'S': (2, 1), 'fee': (2,), 'F': (2,), 'G': (3, 2),
         'W': (4, 3), 'V': (3,), 'X': (4, 3), 'w': (3,), 'P': (1,), 'p': (2,), 'mk': (2,), 'receipt': (3,), 'B': (2,), 'M': (2,), 'C': (2,), 'T': (2,), 'Res': (1,), 'u': (1,),
         'eK': (1,), 'cap': (1,), 'Local': (2,), 'L': (4,), 'R': (3,), 'K': (1,), 'OVal': (1,), 'Z': (1,)}
ARITYJ = {'Local': (3,), 'B': (1,), 'C': (2,), 'OVal': (2,), 'P': (2,), 'V': (2,), 'w': (2,), 'k': (1,), 'M': (1,), 'mk': (2,), 'receipt': (2,), 'E': (2,), 'Q': (3,), 'F': (2,),
          'W': (2,), 'G': (2,), 'T': (1,), 'X': (1,)}


KEYW = set('''by from show exact apply using then else if in at with have let refine rw simp simpa fun only calc suffices change rwa simp_all linarith nlinarith
grind norm_num convert obtain rcases use exists left right constructor intro rintro cases induction refine' apply' exact_mod_cast omega positivity theorem lemma def
abbrev instance structure where return do match nth_rw unfold dsimp field_simp ring_nf push_cast erw replace specialize set generalize subst'''.split())


def field_spots(text):
    """offsets of the names that a notation uses as the name of a field: V f x name, X f x y name, J V x name, x K name y"""
    ts = golf.ltoks(text); n = len(ts); st = []; op = {}; out = set(); memo = {}
    for j, t in enumerate(ts):
        if t[3] in golf.OPEN: st.append(j)
        elif t[3] in golf.CLOSE and st: op[st.pop()] = j
    def ident(j): return j < n and ts[j][3] not in ATOMS and bool(NAME.match(ts[j][3]))
    def tail(j):                                        # projections written directly after a term
        while j < n and ts[j][3].startswith('.') and len(ts[j][3]) > 1 and ts[j][0] == ts[j - 1][1]: j += 1
        return j
    def many(j, c):
        for _ in range(c):
            j = arg(j)
            if j is None: return None
        return j
    def arg(j):
        if j >= n: return None
        if j in memo: return memo[j]
        memo[j] = None; s = ts[j][3]; r = None
        if s in op and False: pass
        if s in golf.OPEN: r = tail(op[j] + 1) if j in op else None
        elif s in ATOMS:
            if s == 'J':
                r = j + 1
                if j + 1 < n and ts[j + 1][3] in ARITYJ:
                    for c in ARITYJ[ts[j + 1][3]]:
                        e = many(j + 2, c)
                        if e is not None: r = e; break
            else:
                for c in ARITY.get(s, ()):
                    e = many(j + 1, c)
                    if e is not None: r = e; break
        elif ident(j) or s[0].isdigit() or s in ('_', '·', '?_', '..') or s[0] == '"': r = tail(j + 1)
        elif s in ('↑', '√', '⇑', '¬', '@', '-'): r = arg(j + 1)
        elif s.startswith('.') and len(s) > 1: r = j + 1
        memo[j] = r; return r
    for j, t in enumerate(ts):
        s = t[3]
        if s in ('V', 'X') and not (j and ts[j - 1][3] == 'J' and s == 'X'):
            c = {'V': 2, 'X': 3}[s]; e = many(j + 1, 1 if s == 'V' and j and ts[j - 1][3] == 'J' else c)
            if e is not None and ident(e): out.add(ts[e][0])
        elif s == 'K' and j and ident(j + 1):           # only between two terms; in front of a term it says that the term is 0
            z = ts[j - 1][3]
            if z in golf.CLOSE or z[0].isdigit() or z in ('J', '_', '..') or z[0] in '.«"' or z not in ATOMS and z not in KEYW and NAME.match(z): out.add(ts[j + 1][0])
    return out


def key_of(pp, env):
    """a printed type as tokens, names of env as (item, suffix), universe names dropped"""
    out = []
    for a, b, c, s in golf.ltoks(pp):
        if s.startswith('.') or s in ATOMS: out.append(s); continue
        r = root(s)
        if r and re.match(r'u_\d+$', r): out.append('u_*'); continue
        if r in env: out.append((env[r], s[NAME.match(s).end():])); continue
        out.append(s)
    return tuple(out)


class Plan:
    def __init__(self, F, p1, opts):
        self.F = F; self.p1 = {r['i']: r for r in p1}; self.opts = opts
        self.at_names = opts.get('at', set())           # constants written with @ or explicit universes
        self.named = opts.get('named', set())           # (last component of the function, argument name)
        self.mode = opts.get('mode', {})                # command -> 1: everything in the header, 2: as it was
        self.nohoist = opts.get('nohoist', set())
        self.keepsec = opts.get('keepsec', set())
        self.slots = {}; self.next = 0; self.seq = 0; self.map = {}; self.items = {}
        self.log = collections.Counter()

    # ---------------------------------------------------------------- what stays as it is
    def origin(self, u):
        while getattr(self.F.vars[u], 'old', None): u = self.F.vars[u].old
        return u

    def prepare(self):
        F = self.F
        self.bycmd = {x.i: x for x in F.cmds}
        self.defs = collections.defaultdict(list)       # last component of a constant -> commands declaring it
        for x in F.cmds:
            for c in x.info.get('consts', []):
                self.defs[c.split('.')[-1].strip('«»')].append(x.i)
        forced = set()
        self.ok = {}
        for x in F.cmds:
            if x.decl:
                r = self.p1.get(x.i); m = self.mode.get(x.i, 0)
                last = {c.split('.')[-1].strip('«»') for c in x.info.get('consts', [])}
                if r and r['ok'] and m < 2 and not (last & self.at_names):
                    it = self.make_items(x, r)
                    if it is not None:
                        self.items[x.i] = it; self.ok[x.i] = r
                        forced |= {t.u for t in it if t.forced}
                        self.log['ok'] += 1
                        continue
                self.log['kept'] += 1
                forced |= self.whole(x, r)
            elif x.word == 'local notation' or x.word in model.NOTA:
                forced |= x.pins
            elif x.word in ('include', 'omit') or (x.word not in ('variable', 'section', 'end', 'open', 'namespace') and x.vars):
                rs = {root(t[3]) for t in x.ts if not t[3].startswith('.') and t[3] not in ATOMS}
                forced |= {v.uid for v in x.vars if v.name and v.name in rs}
                if x.word == 'omit':
                    forced |= {v.uid for v in x.vars if v.kind == 3}
        # with what they mention, and the variables they were made from
        todo = list(forced); forced = set()
        while todo:
            u = todo.pop()
            if u in forced: continue
            forced.add(u); v = F.vars[u]; todo += v.deps
            if getattr(v, 'old', None): todo.append(v.old)
        self.forced = forced
        self.sections()

    def whole(self, x, r):
        """section variables that a declaration needs if its text stays as it is"""
        F = self.F
        if r and r['ok']: s = set(r['inc'])
        else:
            rs = {root(t[3]) for t in x.ts if not t[3].startswith('.')}
            last = {v.name: v.uid for v in x.vars if v.name}      # a later variable hides an earlier one with its name
            s = {u for n, u in last.items() if n in rs} | set(x.inc)
            for at, u in x.nota:
                if at and at[0] in {t[3] for t in x.ts}: s |= u
        s = F.closure(s, x.vars) if s else s
        # a variable without a type may get it from another one
        ch = True
        while ch:
            ch = False
            for v in x.vars:
                if v.uid in s: continue
                for d in v.deps:
                    if d in s and not F.vars[d].ty and F.vars[d].kind != 3 and v.ty:
                        s |= F.closure({v.uid}, []); ch = True; break
        return s

    def make_items(self, x, r):
        F = self.F; args = r['args']; ni = len(r['inc']); concl = args[-1]
        vb = [b for b in r['b'] if b['o'] == 'v']; hb = [b for b in r['b'] if b['o'] == 'h']
        kept = set(r['kept']); out = []; vi = 0
        for j, u in enumerate(r['inc']):
            v = F.vars[u]; t = Item(); t.j = j; t.u = u; t.o = 'v'; t.raw = ''; t.forced = u in kept; t.n = 1
            if t.forced: t.kind = v.kind; t.src = v.src; t.name = v.name; t.ty = v.ty; t.typed = bool(v.ty)
            else:
                b = vb[vi]; vi += 1
                assert b['u'] == u
                t.kind = b['k']; t.src = b['n']; t.name = root(b['n']) if b['n'] else ''; t.ty = b['ty']; t.typed = bool(b.get('t', 1)) and bool(b['ty'])
            if x.i in self.opts.get('full', ()): t.typed = bool(t.ty)
            out.append(t)
        j = ni
        for b in hb:
            t = Item(); t.j = j; t.u = None; t.o = 'h'; t.raw = b['raw']; t.forced = False; t.kind = b['k']; t.src = b['n']
            t.name = root(b['n']) if b['n'] and not b['raw'] else ''; t.ty = b['ty']; t.typed = bool(b.get('t', 1)) and bool(b['ty'])
            t.n = max(1, len(b['n'].split())) if b['raw'] else 1
            if x.i in self.opts.get('full', ()): t.typed = bool(t.ty)
            j += t.n; out.append(t)
        if j > len(args) - 1: return None
        # names of the arguments must agree with Lean's list
        for t in out:
            a = args[t.j]
            nm = F.vars[t.u].name if t.o == 'v' else t.name
            if t.kind != 3 and not t.raw and nm != '_' and a[0].strip('«»') != nm: return None
            if a[1] != t.kind and not t.raw: return None
        back = {}
        for q, t in enumerate(out):
            for z in range(t.n): back[t.j + z] = q
        env = {}
        x_atoms = {at[0] for at, u in x.nota if at}
        for q, t in enumerate(out):
            a = args[t.j]
            t.deps = sorted({back[d] for z in range(t.n) for d in args[t.j + z][2] if d in back})
            envq = {n: k for n, k in env.items()}
            t.refs = split_refs(t.ty if t.typed or t.kind == 3 else '', envq)
            t.refs0 = split_refs(t.ty, envq) if t.ty else None
            pp = a[3]
            nmenv = {}
            for k in range(q):
                if out[k].kind != 3 and out[k].name: nmenv[args[out[k].j][0].strip('«»')] = k
            t.key = None if ('✝' in pp or '?' == pp) else key_of(pp, nmenv)
            t.tk = any(tok[3] in x_atoms for tok in golf.ltoks(t.ty)) if t.ty else False   # the type uses a local notation
            if t.name: env[t.name] = q
            t.own = []; t.owner = None; t.refd = False
        for q, t in enumerate(out):
            for piece in t.refs:
                if not isinstance(piece, str): out[piece[0]].refd = True
            if t.kind == 3 and t.deps:
                ds = set(t.deps)
                while any(out[d].kind == 3 for d in ds):
                    ds = {e for d in ds for e in (out[d].deps if out[d].kind == 3 else [d])}
                if ds: t.owner = max(ds); out[t.owner].own.append(q)
            if t.kind == 3 and t.key is None: t.key = key_of(t.ty, {n: k for n, k in ((out[k].name, k) for k in range(q)) if n})
            if t.key is None: t.key = ('text',) + key_of(t.ty, {n: k for n, k in ((out[k].name, k) for k in range(q)) if n})
        # which arguments does Lean include because the statement mentions them
        inc = {back[d] for d in concl[2] if d in back}
        body = x.text[r['endb']:]
        if r['kw'] != 'theorem':
            rs = {root(tk[3]) for tk in golf.ltoks(body) if not tk[3].startswith('.') and tk[3] not in ATOMS}
            inc |= {q for q, t in enumerate(out) if t.name and t.name in rs}
        def close(todo, inc):
            while todo:
                q = todo.pop()
                if q in inc: continue
                inc.add(q); todo += out[q].deps
            return inc
        inc = close(list(inc), set())
        # hypotheses stay in the header, and what they mention is included as well
        hyp = {q for q, t in enumerate(out) if q not in inc and t.kind == 0}
        for q in hyp: close(list(out[q].deps), inc)
        for q, t in enumerate(out): t.ment = q in inc
        if r['kw'] in ('definition', 'abbrev') and not r.get('type') and close([back[d] for d in concl[2] if d in back], set()):
            for t in out:                               # Lean can not work out a type that mentions variables only the value uses
                if t.o == 'h': t.ment = False
        # structural fingerprint
        memo = {}

        def canon(q):
            if q in memo: return memo[q]
            t = out[q]
            k = tuple(z if isinstance(z, str) else (canon(z[0]), z[1]) for z in t.key)
            ow = tuple(sorted(str(tuple(z if isinstance(z, str) else ('self' if z[0] == q else canon(z[0]), z[1]) for z in out[o].key)) for o in t.own))
            memo[q] = str(hash((t.kind, k, ow, t.typed or t.refd)))
            return memo[q]
        for q, t in enumerate(out): t.canon = canon(q)
        return out

    # ---------------------------------------------------------------- sections
    def sections(self):
        F = self.F; st = []; self.sec = []          # (start, end, retained)
        info = []
        for x in F.cmds:
            if x.word in ('section', 'namespace'):
                st.append({'a': x.i, 'b': None, 'why': set(), 'ns': x.word == 'namespace' or len(x.ts) > (2 if x.ts[0][3] == 'noncomputable' else 1)}); info.append(st[-1])
                if x.word == 'namespace': st[-1]['why'].add('namespace')
                if x.ts[0][3] == 'noncomputable': st[-1]['why'].add('nc')
                continue
            if x.word == 'end':
                if st: st.pop()['b'] = x.i
                continue
            w = None
            if x.word in ('local notation', 'include', 'omit', 'set_option', 'universe', 'local'): w = x.word
            elif x.text.startswith('local ') or 'local ' in x.text[:40] and x.decl is None: w = 'local'
            elif x.word == 'attribute' and '[local' in x.text: w = 'attribute'
            elif x.word == 'open' and not self.opts.get('flat'): w = 'open'
            elif x.word == 'variable':
                for v in (F.vars[u] for u in self.forced):
                    if v.cmd == x.i and v.kind == 3 and not v.deps: w = 'instance'
            if w and st: st[-1]['why'].add(w)
        for s in info:
            # a local notation may stay active if nothing after the section uses its symbol
            if 'local notation' in s['why'] and s['b'] is not None:
                ats = [x.atoms[0] for x in F.cmds if x.word == 'local notation' and s['a'] < x.i < s['b'] and x.atoms]
                later = {t[3] for x in F.cmds if x.i > s['b'] for t in x.ts}
                if not any(a in later or '"' + a + '"' in later for a in ats): s['why'].discard('local notation')
            s['keep'] = bool(s['why']) or s['a'] in self.keepsec
        self.sec = info
        self.kept_secs = [s for s in info if s['keep']]
        self.dropped = {s['a'] for s in info if not s['keep']} | {s['b'] for s in info if not s['keep'] and s['b'] is not None}

    def around(self, i):
        """retained sections around command i, innermost first"""
        out = [s for s in self.kept_secs if s['a'] < i and (s['b'] is None or i < s['b'])]
        return sorted(out, key=lambda s: -s['a'])

    def end_of(self, i):
        for s in self.around(i): return s['b'] if s['b'] is not None else None
        return None

    # ---------------------------------------------------------------- slots
    def add_slot(self, kind, key, ty, cmd, uid=None, deps=(), orig=''):
        s = Slot(); s.id = self.next; self.next += 1; self.seq += 1
        s.kinds = [(cmd, kind)]; s.key = key; s.ty = ty; s.pos = (cmd, self.seq); s.end = self.end_of(cmd)
        s.fixed = None; s.names = collections.Counter(); s.uid = uid; s.name = None; s.deps = list(deps); s.free = key is None; s.uses = 0; s.orig = orig
        self.slots[s.id] = s; return s

    def visible(self, i):
        return [s for s in self.slots.values() if s.pos[0] <= i and (s.end is None or i < s.end)]

    def run(self):
        F = self.F
        self.prepare()
        pop = collections.Counter()
        for i, it in self.items.items():
            if self.mode.get(i, 0) >= 1: continue
            c = collections.Counter()
            for t in it:
                if t.forced: continue
                c[t.canon] += 1; pop[(t.canon, c[t.canon])] += 1
        self.pop = pop
        self.uidslot = {}
        keyof = {}          # uid -> key by uid
        for i, it in self.items.items():
            for t in it:
                if t.o == 'v' and t.u not in keyof:
                    keyof[t.u] = tuple(z if isinstance(z, str) else (it[z[0]].u, z[1]) for z in t.key)
        self.keyof = keyof
        for x in F.cmds:
            if x.word == 'variable':
                for v in sorted((F.vars[u] for u in self.forced if F.vars[u].cmd == x.i or getattr(F.vars[u], 'at', None) == x.i), key=lambda v: v.uid):
                    self.force(v, x.i, keyof)
            elif x.i in self.items:
                self.assign(x)
        self.merge_points()
        self.choose_names()
        return self.emit()

    def force(self, v, cmd, keyof):
        old = getattr(v, 'old', None)
        if old and old in self.uidslot:
            s = self.slots[self.uidslot[old]]
            if s.end is None or cmd < s.end:
                if s.kind(cmd) != v.kind: s.kinds.append((cmd, v.kind)); self.log['bracket changes'] += 1
                self.uidslot[v.uid] = s.id; return
        x = self.bycmd[cmd]; scope = {w.uid for w in x.vars}
        k = keyof.get(v.uid)
        key = None
        if k is not None:
            key = tuple(z if isinstance(z, str) else (self.uidslot.get(z[0], -1), z[1]) for z in k)
            if any(not isinstance(z, str) and z[0] == -1 for z in key): key = ('forced', v.uid)
        else: key = ('forced', v.uid)
        hit = self.reuse(v, cmd, key, scope) if key[0] != 'forced' else None
        if hit is not None:
            self.uidslot[v.uid] = hit.id; self.log['forced reused'] += 1
            if v.name: hit.names[v.name] += 1
            if hit.kind(cmd) != v.kind: hit.kinds.append((cmd, v.kind)); self.log['bracket changes'] += 1
            return
        env = {F.name: self.uidslot[F.uid] for F in (self.F.vars[d] for d in v.deps) if F.uid in self.uidslot}
        ty = split_refs(v.ty, env) if v.ty else []
        s = self.add_slot(v.kind, key, ty, cmd, uid=v.uid, deps=[self.uidslot[d] for d in v.deps if d in self.uidslot], orig=v.name)
        if v.name: s.names[v.name] += 1
        self.uidslot[v.uid] = s.id; self.log['forced slots'] += 1

    def family(self, v, cmd):
        """instance variables of the old text whose last variable is v: (declared together with v, later)"""
        now = []; later = []
        for w in self.F.vars.values():
            if w.kind != 3 or w.uid not in self.forced: continue
            if w.deps and max(w.deps) == v.uid: (now if w.cmd == cmd else later).append(w)
        return now, later

    def reuse(self, v, cmd, key, scope):
        vis = [s for s in self.visible(cmd) if s.key == key and s.pos[0] < cmd or s.key == key and s.pos[0] == cmd and s.uid is None]
        mine = {self.uidslot[u] for u in scope if u in self.uidslot}     # slots of variables still in scope
        for w in self.F.vars.values():
            if w.cmd == cmd and w.uid in self.uidslot: mine.add(self.uidslot[w.uid])
        if v.kind == 3:
            for s in vis:
                if s.kind(cmd) == 3 and s.id not in mine: return s
            return None
        expl = max([self.slots[y].pos for y in mine if self.slots[y].kind(cmd) == 0], default=(-1, 0))
        low = max([self.slots[self.uidslot[d]].pos for d in v.deps if d in self.uidslot], default=(-1, 0))
        now, later = self.family(v, cmd)
        for s in sorted(vis, key=lambda s: (s.kind(cmd) != v.kind, s.pos)):
            if s.kind(cmd) == 3 or s.id in mine or s.pos <= low: continue
            if v.kind == 0 and s.pos <= expl: continue
            if s.kind(cmd) != v.kind and cost(v.ty) < 3: continue
            own = [t for t in self.slots.values() if t.kind(cmd) == 3 and t.deps and max(t.deps, key=lambda d: self.slots[d].pos) == s.id and t.pos[0] <= cmd and (t.end is None or cmd < t.end)]
            if len(own) > len(now): continue
            if later: continue
            # every instance that comes with the slot must be one of v's
            ok = True
            for t in own:
                txt = self.tykey(t, {s.id: 'self'})
                if not any(self.varkey(w, {v.uid: 'self'}) == txt for w in now): ok = False
            if ok and (s.kind(cmd) == v.kind or s.end is None or True): return s
        return None

    def tykey(self, t, nm):
        return tuple(z if isinstance(z, str) else (nm.get(z[0], z[0]), z[1]) for z in t.key)

    def varkey(self, w, nm):
        k = self.keyof.get(w.uid)
        if k is None: return None
        return tuple(z if isinstance(z, str) else (nm.get(z[0], self.uidslot.get(z[0], -1)), z[1]) for z in k)

    def protected(self, x, t):
        if t.kind == 3 or not t.name: return False
        return any((c.split('.')[-1].strip('«»'), t.name) in self.named for c in x.info.get('consts', []))

    def assign(self, x):
        it = self.items[x.i]; i = x.i; n = len(it)
        vis = self.visible(i); vis.sort(key=lambda s: s.pos)
        inst = [s for s in vis if s.kind(i) == 3]
        best = [1e9, None]; nodes = [0]
        allhdr = self.mode.get(i, 0) >= 1
        prot = [self.protected(x, t) for t in it]
        selfname = {c.split('.')[-1].strip('«»') for c in x.info.get('consts', [])[:1]}
        recursive = self.ok[i]['kw'] != 'theorem' and any(tk[3].split('.')[-1].strip('«»') in selfname for tk in golf.ltoks(x.text[self.ok[i]['endb']:]))
        thm = self.ok[i]['kw'] == 'theorem'
        order = [q for q in range(n) if it[q].kind != 3]
        fixed_names = {s.fixed for s in self.slots.values() if s.fixed}
        same = {}
        for s in vis:
            for nm in s.names: same.setdefault(nm, set()).add(s.id)

        def subst(key, mp):
            out = []
            for z in key:
                if isinstance(z, str): out.append(z)
                else:
                    y = mp.get(z[0])
                    if y is None or y == 'H': return None
                    out.append((y, z[1]))
            return tuple(out)

        def posof(y):
            if isinstance(y, tuple): return (i, 10 ** 9 + y[1])
            return self.slots[y].pos

        def instances(q, y, mp):
            """match the instances that belong to item q now that it is mapped to y; None if something extra comes in"""
            mine = {}; c = 0; mp = dict(mp)
            for o in it[q].own:
                if it[o].forced: mp[o] = self.uidslot[it[o].u]; mine[mp[o]] = o; continue
                k = subst(it[o].key, mp)
                if k is None: mp[o] = 'H'; c += 2 + cost(it[o].ty); continue
                hit = None
                if not isinstance(y, tuple):
                    for s in inst:
                        if s.key == k and s.id not in mine: hit = s.id; break
                if hit is not None: mp[o] = hit; mine[hit] = o
                elif isinstance(y, tuple): mp[o] = ('new', o); c += (2 + cost(it[o].ty)) / max(1, self.pop[(it[q].canon, 1)])
                else: mp[o] = 'H'; c += 2 + cost(it[o].ty)
            if not isinstance(y, tuple):
                have = {v for v in mp.values() if v != 'H'}
                for s in inst:
                    if s.id in have: continue
                    ds = s.deps
                    if ds and all(d in have for d in ds) and y in ds: return None, 0
            return mp, c

        def go(z, mp, c, lastexp, hdr):
            nodes[0] += 1
            if c >= best[0] or nodes[0] > 4000: return
            if z == len(order):
                # instances without variables of their own
                mp = dict(mp)
                for q in range(n):
                    if it[q].kind == 3 and q not in mp:
                        if it[q].forced: mp[q] = self.uidslot[it[q].u]; continue
                        k = subst(it[q].key, mp); hit = next((s.id for s in inst if k is not None and s.key == k), None)
                        mp[q] = hit if hit is not None else 'H'; c += 0 if hit is not None else 2 + cost(it[q].ty)
                if c < best[0]: best[0] = c; best[1] = mp
                return
            q = order[z]; t = it[q]; opts = []
            if t.forced:
                y = self.uidslot[t.u]
                if t.kind == 0 and (hdr or posof(y) < lastexp): return
                m2, c2 = instances(q, y, dict(mp, **{}) | {q: y})
                if m2 is None: return
                return go(z + 1, m2, c + c2, posof(y) if t.kind == 0 else lastexp, hdr)
            used = {v for v in mp.values() if v != 'H'}
            depH = any(mp.get(d) == 'H' for d in t.deps)
            can = not depH and not t.raw and t.ment and not allhdr and not (t.kind == 0 and hdr) and t.name not in ('', '_') and not (recursive and t.o == 'h')
            if can:
                low = max([posof(mp[d]) for d in t.deps if d in mp] + ([lastexp] if t.kind == 0 else []), default=(-1, 0))
                k = subst(t.key, mp)
                cand = []
                for s in vis:
                    if s.id in used or s.kind(i) != t.kind or s.pos <= low: continue
                    if s.key is not None:
                        if s.key != k: continue
                    elif t.typed or (t.refd and not all(mp.get(o) == 'H' for o in range(n) if any(not isinstance(pc, str) and pc[0] == q for pc in it[o].refs))) or t.own: continue
                    if prot[q] and not (s.fixed == t.name or (s.fixed is None and t.name not in fixed_names)): continue
                    idn = s.id in same.get(t.name, ())
                    cand.append((0 if idn else 0.02, s))
                if cand:
                    cand.sort(key=lambda z: (z[0], z[1].pos))
                    ids = [a for a in cand if a[0] == 0][:3]; ot = [a for a in cand if a[0] > 0][:2]
                    for e, s in ids + ot: opts.append((e, s.id))
                # a new one
                if t.typed or t.refd or t.own:
                    p = self.pop[(t.canon, 1)]
                    m = sum(1 for o in range(q) if it[o].canon == t.canon)
                    p = self.pop[(t.canon, m + 1)]
                    if p >= 2 and not (t.tk and self.around(i)) or (p >= 2 and t.tk):
                        opts.append(((1 + (1 + cost(t.ty) if t.typed else 0) + 1) / p, ('new', q)))
                else: opts.append((0.6, ('new', q)))
            # in the header
            if t.raw: h = cost(t.raw)
            elif t.kind == 0: h = (4 + cost(t.ty)) if t.typed else 1
            else: h = (4 + cost(t.ty)) if t.typed else 3
            if q and mp.get(q - 1) == 'H' and it[q - 1].kind == t.kind and it[q - 1].typed == t.typed and it[q - 1].ty == t.ty and not t.raw: h = 1
            opts.append((h, 'H'))
            opts.sort(key=lambda z: z[0])
            for e, y in opts:
                m2 = dict(mp); m2[q] = y
                m2, c2 = instances(q, y, m2)
                if m2 is None: continue
                if y == 'H': go(z + 1, m2, c + e + c2, lastexp, hdr or t.kind == 0)
                else: go(z + 1, m2, c + e + c2, posof(y) if t.kind == 0 else lastexp, hdr)

        mp0 = {}
        for q in range(n):
            if it[q].kind == 3 and it[q].forced and not it[q].deps: mp0[q] = self.uidslot[it[q].u]
        go(0, mp0, 0, (-1, 0), False)
        if best[1] is None:
            self.log['no assignment'] += 1
            self.fail = getattr(self, 'fail', []) + [i]
            self.map[i] = {q: (self.uidslot[t.u] if t.forced else 'H') for q, t in enumerate(it)}
            return
        mp = best[1]; real = {}
        for q in range(n):
            y = mp.get(q, 'H')
            if isinstance(y, tuple): real[q] = self.make(x, it, q, real).id
            else: real[q] = y
            if real[q] != 'H':
                s = self.slots[real[q]]; s.uses += 1
                if it[q].name: s.names[it[q].name] += 1
                if prot[q]: s.fixed = it[q].name
        self.map[i] = real

    def make(self, x, it, q, real):
        """a new slot for item q, declared as far out as its type allows"""
        t = it[q]; i = x.i
        deps = [real[d] for d in t.deps if real.get(d) not in (None, 'H')]
        low = max([self.slots[d].pos for d in deps], default=(-1, 0))
        if t.kind == 0:
            for d in range(q):
                if it[d].kind == 0 and real.get(d) not in (None, 'H'): low = max(low, self.slots[real[d]].pos)
        ins = i
        if (i, q) not in self.nohoist:
            for s in self.around(i):
                if low[0] >= s['a'] or not self.free_since(t.ty if t.typed or t.kind == 3 else '', s['a'], i, t.tk): break
                ins = s['a']
        # earlier than some later slots: the order among explicit ones only matters where both are used
        ty = [z if isinstance(z, str) else (real[z[0]], z[1]) for z in t.refs] if (t.typed or t.kind == 3) else []
        pure = not (t.typed or t.refd or t.own or t.kind == 3)
        key = None if pure else tuple(z if isinstance(z, str) else (real[z[0]], z[1]) for z in t.key)
        return self.add_slot(t.kind, key, ty, ins, deps=deps, orig=t.name)

    def free_since(self, ty, a, i, local):
        """does the type mention nothing that the commands a..i declare?"""
        if not ty: return True
        if local: return False
        for t in golf.ltoks(ty):
            m = re.findall(r"«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*", t[3])
            for c in m:
                for d in self.defs.get(c.strip('«»'), ()):
                    if a <= d < i: return False
        return True

    def merge_points(self):
        """fewer `variable` lines: move a group up to the previous line where nothing prevents it"""
        pts = sorted({s.pos[0] for s in self.slots.values()} | {c for s in self.slots.values() for c, k in s.kinds[1:]})
        prev = None
        for c in pts:
            grp = [s for s in self.slots.values() if s.pos[0] == c]
            chg = [s for s in self.slots.values() if any(k == c for k, _ in s.kinds[1:])]
            if prev is not None and grp and not chg and self.around(prev) and self.around(c) and self.around(prev)[0]['a'] == self.around(c)[0]['a'] or \
                    prev is not None and grp and not chg and not self.around(prev) and not self.around(c):
                if all(s.uid is None for s in grp) and all((s.pos, 'm') not in self.nohoist and self.free_since(''.join(z for z in s.ty if isinstance(z, str)), prev, c, False) for s in grp) \
                        and not any(k == prev for s in self.slots.values() for k, _ in s.kinds[1:]):
                    for s in grp: s.pos = (prev, s.pos[1]); s.kinds[0] = (prev, s.kinds[0][1])
                    self.log['merged lines'] += 1
                    continue
            prev = c

    # ---------------------------------------------------------------- names
    def choose_names(self):
        """names are different among variables that are in scope together"""
        taken = collections.defaultdict(list)
        def rng(s):
            c = s.kinds[0][0]
            return (c, self.endc(c)) if hasattr(self, 'endc') else (0, 10 ** 9)
        def busy(n, r): return any(a < r[1] and r[0] < b for a, b in taken.get(n, ()))
        order = sorted(self.slots.values(), key=lambda s: (s.fixed is None, -sum(s.names.values()), s.id))
        for s in order:
            if s.kinds[0][1] == 3 and not s.names: s.name = ''; continue
            r = rng(s)
            c = [s.fixed] if s.fixed else []
            c += [n for n, _ in s.names.most_common()]
            fb = getattr(self, 'forbid', {}).get(s.id, ()); av = getattr(self, 'avoid', {}).get(s.id, ())
            nm = next((n for n in c if n and not busy(n, r) and n not in fb and (n not in av or n == s.fixed)), None)
            if s.fixed and nm != s.fixed: self.log['name lost'] += 1
            if nm is None:
                base = re.sub('[₁-₉]+$', '', c[0]) if c else 'x'
                k = 1
                while True:
                    nm = base + ''.join(SUB[int(z) - 1] for z in str(k)) if '0' not in str(k) else None
                    if nm and not busy(nm, r) and nm not in self.vocab(): break
                    k += 1
            s.name = nm; taken[nm].append(r)

    def vocab(self):
        if not hasattr(self, '_v'):
            self._v = {root(t[3]) for x in self.F.cmds for t in x.ts}
        return self._v

    # ---------------------------------------------------------------- text
    def tytext(self, pieces, i=10 ** 9):
        t = ''.join(z if isinstance(z, str) else write_name(self.slots[z[0]].name) + z[1] for z in pieces)
        sub = self.argsub(t, i) if getattr(self, 'argren', None) else None
        return self.rename(t, {}, sub=sub) if sub else t

    def line(self, slots, changes, cmd):
        """a `variable` command for the slots, in order"""
        gs = []
        for s in sorted(slots, key=lambda s: s.pos):
            k = s.kinds[0][1]; ty = self.tytext(s.ty, cmd) if s.ty else ''
            nm = write_name(s.name) if s.name else ''
            if k == 3: gs.append([k, [nm] if nm else [], ty]); continue
            if gs and gs[-1][0] == k and gs[-1][2] == ty and k != 3: gs[-1][1].append(nm)
            else: gs.append([k, [nm], ty])
        for s, k in sorted(changes, key=lambda z: (z[1], z[0].pos)):
            g = next((g for g in gs if g[0] == k and g[2] == '' and k != 3), None)
            if g: g[1].append(write_name(s.name))
            else: gs.append([k, [write_name(s.name)], ''])
        out = []
        for k, ns, ty in gs:
            o, c = BR[k]
            if k == 3: out.append('[' + (ns[0] + ' : ' if ns else '') + ty + ']')
            else: out.append(o + ' '.join(ns) + (' : ' + ty if ty else '') + c)
        return 'variable ' + ' '.join(out)

    def permutation(self, ren, words):
        """extend the renaming so that no other local name is caught"""
        ren = dict(ren); img = set(ren.values()); dom = set(ren)
        free = [a for a in dom if a not in img]
        for w in sorted(words):
            if w in img and w not in dom:
                f = free.pop() if free else w + '₀'
                ren[w] = f; self.log['swapped local names'] += 1
        return {a: b for a, b in ren.items() if a != b}

    def sig(self, i):
        """names of the arguments of a planned declaration (None: not known)"""
        return {t.name for t in self.items[i] if t.name} if i in self.items else None

    def newarg(self, f, name, i):
        """new name of the argument `name` of the function written as f, called in command i"""
        if not hasattr(self, '_last'):
            self._last = collections.defaultdict(list)
            for x in self.F.cmds:
                if x.decl:
                    for c in x.info.get('consts', []): self._last[c.split('.')[-1].strip('«»')].append((x.i, c.replace('«', '').replace('»', '')))
        f = f.strip('@() ').replace('«', '').replace('»', '').replace('_root_.', ''); l = f.split('.')[-1]
        c = [(j, n) for j, n in self._last.get(l, ()) if j < i]
        d = [(j, n) for j, n in c if n == f or n.endswith('.' + f)]
        if '.' in f.strip('.') and d: c = d
        c = [(j, n) for j, n in c if self.sig(j) is None or name in self.sig(j)]
        new = {self.argren.get(j, {}).get(name, name) for j, n in c}
        if len(new) > 1: self.log['unclear argument'] += 1; new = {self.argren.get(c[-1][0], {}).get(name, name)}
        return new.pop() if new else name

    def argsub(self, text, i, sp=None):
        """offset -> new name, for the `(name := ..)` in a text"""
        out = {}
        if ':=' not in text or not self.argren: return out
        if sp is not None:
            for a, b, k, e in sp:
                if k == 'arg' and e:
                    n = root(text[a:b]); m = self.newarg(text[e[0]:e[1]], n, i)
                    if m != n: out[a] = m
            return out
        ts = golf.ltoks(text); st = []; op = {}
        for j, t in enumerate(ts):
            if t[3] in golf.OPEN: st.append(j)
            elif t[3] in golf.CLOSE and st: op[j] = st.pop()
        for j in range(len(ts) - 2):
            if ts[j][3] == '(' and ts[j + 2][3] == ':=' and root(ts[j + 1][3]):
                k = j - 1; head = None
                while k >= 0:
                    z = ts[k][3]
                    if z in golf.CLOSE and k in op: k = op[k] - 1; continue
                    if z in ATOMS or not (NAME.match(z) or z.startswith('.') or z[0].isdigit() or z == '_'): break
                    if NAME.match(z): head = z
                    k -= 1
                if head:
                    n = root(ts[j + 1][3]); m = self.newarg(head, n, i); out[ts[j + 1][0]] = m
        return out

    def rename(self, text, ren, skip=(), base=0, sub=None):
        out = []; last = 0; sub = sub or {}
        if ren: spots = field_spots(text); skip = set(skip) | {base + a for a in spots}
        for a, b, c, s in golf.ltoks(text):
            if (base + a) in sub: out.append(text[last:a]); out.append(write_name(sub[base + a])); last = b; continue
            if s.startswith('.') or s in ATOMS or (base + a) in skip: continue
            m = NAME.match(s)
            if not m: continue
            r = root(s)
            if r in ren: out.append(text[last:a]); out.append(write_name(ren[r]) + s[m.end():]); last = b
        out.append(text[last:])
        return ''.join(out)

    def words(self, text):
        return {root(t[3]) for t in golf.ltoks(text) if not t[3].startswith('.') and t[3] not in ATOMS and NAME.match(t[3])}

    def decl_text(self, x):
        r = self.ok[x.i]; it = self.items[x.i]; mp = self.map[x.i]
        rest = x.text[r['endb']:]; skip = {a for a, b, k, e in r['sp']}
        ren = {t.name: self.slots[mp[q]].name for q, t in enumerate(it) if mp[q] != 'H' and t.kind != 3 and t.name}
        words = self.words(rest) | {t.name for q, t in enumerate(it) if mp[q] == 'H' and t.name}
        for q, t in enumerate(it):
            if mp[q] == 'H': words |= self.words(t.ty) | self.words(t.raw)
        ren = self.permutation(ren, words); self.argren[x.i] = ren
        if getattr(self, 'isold', None) and self.isold(x.i):          # the header stays as it was written
            return x.text[:r['at']] + self.rename(x.text[r['at']:], ren, skip, r['at'], self.argsub(x.text, x.i, r['sp']))
        hdr = []
        for q, t in enumerate(it):
            if mp[q] != 'H': continue
            if t.raw: hdr.append(self.rename(t.raw, ren, sub=self.argsub(t.raw, x.i))); continue
            nm = self.rename(t.src, ren) if t.src else ''
            ty = self.rename(t.ty, ren, sub=self.argsub(t.ty, x.i)) if t.typed or t.kind == 3 else ''
            if t.kind == 3: hdr.append('[' + (nm + ' : ' if nm else '') + ty + ']'); continue
            if hdr and isinstance(hdr[-1], list) and hdr[-1][0] == t.kind and hdr[-1][2] == ty and not (t.typed and self.uses_name(ty, hdr[-1][1])): hdr[-1][1].append(nm)
            else: hdr.append([t.kind, [nm], ty])
        out = []
        named = bool(r['name'])
        for h in hdr:
            if isinstance(h, str): out.append(h); continue
            k, ns, ty = h
            if k == 0 and not ty and named: out += [n for n in ns]
            else: out.append(BR[k][0] + ' '.join(ns) + (' : ' + ty if ty else '') + BR[k][1])
        head = x.text[:r['at']]
        rest = self.rename(rest, ren, skip, r['endb'], self.argsub(x.text, x.i, r['sp']))
        sep = '' if rest.startswith(('\n', ' ')) or not rest else ' '
        return head + (' ' + ' '.join(out) if out else '') + sep + rest

    def uses_name(self, ty, ns):
        return any(n.strip('«»') in self.words(ty) for n in ns)

    def fnames(self, x):
        """names of the fields of a structure: they hide variables with the same name"""
        r = self.p1.get(x.i)
        if not r or r.get('kw') not in ('structure', 'class'): return set()
        return {root(x.text[a:b]) for a, b, k, e in r.get('sp', ()) if k == 'fname'}

    def slot_names(self, x):
        """section variables of the old text -> their new names, at a command that stays"""
        return {v.name: self.slots[self.uidslot[v.uid]].name if v.uid in self.uidslot else v.name for v in x.vars if v.name and (v.uid not in self.uidslot or self.slots[self.uidslot[v.uid]].name)}

    def emit(self):
        F = self.F; raw = F.raw; out = []; pos = 0; self.argren = {}
        ins = collections.defaultdict(list); chg = collections.defaultdict(list)
        for s in self.slots.values():
            ins[s.pos[0]].append(s)
            for c, k in s.kinds[1:]: chg[c].append((s, k))
        self.where = []           # (offset in the output, command or None)
        def put(s, i=None):
            self.where.append((sum(map(len, out)) if False else self._len, i)); out.append(s); self._len += len(s)
        self._len = 0; opened = [set()]
        for x in F.cmds:
            gap = raw[pos:x.start].decode('utf-8'); pos = x.stop
            put(gap)
            if ins.get(x.i) or chg.get(x.i): put(self.line(ins.get(x.i, []), chg.get(x.i, []), x.i) + '\n', -x.i - 1)
            if x.word == 'variable' and not x.info['kind'].endswith('Command.in'): self.drop(out); continue
            if x.i in self.dropped: self.drop(out); continue
            t = x.text
            if x.i in self.ok: t = self.decl_text(x)
            elif x.decl or x.word in ('local notation', 'include', 'omit', 'attribute') or x.word in model.NOTA:
                ren = self.slot_names(x); us = self.keptD[x.i][0] if x.i in self.keptD else self.nota.get(x.i, set())
                un = {self.F.vars[u].name for u in us}; ren = {a: b for a, b in ren.items() if a in un}      # only names of variables that are used here
                if x.word == 'local notation' or x.word in model.NOTA:
                    par = {root(z[3]) for z in x.ts[:next(q for q, z in enumerate(x.ts) if z[3] == '=>')] if not z[3].startswith('"')}
                    ren = {a: b for a, b in ren.items() if a not in par}
                fn = self.fnames(x); ren = {a: b for a, b in ren.items() if a not in fn}
                ren = self.permutation({a: b for a, b in ren.items() if a in self.words(t)}, self.words(t) - fn)
                if x.decl: self.argren[x.i] = ren
                r = self.p1.get(x.i); sp = r['sp'] if r and 'sp' in r else None; sub = self.argsub(t, x.i, sp)
                if ren or sub: t = self.rename(t, ren, {a for a, b, k, e in sp or ()}, 0, sub)
            if x.decl and t != x.text: t = align.realign(x.text, t)
            put(t, x.i)
        put(raw[pos:].decode('utf-8'))
        return ''.join(out)

    def drop(self, out):
        """forget the line break before a command that is left out"""
        if out and out[-1].endswith('\n'):
            out[-1] = out[-1][:-1]; self._len -= 1


def load(rel, d='ctx', p='p1'):
    """model and phase one data from the files on this PC"""
    m = rel.replace('/', '.')[:-5]
    c = json.load(open(os.path.join(golf.TOOLS, d, m + '.ctx.json'), encoding='utf-8'))
    raw = open(os.path.join(golf.PROOF, rel), 'rb').read().replace(b'\r\n', b'\n')
    F = model.File(rel, raw, c['cmds'])
    p1 = json.load(open(os.path.join(golf.TOOLS, p, m + '.p1.json'), encoding='utf-8'))['decls']; by = {x.i: x for x in F.cmds}
    for r in p1:
        if 'sp' in r:                                   # `{a, b}` is a set, not a structure with the fields a and b
            t = by[r['i']].text; r['sp'] = [z for z in r['sp'] if not (z[2] == 'field' and t[z[1]:].lstrip()[:1] in (',', '}'))]
        if hidden(F, by[r['i']], r): r['ok'] = False; r['why'] = 'hidden variable'
    return F, p1


def hidden(F, x, r):
    """phase one took a variable that a later one with the same name hides"""
    last = {v.name: v.uid for v in x.vars if v.name and v.kind != 3}
    return any(F.vars[u].name and F.vars[u].kind != 3 and last[F.vars[u].name] != u for u in r.get('inc', ()))


def named_args(dirs):
    """names used in calls `f (x := ..)`: (last component of f, x)"""
    out = set()
    for f in os.listdir(dirs):
        d = json.load(open(os.path.join(dirs, f), encoding='utf-8'))
        for r in d['decls']:
            for t in r.get('na', []): out.add(tuple(t))
    return out


if __name__ == '__main__':
    for rel in sys.argv[1:]:
        F, p1 = load(rel)
        P = Plan(F, p1, {})
        t = P.run(); a = golf.count(F.raw.decode('utf-8')); b = golf.count(t)
        print(rel, a, '->', b, a - b, dict(P.log), 'slots', len(P.slots), 'sections kept', len(P.kept_secs), 'of', len(P.sec))
        os.makedirs('out2', exist_ok=True); open('out2/' + rel.replace('/', '.'), 'w', encoding='utf-8', newline='\n').write(t)
