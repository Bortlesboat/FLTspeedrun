"""A file as a list of commands with the section variables, local notations and includes in scope at each of
them, worked out from the text alone (and checked against what Lean says, see check())."""
import re, golf
DECL = {'theorem', 'lemma', 'def', 'abbrev', 'instance', 'structure', 'class', 'inductive', 'example', 'opaque'}
KIND = {'(': 0, '{': 1, '⦃': 2, '[': 3}
BR = ['()', '{}', '⦃⦄', '[]']
NOTA = {'notation', 'infix', 'infixl', 'infixr', 'prefix', 'postfix'}


def root(tok):
    """first component of a name token without guillemets (None for other tokens)"""
    m = re.match(r"«([^»]*)»|([^\W\d][\w'!?₀-₉ₐ-ₜ]*)", tok)
    return (m[1] or m[2]) if m else None


def match(ts, i):
    """index of the bracket that closes ts[i]"""
    d = 0
    for j in range(i, len(ts)):
        s = ts[j][3]
        if s in golf.OPEN: d += 1
        elif s in golf.CLOSE:
            d -= 1
            if d == 0: return j
    raise ValueError('unclosed')


class Group:
    """one bracket of binders: kind, names (tokens as written), type text ('' if none)"""
    __slots__ = ('kind', 'names', 'ty', 'a', 'b')

    def __init__(s, kind, names, ty, a, b): s.kind, s.names, s.ty, s.a, s.b = kind, names, ty, a, b


def groups(text, ts, i):
    out = []
    while i < len(ts) and ts[i][3] in KIND:
        j = match(ts, i); k = KIND[ts[i][3]]; inn = ts[i + 1:j]
        if k == 3:
            nm = []; st = 0
            if len(inn) > 2 and inn[1][3] == ':': nm = [inn[0][3]]; st = 2
            out.append(Group(k, nm, text[inn[st][0]:inn[-1][1]], ts[i][0], ts[j][1]))
        else:
            c = next((q for q, x in enumerate(inn) if x[3] == ':'), len(inn))
            ty = text[inn[c + 1][0]:inn[-1][1]] if c < len(inn) else ''
            out.append(Group(k, [x[3] for x in inn[:c]], ty, ts[i][0], ts[j][1]))
        i = j + 1
    return out, i


class Var:
    __slots__ = ('uid', 'name', 'src', 'kind', 'ty', 'roots', 'deps', 'cmd', 'old', 'at')

    def __init__(s, **k):
        s.old = None; s.at = None
        for a, b in k.items(): setattr(s, a, b)

    def __repr__(s): return f"{BR[s.kind][0]}{s.src or ''}:{s.ty}{BR[s.kind][1]}#{s.uid}"


def roots(ty):
    out = []
    for t in golf.ltoks(ty):
        if t[3].startswith('.'): continue
        r = root(t[3])
        if r and r not in out: out.append(r)
    return out


class Scope:
    def __init__(s, parent=None):
        s.vars = list(parent.vars) if parent else []
        s.nota = list(parent.nota) if parent else []       # (atoms, set of uids)
        s.inc = set(parent.inc) if parent else set()


class Cmd:
    __slots__ = ('i', 'start', 'stop', 'text', 'ts', 'word', 'vars', 'nota', 'inc', 'decl', 'pre', 'groups', 'atoms', 'pins', 'info', 'depth')


class File:
    def __init__(self, rel, raw, cmds):
        """cmds: [{'i','start','stop'(bytes),...}] as the worker gives them"""
        self.rel = rel; self.raw = raw; self.vars = {}; self.uid = 0; self.cmds = []
        st = [Scope()]
        for c in cmds:
            x = Cmd(); x.i = c['i']; x.start = c['start']; x.stop = c['stop']; x.info = c
            x.text = raw[c['start']:c['stop']].decode('utf-8'); x.ts = golf.ltoks(x.text)
            s = [t[3] for t in x.ts]; x.pre = []; x.groups = []; x.atoms = []; x.pins = set(); x.depth = len(st)
            w = s[0] if s else ''
            if w == 'noncomputable' and len(s) > 1 and s[1] == 'section': w = 'section'
            if w == 'local' and s[1] in NOTA: w = 'local notation'
            elif w == 'local': w = s[1]
            x.word = w; x.decl = None
            sc = st[-1]; x.vars = list(sc.vars); x.nota = list(sc.nota); x.inc = set(sc.inc)
            self.cmds.append(x)
            if w in ('section', 'namespace'): st.append(Scope(sc)); continue
            if w == 'end':
                if len(st) > 1: st.pop()
                continue
            isin = c['kind'].endswith('Command.in')
            if w == 'variable' and not isin:
                x.groups, j = groups(x.text, x.ts, 1); self.declare(sc, x.groups, x.i); continue
            if w == 'include' and not isin:
                nm = {v.name: v.uid for v in sc.vars}; sc.inc |= {nm[root(t)] for t in s[1:]}; continue
            if w == 'omit' and not isin: x.pre = ['omit']; continue
            if w in ('local notation',) + tuple(NOTA) and not isin:
                self.notation(sc, x); continue
            if c['kind'].endswith('Command.declaration') or c['kind'] == 'lemma' or isin:
                x.decl = True

    def notation(self, sc, x):
        a = next(q for q, t in enumerate(x.ts) if t[3] == '=>'); b = len(x.ts)
        x.atoms = [t[3].strip('"').strip() for t in x.ts[:a] if t[3].startswith('"')]
        params = {root(t[3]) for t in x.ts[:a] if not t[3].startswith('"')}
        nm = {v.name: v.uid for v in sc.vars}
        s = [t[3] for t in x.ts[a + 1:b]]
        x.pins = {nm[root(t)] for t in s if not t.startswith('.') and root(t) in nm and root(t) not in params}
        for at, u in sc.nota:
            if at and at[0] in s: x.pins |= u
        sc.nota.append((x.atoms, set(x.pins)))

    def new(self, **k):
        self.uid += 1; v = Var(uid=self.uid, **k); self.vars[v.uid] = v; return v

    def declare(self, sc, gs, cmd):
        top = sc.vars
        for g in gs:
            nm = {v.name: v for v in top if v.name}
            rs = roots(g.ty); deps = [nm[r].uid for r in rs if r in nm]
            if g.kind == 3:
                n = root(g.names[0]) if g.names else ''
                top.append(self.new(name=n, src=g.names[0] if g.names else '', kind=3, ty=g.ty, roots=rs, deps=deps, cmd=cmd)); continue
            for src in g.names:
                n = root(src) or '_'
                nm = {v.name: v for v in top if v.name}
                if not g.ty and n in nm:                    # only the bracket changes
                    old = nm[n]; v = self.new(name=n, src=old.src, kind=g.kind, ty=old.ty, roots=old.roots, deps=old.deps, cmd=cmd, old=old.uid)
                    top[top.index(old)] = v; ren = {old.uid: v.uid}
                    for j, w in enumerate(top):
                        if any(d in ren for d in w.deps):
                            w2 = self.new(name=w.name, src=w.src, kind=w.kind, ty=w.ty, roots=w.roots, deps=[ren.get(d, d) for d in w.deps], cmd=cmd, old=w.uid)
                            ren[w.uid] = w2.uid; top[j] = w2
                    sc.inc = {ren.get(u, u) for u in sc.inc}; sc.nota = [(a, {ren.get(u, u) for u in p}) for a, p in sc.nota]
                    continue
                top.append(self.new(name=n, src=src, kind=g.kind, ty=g.ty, roots=rs, deps=deps, cmd=cmd))

    def check(self, ctx):
        """declarations whose variables differ from Lean's list"""
        bad = []
        for x in self.cmds:
            y = ctx.get(x.i)
            if y is None or y['vars'] is None: continue
            lean = [('_' if v[1] == 3 else v[0], v[1]) for v in y['vars']]
            mine = [('_' if v.kind == 3 else v.name, v.kind) for v in x.vars]
            if lean != mine: bad.append((x.i, mine, lean))
        return bad

    def closure(self, uids, scope):
        """uids with everything their types mention, and every instance all of whose variables are in"""
        s = set()
        todo = list(uids)
        while todo:
            u = todo.pop()
            if u in s: continue
            s.add(u); todo += self.vars[u].deps
        ch = True
        while ch:
            ch = False
            for v in scope:
                if v.kind == 3 and v.uid not in s and all(d in s for d in v.deps): s.add(v.uid); ch = True
        return s
