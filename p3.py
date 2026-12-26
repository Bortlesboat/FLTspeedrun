"""p3.py: fewer variable declarations by local steps that start from the text as it is.

Every variable of the old text is a slot.  A step merges two slots, moves a header binder of a declaration
into a slot, makes a slot out of equal header binders, or leaves out a `section`.  A step is taken if every
declaration keeps exactly its arguments (explicit ones in order) and the number of tokens goes down."""
import collections, json, os, re, sys, time
import golf, model, p2
from model import root, BR
from p2 import NAME, cost, split_refs, key_of
from p1 import ATOMS, write_name

INF = 10 ** 9


class S:
    """a variable of the new text"""
    __slots__ = ('id', 'kind', 'ty', 'pp', 'key', 'cmd', 'seq', 'names', 'name', 'fixed', 'users', 'alive', 'forced', 'src', 'org', 'idep', 'ty0')


def strong(ty, y):
    """does a variable of this type tell the type of y?  Only if y is written as an argument of something"""
    for k, z in enumerate(ty):
        if isinstance(z, str) or z[0] != y or z[1]: continue
        b = ty[k - 1] if k and isinstance(ty[k - 1], str) else ' x' if k else ''
        b = b.rstrip()
        if not b and k > 1: b = 'x'
        if b and (b[-1] in ')]»}' or b[-1].isalnum() or b[-1] in "_'!?₀₁₂₃₄₅₆₇₈₉") and golf.ltoks(b)[-1][3] not in ATOMS: return True
    return False


class Plan3(p2.Plan):
    # ------------------------------------------------------------ building the state of the old text
    def build(self):
        F = self.F
        self.prepare()                                  # items of the declarations that p1 understood
        self.S = []; self.parent = []; self.slotof = {}
        self.idu = {}                                   # instance variable -> the variables its type depends on (from Lean)
        for i, it in self.items.items():
            for t in it:
                if t.kind == 3 and t.o == 'v' and t.u not in self.idu and all(it[d].u for d in t.deps): self.idu[t.u] = [it[d].u for d in t.deps]
        frozen = self.opts.get('frozen', set())
        self.use = {}                                   # command -> {item: slot}
        self.header = {}
        keyof = {}; ppof = {}
        for i, it in self.items.items():
            for t in it:
                if t.o == 'v':
                    if t.u not in keyof: keyof[t.u] = tuple(z if isinstance(z, str) else (it[z[0]].u, z[1]) for z in t.key)
                    if t.typed and not F.vars[t.u].ty and t.u not in ppof:
                        ppof[t.u] = [z if isinstance(z, str) else (it[z[0]].u, z[1]) for z in t.refs]
        self.keptD = {}
        used = set()
        for x in F.cmds:
            if x.i in self.items: used |= {t.u for t in self.items[x.i] if t.o == 'v'}
            elif x.decl:
                r = self.p1.get(x.i); w = self.whole(x, r); inc = set(r['inc']) if r and r['ok'] else None
                self.keptD[x.i] = (w, inc); used |= w
        self.nota = {}                                  # other commands that mention variables
        for x in F.cmds:
            if x.decl or x.word in ('variable', 'section', 'end', 'open', 'namespace'): continue
            if x.word == 'local notation' or x.word in model.NOTA: u = set(x.pins)
            else:
                rs = {root(t[3]) for t in x.ts if not t[3].startswith('.') and t[3] not in ATOMS}
                u = {v.uid for v in x.vars if v.name and v.name in rs}
                if x.word == 'omit': u |= {v.uid for v in x.vars if v.kind == 3}
            if u: self.nota[x.i] = u; used |= u
        def canon(u):
            while F.vars[u].old: u = F.vars[u].old
            return u
        uc = {canon(u) for u in used}
        for x in F.cmds:                                # a variable that nothing uses may still tell the type of an untyped one
            if x.i in self.items: nd = {canon(t.u) for t in self.items[x.i] if t.o == 'v' and t.typed and t.kind != 3 and not F.vars[canon(t.u)].ty}
            elif x.i in self.keptD: nd = {canon(u) for u in self.keptD[x.i][0] if F.vars[u].kind != 3 and not F.vars[canon(u)].ty}
            else: continue
            for u in nd:
                c = [v for v in x.vars if v.ty and u in {canon(d) for d in v.deps} and strong(split_refs(v.ty, {F.vars[u].name: 0}), 0)]
                if c and not any(canon(v.uid) in uc for v in c): used.add(c[0].uid); uc.add(canon(c[0].uid))
        todo = list(used); used = set()
        while todo:
            u = todo.pop()
            if u in used: continue
            used.add(u); v = F.vars[u]; todo += v.deps
            if v.old: todo.append(v.old)
        seq = 0
        for u in sorted(used):
            v = F.vars[u]
            if v.old: self.slotof[u] = self.slotof[v.old]; self.S[self.slotof[u]].forced |= u in frozen; continue
            s = S(); s.id = len(self.S); seq += 1
            env = {F.vars[d].name: self.slotof[d] for d in v.deps if d in self.slotof}
            s.kind = v.kind; s.ty = split_refs(v.ty, env) if v.ty else []; s.pp = None
            s.cmd = v.cmd; s.seq = seq; s.names = collections.Counter(); s.name = None; s.fixed = None; s.users = set(); s.alive = True; s.forced = u in frozen; s.idep = None
            s.src = v.src; s.org = u; s.key = None; s.ty0 = s.ty
            if s.forced and v.kind != 3 and v.name: s.fixed = v.name
            self.S.append(s); self.parent.append(s.id); self.slotof[u] = s.id
        for u in used:
            s = self.S[self.slotof[u]]
            if u in keyof and s.key is None:
                k = [z if isinstance(z, str) else (self.slotof.get(z[0], -1), z[1]) for z in keyof[u]]
                if all(isinstance(z, str) or z[0] >= 0 for z in k): s.key = k
            if u in ppof and s.pp is None:
                k = [z if isinstance(z, str) else (self.slotof.get(z[0], -1), z[1]) for z in ppof[u]]
                if all(isinstance(z, str) or z[0] >= 0 for z in k): s.pp = k
        for s in self.S:
            if s.key is None: s.key = ['uid', str(s.org)]
        for s in self.S:
            if s.kind != 3: continue
            ds = self.idu.get(s.org)
            if ds is None:
                ds = list(F.vars[s.org].deps)
                if s.ty and isinstance(s.ty[0], str) and s.ty[0].split()[:1] == ['NumberField']:
                    ds += [t.org for t in self.S if t.kind == 3 and t.seq < s.seq and F.vars[t.org].deps == F.vars[s.org].deps and 'Field' in F.vars[t.org].ty and not F.vars[t.org].ty.startswith('NumberField')]
            s.idep = [self.slotof[d] for d in ds if d in self.slotof]
        self.seq = seq
        # sections: all of them stay at first
        for s in self.sec: s['can'] = not s['keep']; s['keep'] = True
        self.kept_secs = list(self.sec)
        # users
        self.D = {}
        for i, it in self.items.items():
            self.use[i] = {q: self.slotof[t.u] for q, t in enumerate(it) if t.o == 'v'}
            for q, sl in self.use[i].items(): self.S[sl].users.add(i)
        for i, (w, inc) in self.keptD.items():
            for u in w: self.S[self.slotof[u]].users.add(-i - 1)
        for i, w in self.nota.items():
            for u in w: self.S[self.slotof[u]].users.add(-i - 1)
        self.prots = {i: {q for q, t in enumerate(it) if self.protected(self.bycmd[i], t)} for i, it in self.items.items()}
        for i, qs in self.prots.items():
            for q in qs:
                if q in self.use[i]: self.S[self.use[i][q]].fixed = self.items[i][q].name
        for i, (w, inc) in self.keptD.items():          # named arguments of declarations that stay as they are
            for u in w:
                v = F.vars[u]
                if v.kind != 3 and v.name and any((c.split('.')[-1].strip('«»'), v.name) in self.named for c in self.bycmd[i].info.get('consts', [])): self.S[self.slotof[u]].fixed = v.name
        for x in self.F.cmds:                           # a field with the name of a variable that the structure uses: the name stays
            fn = self.fnames(x) if x.decl else ()
            if not fn: continue
            for u in ([t.u for t in self.items[x.i] if t.o == 'v'] if x.i in self.items else self.keptD[x.i][0] if x.i in self.keptD else ()):
                v = F.vars[u]
                if v.kind != 3 and v.name and v.name in fn: self.S[self.slotof[u]].fixed = v.name
        self.rec = {}
        for i in self.items:
            r = self.ok[i]; last = {c.split('.')[-1].strip('«»') for c in self.bycmd[i].info.get('consts', [])[:1]}
            self.rec[i] = r['kw'] != 'theorem' and any(tk[3].split('.')[-1].strip('«»') in last for tk in golf.ltoks(self.bycmd[i].text[r['endb']:]))
        self.same0 = {i: {self.slotof[v.uid] for v in self.bycmd[i].vars if v.uid in self.slotof} for i in self.opts.get('same', ())}
        self.loose0 = {}
        for i in list(self.items) + list(self.keptD):
            x = self.bycmd[i]; r = self.p1.get(i) or {}
            if r.get('kw') != 'theorem' and any(z[3] == 'by' or z[3].startswith('By.') for z in golf.ltoks(x.text)): self.loose0[i] = {self.slotof[v.uid] for v in x.vars if v.uid in self.slotof}
        self.kinduse = {}                               # (slot, command) -> kind needed there
        for i, it in self.items.items():
            for q, sl in self.use[i].items(): self.kinduse[(sl, i)] = it[q].kind
        for i, (w, inc) in self.keptD.items():
            for u in w: self.kinduse[(self.slotof[u], i)] = F.vars[u].kind
        self.tcost = {}
        self.anch()

    def find(self, a):
        while self.parent[a] != a: a = self.parent[a]
        return a

    # ------------------------------------------------------------ facts about the current state
    def anch(self):
        """slots whose type is fixed by the type of another slot"""
        self.anchored = collections.defaultdict(set)
        for s in self.S:
            if s.alive:
                for z in s.ty:
                    if not isinstance(z, str): self.anchored[self.find(z[0])].add(s.id)

    def skey(self, s):
        return tuple(z if isinstance(z, str) else (self.find(z[0]), z[1]) for z in s.key)

    def ikey(self, i, q):
        """key of an item; None if it mentions something that is in the header"""
        out = []
        for z in self.items[i][q].key:
            if isinstance(z, str): out.append(z)
            else:
                y = self.use[i].get(z[0])
                if y is None: return None
                out.append((self.find(y), z[1]))
        return tuple(out)

    def isold(self, i):
        """declaration i keeps its header as it was written (that is shorter than the planned one, and nothing has moved out of it)"""
        return i in self.oldc and len(self.use[i]) == self.nv[i]

    def need(self, i, q):
        """does item q of declaration i need a variable whose type is known"""
        t = self.items[i][q]
        return t.typed or t.o == 'v' and bool(self.F.vars[t.u].ty) and self.isold(i)

    def typed(self, s):
        """does the slot need a type of its own"""
        if s.kind == 3: return True
        need = False
        for u in s.users:
            if u < 0:
                if s.ty: return True
                continue
            for q, sl in self.use[u].items():
                if self.find(sl) == s.id and self.need(u, q): need = True
        if not s.ty: return False
        if need or self.holds(s): return True
        for t in self.anchored.get(s.id, ()):
            if t == s.id or not self.S[t].alive: continue
            if not any(u >= 0 and any(self.find(sl) == s.id and not self.need(u, q) for q, sl in self.use[u].items()) for u in s.users & self.S[t].users): return True
        return False

    def holds(self, s):
        """does the type of s tell the type of an untyped variable where nothing else does?"""
        for z in s.ty:
            if isinstance(z, str): continue
            r = self.S[self.find(z[0])]
            if r.ty or r.kind == 3 or not r.alive or r.id == s.id: continue
            if not self.strongly(s.id, r.id): continue
            other = [self.S[a] for a in self.anchored.get(r.id, ()) if a != s.id and a != r.id and self.S[a].alive and self.strongly(a, r.id)]
            for u in r.users:
                i = u if u >= 0 else -u - 1
                if not self.vis(s, i) or any(self.vis(a, i) for a in other): continue
                if i in self.items: need = any(self.find(sl) == r.id and self.need(i, q) and (i, q) not in self.free0 for q, sl in self.use[i].items())
                elif i in self.keptD: need = any(self.find(self.slotof[w]) == r.id and (i, w) not in self.free0 for w in self.keptD[i][0])
                else: need = False
                if need: return True
        return False

    def pos(self, s): return (s.cmd, s.seq)

    def end(self, c):
        """where a variable declared at command c goes out of scope"""
        best = INF; ba = -1
        for s in self.kept_secs:
            if s['a'] < c and (s['b'] is None or c < s['b']) and s['a'] > ba: ba = s['a']; best = s['b'] if s['b'] is not None else INF
        return best

    def vis(self, s, i): return s.cmd <= i < self.endc(s.cmd)

    def endc(self, c):
        if c not in self._end: self._end[c] = self.end(c)
        return self._end[c]

    def refresh(self):
        self._end = {}
        self.inst = [s for s in self.S if s.alive and s.kind == 3]
        self.idep = {s.id: frozenset(self.find(d) for d in s.idep) for s in self.inst}

    def check(self, i):
        """does declaration i keep its arguments?"""
        if i in self.items:
            it = self.items[i]; us = {q: self.find(sl) for q, sl in self.use[i].items()}
            sl = set(us.values())
            if len(sl) < len(us): return False
            last = (-1, 0); hdr = False
            for q, t in enumerate(it):
                y = us.get(q)
                if y is None:
                    if t.kind == 0: hdr = True
                    continue
                s = self.S[y]
                if not self.vis(s, i): return False
                p = self.pos(s)
                if t.kind == 0:
                    if hdr or p < last: return False
                    last = p
                for d in t.deps:
                    if d not in us or self.pos(self.S[us[d]]) >= p: return False
                if (t.kind == 3) != (s.kind == 3): return False
                if s.ty or self.anchored.get(y):
                    if self.ikey(i, q) != self.skey(s) and t.u != s.org: return False
                elif self.need(i, q) and not (t.u and self.find(self.slotof[t.u]) == y): return False
                if self.need(i, q) and not s.ty and (i, q) not in self.free0 and not self.fixes(y, i): return False
            ex = [(0, self.pos(self.S[us[q]])) if q in us else (1, (q, 0)) for q, t in enumerate(it) if t.kind == 0]
            if ex:
                old = 0
                for q, t in enumerate(it):
                    if t.kind == 0: old += 1; continue
                    if t.kind == 3: continue
                    p = (0, self.pos(self.S[us[q]])) if q in us else (1, (q, 0))
                    if sum(1 for e in ex if e < p) != old: return False
            thm = self.ok[i]['kw'] == 'theorem'
        else:
            w, inc = self.keptD[i]
            for u in w:
                y = self.find(self.slotof[u])
                if not self.vis(self.S[y], i): return False
                if not self.S[y].ty and self.S[y].kind != 3 and (i, u) not in self.free0 and not self.fixes(y, i): return False
            if inc is None: return self.quiet(i)
            sl = {self.find(self.slotof[u]) for u in inc}
            if len(sl) < len(inc): return False
            w = [u for u in inc if self.F.vars[u].kind == 0]
            ps = [self.pos(self.S[self.find(self.slotof[u])]) for u in w]
            if ps != sorted(ps): return False
            thm = self.p1[i]['kw'] == 'theorem'
        if not self.quiet(i): return False
        ex = [s.id for s in self.inst if s.id not in sl and self.idep[s.id] <= sl and self.vis(s, i)]
        if ex:
            if thm: return False
            if i in self.ext0:                          # a definition may see the ones it saw before
                old = {self.find(e) for e in self.ext0[i]}
                if any(e not in old for e in ex): return False
        return True

    def quiet(self, i):
        """nothing is in scope at command i that was not there before (only where this was asked for)"""
        if self.loose(i): return False
        if i not in self.same0: return True
        old = {self.find(e) for e in self.same0[i]}
        return not any(s.alive and s.id not in old and self.vis(s, i) for s in self.S)

    def loose(self, i):
        """a definition with a tactic block sees an untyped variable that it did not see before: a tactic may give it a type and use it"""
        if i not in self.loose0: return False
        old = {self.find(e) for e in self.loose0[i]}
        return any(s.alive and s.kind != 3 and not s.ty and s.id not in old and self.vis(s, i) for s in self.S)

    def fixes(self, y, i):
        """is there a variable in scope at command i whose type tells the type of the untyped slot y?"""
        return any(a != y and self.S[a].alive and self.vis(self.S[a], i) and self.strongly(a, y) for a in self.anchored.get(y, ()))

    def strongly(self, a, y): return strong([z if isinstance(z, str) else (self.find(z[0]), z[1]) for z in self.S[a].ty], y)

    def noanchor(self):
        """untyped variables that needed nothing of the kind in the old text"""
        self.free0 = set()
        for i, it in self.items.items():
            for q, sl in self.use[i].items():
                y = self.find(sl)
                if self.need(i, q) and not self.S[y].ty and not self.fixes(y, i): self.free0.add((i, q))
        for i, (w, inc) in self.keptD.items():
            for u in w:
                y = self.find(self.slotof[u])
                if not self.S[y].ty and not self.fixes(y, i): self.free0.add((i, u))

    def extras(self):
        """instances that a definition sees and does not use, in the old text"""
        self.ext0 = {}
        for i in list(self.items) + list(self.keptD):
            if i in self.items: sl = {self.find(y) for y in self.use[i].values()}; thm = self.ok[i]['kw'] == 'theorem'
            else:
                w, inc = self.keptD[i]
                if inc is None: continue
                sl = {self.find(self.slotof[u]) for u in inc}; thm = self.p1[i]['kw'] == 'theorem'
            if not thm: self.ext0[i] = [s.id for s in self.inst if s.id not in sl and self.idep[s.id] <= sl and self.vis(s, i)]

    def check_nota(self, i):
        us = [self.find(self.slotof[u]) for u in self.nota[i]]
        return len(set(us)) == len(self.nota[i]) if False else all(self.vis(self.S[y], i) for y in us)

    # ------------------------------------------------------------ counting
    def tc(self, pieces):
        k = tuple(z if isinstance(z, str) else (0, z[1]) for z in pieces)
        if k not in self.tcost: self.tcost[k] = cost(''.join(z if isinstance(z, str) else 'x' + z[1] for z in pieces))
        return self.tcost[k]

    def tkey(self, pieces): return tuple(z if isinstance(z, str) else (self.find(z[0]), z[1]) for z in pieces)

    def hcost(self, i):
        if self.isold(i): return self.oldc[i]
        it = self.items[i]; us = self.use[i]; c = 0; prev = None
        for q, t in enumerate(it):
            if q in us: prev = None; continue
            if t.raw: c += cost(t.raw); prev = None; continue
            if t.kind == 3: c += 2 + cost(t.ty) + (2 if t.src else 0); prev = None; continue
            g = (t.kind, t.ty if t.typed else '')
            if g == prev: c += 1
            elif t.kind == 0 and not t.typed and self.ok[i]['name']: c += 1
            else: c += 3 + (1 + cost(t.ty) if t.typed else 0)
            prev = g
        return c

    def lines(self):
        """insertion points with what is declared there: {command: [groups]} including changes of brackets"""
        by = collections.defaultdict(list)
        for s in self.S:
            if s.alive: by[s.cmd].append(s)
        ev = []
        self.first = {}
        for s in self.S:
            if not s.alive or s.kind == 3: continue
            us = sorted((i if i >= 0 else -i - 1) for i in s.users)
            us = [(i, self.kindat(s, i)) for i in us]; us = [(i, k) for i, k in us if k is not None]
            if not us: self.first[s.id] = s.kind; continue
            k0 = us[0][1]; self.first[s.id] = k0
            stack = [(INF, k0)]; lo = us[0][0]
            for i, k in us:
                while stack[-1][0] <= i: stack.pop()
                if stack[-1][1] != k:
                    # the change lasts to the end of the innermost section around i
                    e = self.endc(i); ev.append((i, s.id, k, lo, e))
                    if stack[-1][0] == e: stack[-1] = (e, k)
                    else: stack.append((e, k))
                lo = i
        out = collections.defaultdict(list)
        if ev:                                          # put the changes on lines that are there anyway, or on as few new ones as possible
            pts = collections.defaultdict(list); own = collections.defaultdict(list)
            for p in by: pts[self.endc(p)].append(p)
            for i, y, k, lo, e in sorted(ev):
                c = [p for p in pts.get(e, ()) if lo < p <= i] or [p for p in own[e] if lo < p <= i]
                if c: p = max(c)
                else: p = i; own[e].append(i)
                out[p].append((self.S[y], k))
        return by, out

    def kindat(self, s, i):
        ks = self.kinds_of.get((s.id, i))
        return ks

    def remap_kinds(self, who=None):
        """which bracket each command needs for each slot; only for the commands `who` if given"""
        if who is None:
            self.kinds_of = {}; self.kuse = collections.defaultdict(list)
            for sl, i in self.kinduse: self.kuse[i].append(sl)
            who = set(self.items) | set(self.kuse)
        for i in who:
            for sl in self.kuse.get(i, ()): self.kinds_of[(self.find(sl), i)] = self.kinduse[(sl, i)]
            if i in self.items:
                it = self.items[i]
                for q, sl in self.use[i].items(): self.kinds_of[(self.find(sl), i)] = it[q].kind

    def total(self):
        by, ev = self.lines(); c = 0
        for p in set(by) | set(ev):
            z = self.linecost(by.get(p, [])); c += 1 + z[0]
            if p in ev:
                open_ = z[2]
                for s, k in ev[p]: c += 1 if k in open_ else 3; open_.add(k)
        c += sum(self.hc.values()) + 2 * len(self.kept_secs) + 60 * self.clashes()
        return c

    def optty(self, s):
        """a type that may be written for the slot, needed or not"""
        if s.ty: return s.ty
        z = s.ty0
        if not z: return None
        for p in z:
            if not isinstance(p, str):
                r = self.S[self.find(p[0])]
                if not r.alive or self.pos(r) >= self.pos(s): return None
        sk = self.skey(s)
        for u in s.users:
            if u >= 0 and any(self.find(sl) == s.id and self.ikey(u, q) != sk for q, sl in self.use[u].items()): return None
        return z

    def linecost(self, slots):
        """tokens of the groups of a line, and which slots get a type; a type that is not needed is written where that joins two groups"""
        c = 0; run = []; ty = {}; free = set()
        for s in sorted(slots, key=lambda s: s.seq) + [None]:
            if s is not None and s.kind != 3: run.append(s); continue
            if run:
                op = []
                for r in run:
                    k = self.first[r.id]
                    op.append([(k, self.tkey(r.ty), r.ty)] if self.typed(r) else [(k, (), None)])
                tk = {o[0][:2] for o in op if o[0][1]}
                if tk and len(run) > 1:
                    for r, o in zip(run, op):
                        if not o[0][1] and any(k == o[0][0] for k, _ in tk):
                            z = self.optty(r)
                            if z and (o[0][0], self.tkey(z)) in tk: o.append((o[0][0], self.tkey(z), z))
                best = None                             # for each choice at the current slot: (cost, choices)
                for o in op:
                    nx = []
                    for a in o:
                        first = 3 + (1 + self.tc(a[2]) if a[2] else 0)
                        if best is None: nx.append((first, a, None))
                        else: nx.append(min(((b[0] + (1 if b[1][:2] == a[:2] else first), a, b) for b in best), key=lambda z: z[0]))
                    best = nx
                b = min(best, key=lambda z: z[0]); c += b[0]
                for r in reversed(run):
                    ty[r.id] = b[1][2]
                    if not b[1][2]: free.add(b[1][0])
                    b = b[2]
                run = []
            if s is not None: c += 2 + self.tc(s.ty) + (2 if s.src else 0); ty[s.id] = s.ty
        return c, ty, free

    def clashes(self):
        """pairs of variables in scope together that must have the same name"""
        by = collections.defaultdict(list); n = 0
        for s in self.S:
            if s.alive and s.fixed and s.kind != 3: by[s.fixed].append((s.cmd, self.endc(s.cmd)))
        for l in by.values():
            for x in range(len(l)):
                for y in range(x): n += l[x][0] < l[y][1] and l[y][0] < l[x][1]
        return n

    # ------------------------------------------------------------ steps
    def snapshot(self):
        return (list(self.parent), {i: dict(u) for i, u in self.use.items()}, [(s.alive, s.cmd, s.seq, set(s.users), s.fixed, collections.Counter(s.names), list(s.ty)) for s in self.S],
                list(self.kept_secs), dict(self.hc), len(self.S), dict(self.kinds_of))

    def restore(self, z):
        self.parent, self.use, ss, self.kept_secs, self.hc, n = z[0][:], {i: dict(u) for i, u in z[1].items()}, z[2], list(z[3]), dict(z[4]), z[5]
        del self.S[n:]
        for s, (a, c, q, u, f, nm, ty) in zip(self.S, ss): s.alive, s.cmd, s.seq, s.users, s.fixed, s.names, s.ty = a, c, q, set(u), f, collections.Counter(nm), list(ty)
        self.anch(); self.refresh(); self.kinds_of = dict(z[6])

    def bad(self, who):
        for i in who:
            if i in self.items or i in self.keptD:
                if not self.check(i): return True
            elif i in self.nota and not self.check_nota(i): return True
        return False

    def everyone(self): return list(self.items) + list(self.keptD) + list(self.nota)

    def drop_sections(self):
        for s in sorted([s for s in self.sec if s['can'] and s in self.kept_secs], key=lambda s: -s['a']):
            cl = self.clashes()
            self.kept_secs.remove(s); self.refresh()
            if self.clashes() > cl: self.kept_secs.append(s); self.refresh(); continue
            rng = [i for i in self.everyone() if s['b'] is not None and i > s['a']]
            if self.bad(rng): self.kept_secs.append(s); self.refresh()
            else: self.log['sections dropped'] += 1

    def reach(self, fam):
        """the declarations that a move of these slots can change, besides their users"""
        out = {i for i in list(self.loose0) + list(self.same0) if any(self.vis(self.S[x], i) for x in fam)}
        for x in fam:
            if self.S[x].kind == 3:                     # an instance reaches every declaration that uses what it depends on
                ds = [set(self.S[d].users) for d in self.idep.get(x, ())]
                out |= {(i if i >= 0 else -i - 1) for i in (set.intersection(*ds) if ds else self.everyone())}
        return out

    def try_merge(self, a, b):
        """b becomes a (a is declared first)"""
        A, B = self.S[a], self.S[b]
        if A.forced or B.forced: return False
        if (A.kind == 3) != (B.kind == 3): return False
        if A.fixed and B.fixed and A.fixed != B.fixed: return False
        ua, ub = A.users, B.users
        if ua & ub: return False
        old = (A.cmd, A.seq, A.fixed)
        last = max(((i if i >= 0 else -i - 1) for i in ub), default=0)
        # a must still be in scope where b is used
        for _ in range(4):
            e = self.endc(A.cmd)
            if last < e: break
            sec = max((s for s in self.kept_secs if s['a'] < A.cmd and (s['b'] is None or A.cmd < s['b'])), key=lambda s: s['a'])
            if not self.hoistable(A, sec['a']): A.cmd, A.seq, A.fixed = old; return False
            A.cmd = sec['a']
        else:
            A.cmd, A.seq, A.fixed = old; return False
        self.parent[b] = a; B.alive = False; A.users = ua | ub
        A.fixed = A.fixed or B.fixed
        who = {(i if i >= 0 else -i - 1) for i in A.users}
        self.anch(); self.refresh(); self.remap_kinds(who); who |= self.reach([A.id])
        ok = not self.bad(who)
        if ok and A.kind != 3:
            # instances that belong to both are now the same or both come in: merge equal ones
            pass
        if ok:
            c = self.total()
            if c < self.cur: self.cur = c; A.names += B.names; return True
        self.parent[b] = b; B.alive = True; A.users = ua; A.cmd, A.seq, A.fixed = old
        self.anch(); self.refresh(); self.remap_kinds(who)
        return False

    def take_type(self, X, Y):
        """X replaces Y: it needs a type if Y had one that somebody needs"""
        if X.ty or not Y.ty or X.kind == 3 or not self.typed(Y): return True
        p = self.pos(X)
        if any(not isinstance(q, str) and self.pos(self.S[self.find(q[0])]) >= p for q in Y.ty): return False
        X.ty = list(Y.ty); org = X.cmd
        txt = ''.join(q if isinstance(q, str) else ' ' for q in X.ty)
        lo, hi = min(X.cmd, Y.cmd), max(X.cmd, Y.cmd)
        if not self.free_since(txt, lo, hi, False): return False
        ats = {x.atoms[0] for x in self.F.cmds if x.word == 'local notation' and lo <= x.i < hi and x.atoms}
        return not (ats and any(t[3] in ats for t in golf.ltoks(txt)))

    def hoistable(self, s, a):
        """can the declaration of s move in front of command a?"""
        for z in s.ty:
            if not isinstance(z, str):
                t = self.S[self.find(z[0])]
                if t.cmd >= a: return False
        txt = ''.join(z if isinstance(z, str) else ' ' for z in s.ty)
        if s.ty and (('slot', s.org) in self.nohoist or not self.free_since(txt, a, s.cmd, False)): return False
        ats = {x.atoms[0] for x in self.F.cmds if x.word == 'local notation' and a <= x.i < s.cmd and x.atoms}
        if ats and any(t[3] in ats for t in golf.ltoks(txt)): return False
        return True

    def group(self, s):
        """the instances that belong to a slot"""
        out = []
        for t in self.inst:
            ds = {d for d in self.vdeps(t.id)}
            if ds and max(ds, key=lambda d: self.pos(self.S[d])) == s: out.append(t.id)
        return out

    def vdeps(self, t):
        """variables that are not instances and that the instance t depends on"""
        ds = set(self.idep[t])
        while any(self.S[d].kind == 3 for d in ds):
            ds = {e for d in ds for e in (self.idep[d] if self.S[d].kind == 3 else [d])}
        return ds

    def try_family(self, a, b):
        """merge b into a together with the instances of b"""
        z = self.snapshot(); cur = self.cur; lg = collections.Counter(self.log)
        A, B = self.S[a], self.S[b]
        if A.forced or B.forced: return False
        ga = self.group(a); gb = self.group(b)
        ka = {}
        for t in ga: ka.setdefault(tuple((x if isinstance(x, str) else ('*' if self.find(x[0]) == a else self.find(x[0]), x[1])) for x in self.S[t].key), t)
        pairs = []
        for t in gb:
            k = tuple((x if isinstance(x, str) else ('*' if self.find(x[0]) == b else self.find(x[0]), x[1])) for x in self.S[t].key)
            if k in ka and not self.S[t].forced and not self.S[ka[k]].forced: pairs.append((ka[k], t))
        if A.users & B.users: return False
        if A.fixed and B.fixed and A.fixed != B.fixed: return False
        last = max(((i if i >= 0 else -i - 1) for i in B.users), default=0)
        fam = [a] + [x for x, y in pairs]
        for _ in range(4):
            bads = [x for x in fam if self.endc(self.S[x].cmd) <= last]
            if not bads: break
            for x in sorted(bads, key=lambda x: self.pos(self.S[x])):
                X = self.S[x]; sec = max((s for s in self.kept_secs if s['a'] < X.cmd and (s['b'] is None or X.cmd < s['b'])), key=lambda s: s['a'])
                if not self.hoistable(X, sec['a']): self.restore(z); self.cur = cur; return False
                X.cmd = sec['a']
        else:
            self.restore(z); self.cur = cur; return False
        for x, y in [(a, b)] + pairs:
            X, Y = self.S[x], self.S[y]
            if not self.take_type(X, Y): self.restore(z); self.cur = cur; return False
            self.parent[y] = x; Y.alive = False; X.users = X.users | Y.users; X.fixed = X.fixed or Y.fixed; X.names += Y.names
        who = {(i if i >= 0 else -i - 1) for i in A.users}
        self.anch(); self.refresh(); self.remap_kinds(who); who |= self.reach(fam)
        if not self.bad(who):
            c = self.total()
            if c < cur: self.cur = c; return True
        self.restore(z); self.cur = cur
        return False

    def merge_all(self):
        ch = True; rounds = 0
        while ch and rounds < 4:
            ch = False; rounds += 1
            order = sorted([s for s in self.S if s.alive], key=self.pos)
            for B in order:
                if not B.alive or B.kind == 3 and not self.idep.get(B.id): continue
                if B.key[0] == 'uid': continue
                kb = self.skey(B)
                for A in order:
                    if A is B: break
                    if not A.alive or not B.alive or (A.kind == 3) != (B.kind == 3) or self.skey(A) != kb: continue
                    if self.try_family(A.id, B.id): ch = True; self.log['merged'] += 1; break

    def promote(self):
        """header binders that fit a variable in scope"""
        for i in sorted(self.items):
            it = self.items[i]
            ch = True
            while ch:
                ch = False
                for q, t in enumerate(it):
                    if q in self.use[i] or t.raw or not t.ment or t.kind != 3 and t.name in ('', '_') or (self.rec[i] and t.o == 'h'): continue
                    if any(d not in self.use[i] for d in t.deps): continue
                    if self.mode.get(i, 0) >= 1: continue
                    k = self.ikey(i, q)
                    if k is None: continue
                    for s in sorted([s for s in self.S if s.alive], key=self.pos):
                        if (s.kind == 3) != (t.kind == 3) or not self.vis(s, i): continue
                        fixed = s.ty or self.anchored.get(s.id)
                        if fixed and self.skey(s) != k: continue
                        if not fixed and t.typed: continue
                        if q in self.prots[i] and s.fixed not in (None, t.name): continue
                        if self.put(i, q, s): ch = True; break

    def put(self, i, q, s):
        """item q of declaration i becomes slot s, with its instances where they fit"""
        it = self.items[i]; old = dict(self.use[i]); ou = set(s.users); of = s.fixed
        if s.id in {self.find(y) for y in old.values()}: return False
        self.use[i][q] = s.id
        add = [s]
        for o in it[q].own:
            if o in self.use[i] or any(d not in self.use[i] for d in it[o].deps): continue
            k = self.ikey(i, o)
            for t in self.inst:
                if self.vis(t, i) and self.skey(t) == k: self.use[i][o] = t.id; add.append(t); break
        for t in add: t.users = t.users | {i}
        if q in self.prots[i]: s.fixed = it[q].name
        self.remap_kinds([i])
        if self.check(i):
            h = self.hc[i]; self.hc[i] = self.hcost(i); c = self.total()
            if c < self.cur:
                self.cur = c; self.log['from headers'] += 1; return True
            self.hc[i] = h
        self.use[i] = old; s.users = ou; s.fixed = of
        for t in add[1:]: t.users = t.users - {i}
        self.remap_kinds([i])
        return False

    def new_slot(self, i, q, cmd):
        t = self.items[i][q]; s = S(); s.id = len(self.S); self.seq += 1
        s.kind = t.kind; s.ty = [z if isinstance(z, str) else (self.use[i][z[0]], z[1]) for z in t.refs] if (t.typed or t.kind == 3) else []
        s.key = [z if isinstance(z, str) else (self.use[i][z[0]], z[1]) for z in t.key]; s.pp = None
        s.cmd = cmd; s.seq = self.seq; s.names = collections.Counter(); s.name = None; s.fixed = None; s.users = set(); s.alive = True; s.forced = False
        s.ty0 = [z if isinstance(z, str) else (self.use[i].get(z[0], -1), z[1]) for z in t.refs0] if t.refs0 else None
        if s.ty0 and any(not isinstance(z, str) and z[0] < 0 for z in s.ty0): s.ty0 = None
        s.src = t.src if t.kind == 3 else ''; s.org = ('new', i, q); s.idep = [self.use[i][d] for d in t.deps]
        self.S.append(s); self.parent.append(s.id); return s

    def create(self):
        """a new variable for binders that several headers write out"""
        groups = collections.defaultdict(list)
        for i, it in self.items.items():
            if self.mode.get(i, 0) >= 1: continue
            for q, t in enumerate(it):
                if q in self.use[i] or t.raw or not t.ment or t.kind == 3 or t.name in ('', '_') or (self.rec[i] and t.o == 'h'): continue
                if ' '.join(z[3] for z in golf.ltoks(t.ty)) in self.opts.get('nonew', ()): continue
                groups[(t.canon,)].append((i, q))
        ch = False
        for g in sorted(groups.values(), key=lambda g: -len(g) * (3 + cost(self.items[g[0][0]][g[0][1]].ty))):
            g = [(i, q) for i, q in g if q not in self.use[i] and all(d in self.use[i] for d in self.items[i][q].deps)]
            if not g: continue
            seen = {}
            for i, q in sorted(g): seen.setdefault(self.ikey(i, q), []).append((i, q))
            for k, gg in seen.items():
                if len({i for i, q in gg}) < 2 or k is None: continue
                if self.make_new(gg): ch = True
        return ch

    def make_new(self, gg):
        z = self.snapshot(); cur = self.cur
        i0, q0 = next(((i, q) for i, q in gg if self.items[i][q].typed), gg[0])
        for wide in (True, False):
            cmd = i0
            if wide:
                last = max(i for i, q in gg); t = self.items[i0][q0]
                s = self.new_slot(i0, q0, cmd)
                for _ in range(4):
                    if last < self.endc(s.cmd): break
                    sec = max((x for x in self.kept_secs if x['a'] < s.cmd and (x['b'] is None or s.cmd < x['b'])), key=lambda x: x['a'])
                    if not self.hoistable(s, sec['a']): break
                    s.cmd = sec['a']
            else: s = self.new_slot(i0, q0, cmd)
            own = {}
            for o in self.items[i0][q0].own:
                if o in self.use[i0] or any(d != q0 and d not in self.use[i0] for d in self.items[i0][o].deps): continue
                self.use[i0][q0] = s.id; t = self.new_slot(i0, o, s.cmd); own[o] = t; del self.use[i0][q0]
            self.anch(); self.refresh()
            n = 0; done = set()
            self.cur = INF
            for i, q in gg:
                if i in done or not self.vis(s, i): continue
                self.cur = INF
                if self.put(i, q, s): n += 1; done.add(i)
            self.anch(); self.refresh(); self.remap_kinds()
            if n >= 2 and not self.bad(self.everyone()):
                c = self.total()
                if c < cur: self.cur = c; self.log['new variables'] += 1; return True
            self.restore(z); self.cur = cur
        return False

    def pool(self):
        """untyped variables that are never used together share one name"""
        ch = True
        while ch:
            ch = False
            fr = [s for s in sorted((s for s in self.S if s.alive), key=self.pos) if s.kind != 3 and not self.typed(s) and not self.anchored.get(s.id) and not self.untypable(s)]
            for x, B in enumerate(fr):
                if not B.alive: continue
                for A in fr[:x]:
                    if A.alive and self.try_merge(A.id, B.id): ch = True; self.log['shared names'] += 1; self.S[A.id].ty = []; break

    def untypable(self, s):
        """some user needs the type and gets it from elsewhere"""
        for u in s.users:
            if u < 0: return True
            for q, sl in self.use[u].items():
                if self.find(sl) == s.id and self.need(u, q): return True
        return False

    def free_types(self):
        for s in self.S:
            if s.alive and s.kind != 3 and s.ty and not s.forced and not self.typed(s) and not self.untypable(s):
                old = s.ty, s.ty0; s.ty0 = s.ty; s.ty = []; self.anch()
                if self.bad({(i if i >= 0 else -i - 1) for i in s.users} | self.reach([s.id])): s.ty, s.ty0 = old; self.anch(); continue
                self.log['types dropped'] += 1
        self.anch(); self.refresh()

    def unused(self):
        """variables that nothing needs any more"""
        ch = True
        while ch:
            ch = False
            for s in self.S:
                if s.alive and not s.users and not self.anchored.get(s.id):
                    # it may fix the type of another variable
                    ref = [self.S[self.find(z[0])] for z in s.ty if not isinstance(z, str)]
                    nd = [r for r in ref if not r.ty and r.kind != 3]
                    s.alive = False; self.anch(); w = [u if u >= 0 else -u - 1 for r in nd for u in r.users]
                    if w and self.bad(w):
                        # without it a type has to be written elsewhere
                        ok = False; old = [(r, r.ty) for r in nd]
                        for r in nd:
                            for u in sorted(r.users):
                                if u >= 0 and not r.ty:
                                    for q, sl in self.use[u].items():
                                        if self.find(sl) == r.id and self.items[u][q].typed and self.items[u][q].ty:
                                            z = [z if isinstance(z, str) else (self.use[u].get(z[0]), z[1]) for z in self.items[u][q].refs]
                                            if all(isinstance(k, str) or k[0] is not None and self.pos(self.S[self.find(k[0])]) < self.pos(r) for k in z) and self.free_since(''.join(k if isinstance(k, str) else ' ' for k in z), r.cmd, u, False): r.ty = z; break
                        self.anch(); self.refresh(); t = self.total()
                        if t < self.cur and not self.bad(self.everyone()): ok = True; self.cur = t; self.log['type written'] += 1
                        if not ok:
                            for r, z in old: r.ty = z
                            s.alive = True; self.anch(); self.refresh(); continue
                    ch = True; self.log['unused'] += 1
            self.anch(); self.refresh(); self.remap_kinds()

    def points(self):
        """fewer `variable` lines"""
        ch = True
        while ch:
            ch = False
            by, ev = self.lines(); pts = sorted(set(by) | set(ev))
            for p, c in zip(pts, pts[1:]):
                if not by.get(c): continue
                old = [(s, s.cmd) for s in by[c]]
                if self.endc(p) != self.endc(c) or any(s.forced for s in by[c]): continue
                if not all(self.hoistable(s, p) or all(isinstance(z, str) or self.S[self.find(z[0])].cmd <= p or self.S[self.find(z[0])] in by[c] for z in s.ty) and self.movable(s, p) for s in by[c]): continue
                for s, _ in old: s.cmd = p
                self.refresh()
                t = self.total()
                if t < self.cur and not self.bad(self.everyone()): self.cur = t; ch = True; self.log['lines joined'] += 1; break
                for s, k in old: s.cmd = k
                self.refresh()

    def movable(self, s, p):
        txt = ''.join(z if isinstance(z, str) else ' ' for z in s.ty)
        if s.ty and (('slot', s.org) in self.nohoist or not self.free_since(txt, p, s.cmd, False)): return False
        ats = {x.atoms[0] for x in self.F.cmds if x.word == 'local notation' and p <= x.i < s.cmd and x.atoms}
        return not (ats and any(t[3] in ats for t in golf.ltoks(txt)))

    # ------------------------------------------------------------ all together
    def run3(self, verbose=False):
        t0 = time.time()
        for z in range(3):
            self.log = collections.Counter(); self.map = {}; self.items = {}
            self.build(); self._end = {}; self.oldc = {}
            self.nv = {i: sum(1 for t in it if t.o == 'v') for i, it in self.items.items()}
            for i in self.items:
                r = self.ok[i]; c = cost(self.bycmd[i].text[r['at']:r['endb']])
                if c < self.hcost(i): self.oldc[i] = c
            self.hc = {i: self.hcost(i) for i in self.items}
            self.refresh(); self.remap_kinds(); self.extras(); self.noanchor()
            w = [i for i in self.everyone() if (i in self.items or i in self.keptD) and not self.check(i)]
            if not w: break
            self.log['bad at start'] = len(w); self.badstart = w
            if z == 2: break
            for i in w:
                if i in self.items: self.mode[i] = 2
                else: self.p1[i]['ok'] = False
        self.cur = self.total(); start = self.cur
        trace = [('start', self.cur)]

        if not getattr(self, 'steps', True): self.secs = 0; self.trace = trace; return 0
        def step(nm, f):
            f(); self.cur = self.total(); trace.append((nm, self.cur))
            if verbose: print(nm, self.cur, 'bad', [i for i in self.everyone() if self.bad([i])])
        step('unused', self.unused); step('sections', self.drop_sections); step('types', self.free_types)
        step('merge', self.merge_all); step('promote', self.promote)
        for _ in range(3):
            if not self.create(): break
            self.cur = self.total(); self.promote()
        self.cur = self.total(); trace.append(('create', self.cur))
        step('merge2', self.merge_all); step('types2', self.free_types); step('unused2', self.unused); step('pool', self.pool); step('points', self.points)
        self.badend = [i for i in self.everyone() if self.bad([i])]
        if self.badend: self.log['bad at end'] = len(self.badend)
        self.trace = trace; self.secs = time.time() - t0
        return start - self.cur

    def protected(self, x, t):
        if t.kind == 3 or not t.name: return False
        return any((c.split('.')[-1].strip('«»'), t.name) in self.named for c in x.info.get('consts', []))

    # ------------------------------------------------------------ back to text (the emitter of p2 works on self.slots)
    def text3(self):
        by, ev = self.lines(); wty = {}
        for p in by: wty.update(self.linecost(by[p])[1])
        self.slots = {}; self.uidslot = {u: self.find(s) for u, s in self.slotof.items() if self.S[self.find(s)].alive}
        for s in self.S:
            if not s.alive: continue
            t = p2.Slot(); t.id = s.id; t.kinds = [(s.cmd, 3 if s.kind == 3 else self.first[s.id])]
            t.key = (); t.ty = [z if isinstance(z, str) else (self.find(z[0]), z[1]) for z in wty[s.id]] if wty.get(s.id) else []
            t.pos = (s.cmd, s.seq); t.end = None; t.fixed = s.fixed; t.names = collections.Counter(); t.uid = None; t.name = None; t.uses = len(s.users); t.deps = []; t.orig = ''
            self.slots[s.id] = t
        for i, l in ev.items():
            for s, k in l: self.slots[s.id].kinds.append((i, k))
        self.map = {}
        for i, it in self.items.items():
            self.map[i] = {q: (self.find(self.use[i][q]) if q in self.use[i] else 'H') for q in range(len(it))}
            for q, y in self.map[i].items():
                if y != 'H' and it[q].name: self.slots[y].names[it[q].name] += 1
        for i, (w, inc) in self.keptD.items():
            for u in w:
                v = self.F.vars[u]
                if v.name: self.slots[self.uidslot[u]].names[v.name] += 1
        for i, w in self.nota.items():
            for u in w:
                v = self.F.vars[u]
                if v.name: self.slots[self.uidslot[u]].names[v.name] += 1
        for s in self.S:
            if s.alive and s.kind == 3 and s.src: self.slots[s.id].names[root(s.src)] += 1
            if s.alive and s.kind != 3 and not self.slots[s.id].names and not isinstance(s.org, tuple): self.slots[s.id].names[self.F.vars[s.org].name] += 1
        kept = {id(s) for s in self.kept_secs}
        self.dropped = {s['a'] for s in self.sec if id(s) not in kept} | {s['b'] for s in self.sec if id(s) not in kept and s['b'] is not None}
        self.forbid = collections.defaultdict(set)
        for i, qs in self.prots.items():                # a protected name in the header keeps its name
            hn = {self.items[i][q].name for q in qs if self.map[i][q] == 'H'}
            for y in self.map[i].values():
                if hn and y != 'H': self.forbid[y] |= hn
        for x in self.F.cmds:
            if not x.decl: continue
            r = self.p1.get(x.i)
            if not r or r.get('kw') not in ('structure', 'inductive', 'class', 'class inductive'): continue
            if x.i in self.items: mine = {y for y in self.map[x.i].values() if y != 'H'}
            else: mine = {self.uidslot[u] for u in self.keptD[x.i][0]}
            ws = self.words(x.text); fn = self.fnames(x); old = {v.name for v in x.vars if v.name}
            for y in mine: self.forbid[y] |= {z for z in fn if z != self.S[y].fixed}
            for s in self.S:
                if s.alive and s.kind != 3 and s.id not in mine and self.vis(s, x.i): self.forbid[s.id] |= ws - ({s.fixed} & old)
        for x in self.F.cmds:                           # a declaration cannot have the short name of a variable in scope
            r = self.p1.get(x.i) if x.decl else None
            if r and r.get('name'):
                nm = root(r['name'].split('.')[-1]) or r['name'].split('.')[-1].strip('«»')
                for s in self.S:
                    if s.alive and s.kind != 3 and self.vis(s, x.i): self.forbid[s.id].add(nm)
        self.avoid = collections.defaultdict(set)       # names that mean something else in a declaration that uses the variable
        for x in self.F.cmds:
            if x.i in self.items: ys = {y for y in self.map[x.i].values() if y != 'H'}; own = {self.items[x.i][q].name for q, y in self.map[x.i].items() if y != 'H'}
            elif x.i in self.keptD or x.i in self.nota:
                us = self.keptD[x.i][0] if x.i in self.keptD else self.nota[x.i]
                ys = {self.uidslot[u] for u in us}; own = {self.F.vars[u].name for u in us}
            else: continue
            ws = self.words(x.text) - own
            for y in ys: self.avoid[y] |= ws
        self.choose_names()
        return self.emit()


if __name__ == '__main__':
    os.makedirs('out3', exist_ok=True)
    for rel in sys.argv[1:]:
        F, p1 = p2.load(rel)
        P = Plan3(F, p1, {}); g = P.run3(); t = P.text3()
        a = golf.count(F.raw.decode('utf-8')); b = golf.count(t)
        print(rel, a, '->', b, a - b, f'({100*(a-b)/a:.1f}%) planned', g, dict(P.log), 'trace', P.trace, f'{P.secs:.0f}s', flush=True)
        open('out3/' + rel.replace('/', '.'), 'w', encoding='utf-8', newline='\n').write(t)
