"""gd.py FILE OUTDIR [SECONDS] [K/N]: look for shorter proofs in one file (or in every N-th command of it).

A proof is held as a tree: a tactic block is a list of steps, a step is a list of atoms (tokens), and
an atom can be a nested block.  Every change is first tried on the recorded goal of the step alone;
the whole command is elaborated again at the end.  Accepted commands go to OUTDIR as json lines."""
import collections, hashlib, json, os, re, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
import golf

C1 = ["assumption", "rfl", "simp", "omega", "positivity", "norm_num", "simpa", "ring", "linarith", "tauto",
      "fun_prop", "grind", "simp_all", "infer_instance", "field_simp", "gcongr", "abel", "decide", "nlinarith",
      "norm_cast", "module", "ac_rfl", "contradiction"]
C1.remove("decide")
BY = ["tauto", "positivity", "simp", "grind", "omega", "simp_all", "decide", "fun_prop", "norm_num", "linarith", "simpa"]
STAT = collections.Counter()
GAIN = collections.Counter()


def cost(text):
    return golf.count(text)


class Atom:
    __slots__ = ("ws", "text", "cost", "seq", "a", "b")

    def __init__(self, ws, text, cost, seq=None, a=-1, b=-1):
        self.ws, self.text, self.cost, self.seq, self.a, self.b = ws, text, cost, seq, a, b

    def total(self):
        return self.seq.total() if self.seq else self.cost


class Item:
    """One step of a block."""
    def __init__(self, sep, atoms, s, e, col, a, b):
        self.sep, self.atoms, self.s, self.e, self.col, self.a, self.b = sep, atoms, s, e, col, a, b
        self.fresh = False      # replaced by a closing step: nothing recorded inside any more

    def total(self):
        return sum(x.total() for x in self.atoms)

    def render(self, sorry=False):
        return render(self.atoms, sorry)


class Seq:
    def __init__(self, items, a, b):
        self.items, self.a, self.b = items, a, b
        self.closes = False     # the block closes its only goal: `sorry` may stand for it

    def total(self):
        return sum(x.total() for x in self.items) + sum(x.sep.count(";") for x in self.items[1:])

    def render(self, sorry=False, i=0, j=None):
        its = self.items[i:j]
        return "".join((x.sep if k else "") + x.render(sorry) for k, x in enumerate(its))


WORD_END = re.compile(r"[\w'!?»₀-₉ₐ-ₜ]$")
WORD_START = re.compile(r"[\w«.‖]")


def render(atoms, sorry=False):
    out = []
    prev = ""
    for k, x in enumerate(atoms):
        t = ("sorry" if sorry and x.seq.closes else x.seq.render(sorry)) if x.seq else x.text
        ws = x.ws if k else ""
        if k and not ws and prev and WORD_END.search(prev[-1]) and WORD_START.match(t):
            ws = " "
        out.append(ws); out.append(t)
        prev = t or prev
    return "".join(out)


def lex(text, ws=""):
    """Atoms of a short piece of text."""
    out = []; e = 0
    for a, b, c, s in golf.toks(text):
        out.append(Atom(text[e:a] if out else ws, s, c)); e = b
    return out


def edited(atoms, p, q, repl=None):
    """atoms with [p, q) removed or replaced by the text repl."""
    if repl is not None:
        new = lex(repl, atoms[p].ws)
        rest = atoms[q:]
        if rest and not rest[0].ws and not rest[0].text.startswith((")", "]", ",", "⟩", "}")):
            rest = [Atom(" ", rest[0].text, rest[0].cost, rest[0].seq, rest[0].a, rest[0].b)] + rest[1:]
        return atoms[:p] + new + rest
    rest = atoms[q:]
    if rest and "\n" not in rest[0].ws:
        ws = atoms[p].ws or rest[0].ws
        if ws != rest[0].ws:
            r = rest[0]
            rest = [Atom(ws, r.text, r.cost, r.seq, r.a, r.b)] + rest[1:]
    return atoms[:p] + rest


def matching(atoms):
    m = {}; st = []
    for k, x in enumerate(atoms):
        if x.seq: continue
        if x.text in golf.OPEN: st.append(k)
        elif x.text in golf.CLOSE and st:
            o = st.pop(); m[o] = k; m[k] = o
    return m


def spans(atoms, nodes=(), maxlen=6):
    """Candidate edits (gain, p, q, replacement) of a list of atoms."""
    n = len(atoms); m = matching(atoms); c = [x.total() for x in atoms]
    br = [not x.seq and (x.text in golf.OPEN or x.text in golf.CLOSE) for x in atoms]
    seen = set(); out = []

    def add(p, q):
        if (p, q) in seen or (p == 0 and q == n): return
        seen.add((p, q))
        if any(br[k] and not (p <= m.get(k, -1) < q) for k in range(p, q)): return
        g = sum(c[p:q])
        out.append((g, p, q, None))
        if g > 1 and atoms[p].text not in (",", ":", ":=", "|", "using", "at", "with", "·"):
            out.append((g - 1, p, q, "_"))
            if q - p > 1 and (q == n or atoms[q].text in (")", "]", ",", "⟩", "}")): out.append((g - 1, p, q, ".."))
    for p in range(n):
        for l in range(1, maxlen + 1):
            if p + l <= n: add(p, p + l)
    pos = {x.a: k for k, x in enumerate(atoms) if x.a >= 0}; end = {x.b: k + 1 for k, x in enumerate(atoms) if x.b >= 0}
    for a, b in nodes:
        if a in pos and b in end and end[b] > pos[a]: add(pos[a], end[b])
    for o, k in m.items():
        if o < k: out.append((2, o, k, "()"))
    out.sort(key=lambda t: -t[0])
    return out


def do(atoms, ed):
    g, p, q, r = ed
    if r == "()": return edited(edited(atoms, q, q + 1), p, p + 1)
    return edited(atoms, p, q, r)


TIMES = collections.defaultdict(lambda: [0, 0, 0])      # head word: tries, ms, successes
STUCK = []


def request(w, m, limit=20):
    f = w.ask(dict(m, ms=int(limit * 1000)))        # Lean stops the work by itself after this time
    try:
        r = f.result(timeout=limit + 60)
    except TimeoutError:
        STUCK.append((time.time(), m, f)); STAT["stuck"] += 1
        print("STUCK", m.get("op"), repr(m.get("text", ""))[:200], flush=True)
        return {"ok": False, "ms": limit * 1000, "why": "stuck"}
    if r.get("why") == "time": STAT["time"] += 1
    if m["op"] in ("local", "tclose") and (m.get("close") or m["op"] == "tclose"):
        x = TIMES[m["op"][0] + " " + (m["text"].split() or ["?"])[0] + ("[" if "[" in m["text"] else "")]
        x[0] += 1; x[1] += r.get("ms", 0); x[2] += bool(r["ok"])
    return r


class Command:
    """One command of the file with everything recorded about it."""
    def __init__(self, w, c, text, deadline):
        self.w, self.c, self.i, self.text, self.deadline = w, c, c["i"], text, deadline
        self.ok = False
        t0 = time.time()
        with SEM: st = tr = request(w, {"op": "base", "i": self.i, "text": text}, 900)
        if not st["ok"]: STAT["base failed"] += 1; return
        self.basems = st["ms"]
        raw = text.encode("utf-8")
        # byte offsets to character offsets
        self.ch = ch = [0] * (len(raw) + 2)
        k = 0
        for j, x in enumerate(raw):
            if x & 0xC0 != 0x80:
                ch[j] = k; k += 1
            else: ch[j] = k
        ch[len(raw)] = ch[len(raw) + 1] = k
        self.S = [(ch[s[0]], ch[s[1]], s[2], s[3], s[4]) for s in st["steps"]]
        self.at = collections.defaultdict(list)
        for k, s in enumerate(self.S): self.at[(s[0], s[1], s[2])].append(k)
        self.terms = [(ch[x[0]], ch[x[1]], x[2], x[3]) for x in st["terms"]]
        self.idents = [(ch[x[0]], ch[x[1]], x[2], x[3], x[4], x[5]) for x in st["idents"]]
        self.toks = golf.toks(text)
        self.nodes = []
        self.seqs = []
        self.walk(tr["tree"])
        self.top = self.atoms(0, len(text), self.seqs)
        self.edits = []         # (object, field, old value): undone in reverse order
        self.lock = threading.Lock()
        self.ok = True

    # -- structure -------------------------------------------------------------------------------
    def walk(self, t):
        """Collect the tactic blocks (outermost first) and the ranges of the nodes."""
        if not t: return
        ch = self.ch

        def go(t, seqs):
            k, a, b, kids = t[0], ch[t[1]], ch[t[2]], t[3:]
            if k in ("", "ident"): return
            self.nodes.append((a, b))
            if k == "Lean.Parser.Tactic.tacticSeq1Indented" and kids and isinstance(kids[0], list) and kids[0]:
                its = []
                for x in kids[0][3:]:
                    if x and x[0] != "": its.append((x, []))
                if its:
                    seqs.append((ch[kids[0][1]], ch[its[-1][0][2]], its))
                    for x, sub in its: go(x, sub)
                    return
            for x in kids:
                if isinstance(x, list) and x: go(x, seqs)
        go(t, self.seqs)

    def atoms(self, a, b, seqs):
        out = []; e = None; k = 0
        seqs = sorted(seqs, key=lambda s: s[0])
        import bisect
        i = bisect.bisect_left(self.toks, (a,))
        while i < len(self.toks) and self.toks[i][0] < b:
            x = self.toks[i]
            ws = "" if e is None else self.text[e:x[0]]
            if k < len(seqs) and x[0] >= seqs[k][0]:
                sa, sb, its = seqs[k]; k += 1
                out.append(Atom(ws, None, 0, self.seq(sa, sb, its), sa, sb))
                while i < len(self.toks) and self.toks[i][0] < sb: i += 1
                e = sb
                continue
            out.append(Atom(ws, x[3], x[2], None, x[0], x[1])); e = x[1]; i += 1
        return out

    def seq(self, a, b, its):
        items = []; prev = None
        for x, sub in its:
            sa, sb = self.ch[x[1]], self.ch[x[2]]
            ks = self.at.get((sa, sb, x[0]), [])
            s = ks[0] if len(ks) == 1 else None
            col = sa - (self.text.rfind("\n", 0, sa) + 1)
            items.append(Item("" if prev is None else self.text[prev:sa], self.atoms(sa, sb, sub), s, s, col, sa, sb))
            prev = sb
        q = Seq(items, a, b)
        f, l = items[0].s, items[-1].e
        q.closes = f is not None and l is not None and len(self.S[f][3]) >= 1 and self.S[l][4] == self.S[f][3][1:]
        return q

    # -- checks ----------------------------------------------------------------------------------
    def left(self):
        return self.deadline - time.time()

    def local(self, s, e, col, text, hb, close=False):
        STAT["local"] += 1
        m = {"op": "local", "i": self.i, "s": s, "e": s if e is None else e, "text": " " * col + text, "hb": hb}
        if close: m["close"] = 1
        with SEM: r = request(self.w, m)
        STAT["local ms"] += r.get("ms", 0)
        return r

    def full(self, text, hb=0, sorry=False):
        STAT["full"] += 1
        m = {"op": "try", "i": self.i, "text": text, "hb": hb, "quiet": 1}
        if sorry: m["sorry"] = 1
        with SEM: r = request(self.w, m, 300)
        STAT["full ms"] += r.get("ms", 0)
        return r

    def set(self, obj, field, new, kind, gain):
        with self.lock:
            self.edits.append((obj, field, getattr(obj, field), new, kind, gain))
            setattr(obj, field, new)

    def render(self, sorry=False):
        return render(self.top, sorry)

    # -- moves -----------------------------------------------------------------------------------
    def tail(self, q, i):
        """The step after which the first goal before step i is closed, or None."""
        s = q.items[i].s
        if s is None or not self.S[s][3]: return None
        rest = self.S[s][3][1:]
        for j in range(i, len(q.items)):
            e = q.items[j].e
            if e is None: continue
            if self.S[e][4] == rest: return j
        return None

    def hints(self, a, b):
        """Names used between a and b that stand for constants or for hypotheses from outside."""
        out = []; inside = {self.text[x[0]:x[1]] for x in self.idents if a <= x[0] and x[1] <= b and x[5]}
        for x in self.idents:
            if not (a <= x[0] and x[1] <= b) or x[5]: continue
            t = self.text[x[0]:x[1]]
            if x[2]:
                h = x[2] if "." in t or t.startswith(".") else t
                if "«" in h or "_" == h[:1] or "._" in h: h = t
            else:
                if t.split(".")[0] in inside: continue
                h = t
            if x[2] in self.c["consts"]: continue       # the statement itself
            if h not in out: out.append(h)
        return out

    def replace_tail(self, q, i, m, text, kind, gain, close_step):
        old = q.items[i]
        it = Item(old.sep, lex(text), old.s, q.items[m].e, old.col, old.a, q.items[m].b)
        it.fresh = True
        self.set(q, "items", q.items[:i] + [it] + q.items[m + 1:], kind, gain)

    def closers(self, q):
        """Try to finish the first goal at once at every step of the block."""
        i = 0
        while i < len(q.items) and self.left() > 0:
            m = self.tail(q, i)
            if m is None: i += 1; continue
            it = q.items[i]; last = q.items[m]
            tc = sum(x.total() for x in q.items[i:m + 1]) + sum(x.sep.count(";") for x in q.items[i + 1:m + 1])
            if tc < 2: i = i + 1; continue
            s, col = it.s, it.col
            rs = list(POOL2.map(lambda c: (c, self.local(s, last.e, col, c, 14000, True)), C1))
            ok = [(r["ms"], c) for c, r in rs if r["ok"]]
            if ok:
                ms, c = min(ok)
                self.replace_tail(q, i, m, c, "close " + c, tc - 1, s); i += 1; continue
            best = None
            if tc >= 5:
                hs = self.hints(it.a, last.b)
                jobs = []
                if 1 <= len(hs) <= 9 and 2 * len(hs) + 2 < tc:
                    for f in ("simp", "grind", "simp_all", "simpa"): jobs.append(f"{f} [{', '.join(hs)}]")
                for h in hs[:7]: jobs += [f"simpa using {h}", f"exact {h}", f"exact {h} ..", f"apply {h}"]
                jobs = [j for j in dict.fromkeys(jobs) if cost(j) < tc]
                rs = list(POOL2.map(lambda c: (c, self.local(s, last.e, col, c, 14000, True)), jobs))
                ok = [(cost(c), r["ms"], c) for c, r in rs if r["ok"]]
                if ok: best = min(ok)
            if tc >= 4 and (best is None or best[0] > 3):
                with SEM: r = request(self.w, {"op": "search", "i": self.i, "s": s, "hb": 30000}, 40)
                STAT["search"] += 1; STAT["search ms"] += r.get("ms", 0)
                for t in r.get("terms", [])[:6]:
                    t = " ".join(t.split())
                    if "sorry" in t or "?" in t or cost(t) >= (best[0] if best else tc): continue
                    if self.local(s, last.e, col, t, 30000, True)["ok"]: best = (cost(t), 0, t); STAT["search hit"] += 1
            if best and best[0] < tc:
                c = self.shrink_text(s, last.e, col, best[2])
                self.replace_tail(q, i, m, c, "hint " + c.split()[0], tc - cost(c), s); i += 1; continue
            i += 1

    def shrink_text(self, s, e0, col, text):
        """Shorten a closing step that was found, as long as it closes the goal."""
        cur = lex(text)
        for _ in range(3):
            eds = [e for e in spans(cur, maxlen=8)]
            rs = list(POOL2.map(lambda e: (e, self.local(s, e0, col, render(do(cur, e)), 20000, True)), eds))
            ok = [e for e, r in rs if r["ok"]]
            if not ok: break
            cur = do(cur, ok[0])
        return render(cur)

    def shorten(self, atoms, check, full_check, nodes, tag):
        """Delete or blank out pieces of a list of atoms."""
        cur = atoms; seen = set(); total = 0
        for rnd in range(4):
            if self.left() <= 0: break
            cand = []
            for e in spans(cur, nodes if rnd == 0 else ()):
                n = do(cur, e); t = render(n, True)
                if t in seen: continue
                seen.add(t); cand.append((e, t))
            res = list(POOL2.map(lambda x: check(x[1]) if self.left() > 0 else False, cand))
            ok = [e for (e, t), r in zip(cand, res) if r]
            STAT["span ok"] += len(ok); STAT["span"] += len(cand)
            if not ok: break
            base = cur; changed = False
            for g, p, q, r in ok:
                objs = base[p:q] if r != "()" else [base[p], base[q]]
                idx = {id(x): k for k, x in enumerate(cur)}
                ks = [idx.get(id(x)) for x in objs]
                if None in ks: continue
                if r != "()" and ks != list(range(ks[0], ks[0] + len(ks))): continue
                e2 = (g, ks[0], ks[-1] + (0 if r == "()" else 1), r)
                n = do(cur, e2)
                if changed and not check(render(n, True)): continue
                if not full_check(n): STAT["span full no"] += 1; continue
                cur = n; changed = True; total += g
            if not changed: break
        if cur is not atoms: return cur, total
        return None, 0

    def item(self, it):
        """Shorten one step, with the nested blocks out of the way where possible."""
        if it.fresh or it.s is None or self.left() <= 0: return
        full = it.render(); r0 = self.local(it.s, it.e, it.col, full, 400000)
        if not r0["ok"]:
            STAT["item unusable"] += 1; return
        hb = 9000 + 60 * r0["ms"]
        nested = [x for x in it.atoms if x.seq]
        if nested:
            r1 = self.local(it.s, it.e, it.col, it.render(True), 400000)
            if not r1["ok"]:
                for x in nested: x.seq.closes = False
            else: hb = 9000 + 60 * r1["ms"]
        chk = lambda t: self.local(it.s, it.e, it.col, t, hb)["ok"]
        fchk = (lambda n: True) if not nested else (lambda n: not any(x.seq for x in n) or
                                                   self.local(it.s, it.e, it.col, render(n), 400000)["ok"])
        nodes = [x for x in self.nodes if it.a <= x[0] and x[1] <= it.b]
        new, g = self.shorten(it.atoms, chk, fchk, nodes, "span")
        if new: self.set(it, "atoms", new, "span", g)

    def drop_items(self, q):
        """Remove whole steps, rename a named have to `this`, move a have used once to its use."""
        i = 0
        while i < len(q.items) - 1 and self.left() > 0:
            it = q.items[i]; last = q.items[-1]
            if it.s is None or last.e is None or it.fresh: i += 1; continue
            col = it.col

            def test(items, sorry=True):
                t = "".join((x.sep if k else "") + x.render(sorry) for k, x in enumerate(items))
                return self.local(it.s, last.e, col, t, 60000)["ok"]
            rest = q.items[i + 1:]
            if test(rest) and test(rest, False):
                g = it.total() + rest[0].sep.count(";")
                new = [Item(it.sep, rest[0].atoms, None, rest[0].e, rest[0].col, rest[0].a, rest[0].b)] + rest[1:]
                new[0].fresh = rest[0].fresh; new[0].s = rest[0].s
                self.set(q, "items", q.items[:i] + new, "drop step", g)
                continue
            at = it.atoms
            if len(at) > 3 and at[0].text in ("have", "let") and not at[1].seq and re.match(r"[^\W\d][\w'₀-₉]*$|«\w+»$", at[1].text or "") \
                    and at[1].text != "this":
                h = at[1].text
                ren = self.renamed(rest, h, "this")
                if ren is not None:
                    n0 = Item(it.sep, edited(at, 1, 2), it.s, it.e, it.col, it.a, it.b)
                    if test([n0] + ren) and test([n0] + ren, False):
                        self.set(q, "items", q.items[:i] + [n0] + ren, "this", 1); i += 1; continue
            i += 1

    def renamed(self, items, h, new):
        """Copies of the steps with the name h replaced; None if `new` occurs already."""
        n = [0]

        def atom(x):
            if x.seq:
                q = Seq([item(y) for y in x.seq.items], x.seq.a, x.seq.b); q.closes = x.seq.closes
                return Atom(x.ws, None, 0, q, x.a, x.b)
            if x.text == new or x.text.startswith(new + "."): raise ValueError
            if x.text == h or x.text.startswith(h + "."):
                n[0] += 1
                return Atom(x.ws, new + x.text[len(h):], x.cost, None, x.a, x.b)
            return x

        def item(y):
            z = Item(y.sep, [atom(x) for x in y.atoms], y.s, y.e, y.col, y.a, y.b); z.fresh = y.fresh
            return z
        try:
            return [item(y) for y in items]
        except ValueError:
            return None

    def proofs(self, atoms, check, kind):
        """Replace proof terms in a list of atoms by one of the names that call a closing tactic."""
        cur = atoms; total = 0
        pos = {x.a: k for k, x in enumerate(atoms) if x.a >= 0}; end = {x.b: k + 1 for k, x in enumerate(atoms) if x.b >= 0}
        todo = sorted(((sum(x.total() for x in atoms[pos[a]:end[b]]), a, b, t) for a, b, k, t in self.terms
                       if a in pos and b in end and end[b] > pos[a]), reverse=True)
        gone = []
        for g, a, b, t in todo:
            if g < 2 or self.left() <= 0 or any(x <= a and b <= y for x, y in gone): continue
            idx = {x.a: k for k, x in enumerate(cur) if x.a >= 0}; ide = {x.b: k + 1 for k, x in enumerate(cur) if x.b >= 0}
            if a not in idx or b not in ide: continue
            p, q = idx[a], ide[b]

            def close(c):
                with SEM: r = request(self.w, {"op": "tclose", "i": self.i, "t": t, "text": c, "hb": 9000})
                STAT["tclose"] += 1; STAT["tclose ms"] += r.get("ms", 0)
                return (r.get("ms", 0), c) if r["ok"] else None
            ok = sorted(x for x in POOL2.map(close, BY) if x)
            for ms, c in ok[:3]:
                if p > 0 and q < len(cur) and cur[p - 1].text == "(" and cur[q].text == ")": p2, q2 = p - 1, q + 1
                else: p2, q2 = p, q
                n = edited(cur, p2, q2, "By." + c)
                if check(n):
                    total += sum(x.total() for x in cur[p2:q2]) - 1; cur = n; gone.append((a, b)); STAT["proof hit"] += 1
                    break
        if cur is not atoms: return cur, total
        return None, 0

    def block(self, q):
        if self.left() <= 0: return
        t = time.time(); self.closers(q); STAT["s closers"] += time.time() - t
        jobs = []
        for it in q.items:
            if not it.fresh: jobs.append(it)
        for it in jobs:
            for x in it.atoms:
                if x.seq: self.block(x.seq)
        t = time.time()
        for it in jobs: self.item(it)
        STAT["s spans"] += time.time() - t; t = time.time()
        for it in jobs:
            if it.s is None: continue
            new, g = self.proofs(it.atoms, lambda n: self.local(it.s, it.e, it.col, render(n), 200000)["ok"], "proof")
            if new: self.set(it, "atoms", new, "proof", g)
        STAT["s proofs"] += time.time() - t; t = time.time()
        self.drop_items(q); STAT["s drop"] += time.time() - t

    def header(self):
        """Everything of the command outside the tactic blocks."""
        thm = bool(self.c["proofs"]) and len(self.c["proofs"]) == len(self.c["consts"])
        for x in self.top:
            if x.seq and not thm: x.seq.closes = False
        t0 = render(self.top, True)
        r0 = self.full(t0, 0, thm)
        if not r0["ok"]:
            STAT["header unusable"] += 1; return
        hb = 9000 + 60 * r0["ms"]
        chk = lambda t: self.full(t, hb, thm)["ok"]
        real = lambda n: self.full(render(n), 0, thm)["ok"]
        new, g = self.shorten(self.top, chk, real, self.nodes if len(self.top) < 400 else (), "header")
        if new: self.set(self, "top", new, "header", g)
        new, g = self.proofs(self.top, real, "proof")
        if new: self.set(self, "top", new, "header proof", g)

    def finish(self):
        """The new text if the whole command still works; undo single changes that break it."""
        t0 = cost(self.text)
        for attempt in range(12):
            if not self.edits: return None
            new = self.render()
            if new != self.text and cost(new) < t0:
                r = self.full(new, 0)
                if r["ok"]:
                    for e in self.edits: GAIN[e[4]] += e[5]
                    return new, r["ms"]
                self.err = r.get("err")
            else: return None
            # the first change after which the command fails
            done = []; ed = self.edits
            lo, hi = 0, len(ed)
            while hi - lo > 1:
                mid = (lo + hi) // 2
                self.wind(ed, mid)
                if self.full(self.render(), 0)["ok"]: lo = mid
                else: hi = mid
            self.wind(ed, hi - 1); STAT["undone"] += 1
            bad = ed[hi - 1]
            if os.environ.get("GOLF_DEBUG"):
                self.wind(ed, hi - 1); x0 = self.render(); self.wind(ed, hi); x1 = self.render(); r = self.full(x1, 0); self.wind(ed, hi - 1)
                import difflib
                print("UNDO", bad[4], r.get("err"), flush=True)
                for l in difflib.unified_diff(x0.split("\n"), x1.split("\n"), lineterm="", n=2): print("    ", l[:170])
            BAD[bad[4]] += 1
            keep = ed[:hi - 1]
            # later changes of other objects can be made again
            for e in ed[hi:]:
                if e[0] is not bad[0] and getattr(e[0], e[1]) is e[2]:
                    setattr(e[0], e[1], e[3]); keep.append(e)
            self.edits = keep
        return None

    def wind(self, ed, n):
        """Make exactly the first n changes."""
        for e in reversed(ed): setattr(e[0], e[1], e[2])
        for e in ed[:n]: setattr(e[0], e[1], e[3])

    def run(self):
        for x in list(self.top):
            if x.seq: self.block(x.seq)
        t = time.time(); self.header(); STAT["s header"] += time.time() - t
        return self.finish()


class DEPTH:
    n = 1


BAD = collections.Counter()
SEM = threading.Semaphore(int(os.environ.get("GOLF_JOBS", "5")))
POOL1 = ThreadPoolExecutor(4)
POOL2 = ThreadPoolExecutor(40)


def main():
    if os.environ.get("GOLF_TRACE"):
        import faulthandler; faulthandler.dump_traceback_later(float(os.environ["GOLF_TRACE"]), repeat=True, file=sys.stdout)
    rel, out = sys.argv[1], sys.argv[2]
    secs = float(sys.argv[3]) if len(sys.argv) > 3 else 1e9
    k, n = map(int, sys.argv[4].split("/")) if len(sys.argv) > 4 else (0, 1)
    only = os.environ.get("GOLF_ONLY")
    t0 = time.time(); os.makedirs(out, exist_ok=True)
    w = golf.Worker(rel, threads=4)
    print(f"{rel}: loaded in {time.time()-t0:.0f}s, {len(w.cmds)} commands, errors {sum(1 for c in w.cmds if c['errs'])}", flush=True)
    log = open(os.path.join(out, rel.replace("/", ".")[:-5] + f".{k}.jsonl"), "w", encoding="utf-8")
    todo = [c for c in w.cmds if c["consts"] and not c["errs"]]
    todo = [c for j, c in enumerate(todo) if j % n == k]
    if only: todo = [c for c in todo if c["i"] in set(map(int, only.split(",")))]
    todo.sort(key=lambda c: -len(c["text"]))
    tot = [0, 0]; lk = threading.Lock()

    def one(c):
        if time.time() - t0 > secs or w.p.poll() is not None: return
        a = cost(c["text"]); text = c["text"]; t = time.time(); best = None
        lim = min(t + max(90, 2.5 * a), t0 + secs + 60)
        for rnd in range(2):
            try:
                cmd = Command(w, c, text, lim)
                r = cmd.run() if cmd.ok else None
            except Exception as e:
                import traceback
                print("problem", c["i"], c["consts"][:1], traceback.format_exc()[-600:], flush=True); r = None
            if not r: break
            before, (text, ms) = text, r; best = (text, ms)
            if cost(before) - cost(text) < 3: break
        w.send({"op": "forget", "i": c["i"]})
        b = cost(text)
        with lk:
            tot[0] += a; tot[1] += b
            if best:
                log.write(json.dumps({"file": rel, "i": c["i"], "names": c["consts"][:3], "old": c["text"], "new": text, "saved": a - b,
                                      "ms": [c["ms"], best[1]]}, ensure_ascii=False) + "\n"); log.flush()
            print(f"{time.time()-t0:6.0f}s {c['i']:4d} {(c['consts'] or ['?'])[0][:60]:60s} {a:5d} -> {b:5d}  {time.time()-t:5.1f}s", flush=True)
    with ThreadPoolExecutor(int(os.environ.get("GOLF_CMDS", "3"))) as ex: list(ex.map(one, todo))
    before, after = tot
    print(f"{rel}: {before} -> {after} (-{before-after}) in {time.time()-t0:.0f}s"); print("gain", dict(GAIN)); print("undone", dict(BAD)); print({k: round(v) for k, v in STAT.items()}, flush=True)
    for k, v in sorted(TIMES.items(), key=lambda x: -x[1][1])[:45]: print(f"  {k:28s} tries {v[0]:5d}  {v[1]/1000:7.1f}s  ok {v[2]:4d}")
    w.close()


if __name__ == "__main__":
    main()
