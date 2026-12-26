"""A declaration taken apart by Lean's own syntax tree: prefix commands, keyword, name, binders,
statement and body, all as character ranges of the text of the command."""
import re, golf

P = "Lean.Parser."
BK = {P + "Term.explicitBinder": 0, P + "Term.implicitBinder": 1, P + "Term.strictImplicitBinder": 2, P + "Term.instBinder": 3}
SIG = {P + "Command.declSig", P + "Command.optDeclSig"}
VAL = {P + "Command.declValSimple", P + "Command.declValEqns", P + "Command.whereStructInst"}
DECLS = {P + "Command." + x: x for x in ("theorem", "definition", "abbrev", "instance", "structure", "inductive", "classInductive", "example", "opaque")}


class Binder:
    """kind 0 ( ) 1 { } 2 ⦃ ⦄ 3 [ ]; names as ranges; ty a range or None; other: default value or tactic."""
    __slots__ = ("kind", "names", "ty", "a", "b", "bare", "other")

    def __init__(s, kind, names, ty, a, b, bare=False, other=False):
        s.kind, s.names, s.ty, s.a, s.b, s.bare, s.other = kind, names, ty, a, b, bare, other


def offsets(raw):
    ch = [0] * (len(raw) + 1); k = 0
    for j, x in enumerate(raw):
        if x & 0xC0 != 0x80: k += 1
        ch[j] = k - 1
    ch[len(raw)] = k
    return ch


class Decl:
    def __init__(self, text, tree, base=0):
        """tree: nodes [kind, start, stop, ...] in bytes counted from `base`."""
        self.text = text; self.ok = False; self.why = ""
        ch = offsets(text.encode("utf-8"))
        self.c = lambda p: ch[p - base]
        self.prefix = []            # texts of the commands before `in`
        t = tree
        while t and t[0] == P + "Command.in":
            self.prefix.append((self.c(t[3][1]), self.c(t[3][2]), t[3][0]))
            t = t[-1]
        self.start = self.c(t[1])
        self.kind = None
        d = None
        if t[0] == "lemma": d = t; self.kind = "theorem"
        elif t[0] == P + "Command.declaration":
            for x in t[3:]:
                if x[0] in DECLS: d = x; self.kind = DECLS[x[0]]
        if d is None: self.why = t[0]; return
        self.node = d
        self.name = self.find(d, {P + "Command.declId"}, 3)
        self.name = self.name and (self.c(self.name[1]), self.c(self.name[2]))
        sig = self.find(d, SIG, 3)
        self.kw = self.keyword(d)
        self.binders = []; self.type = None
        # where the binders go: after the name, the priority or the keyword
        self.at = self.name[1] if self.name else self.kw[1]
        if not self.name:
            pr = self.find(d, {P + "Command.namedPrio"}, 3)
            if pr: self.at = self.c(pr[2])
        if sig:
            for x in sig[3:]:
                if x[0] == P + "Term.typeSpec": self.type = (self.c(x[-1][1]), self.c(x[-1][2]))
                elif x[0] == "null":
                    for y in x[3:]:
                        if y[0] == P + "Term.typeSpec": self.type = (self.c(y[-1][1]), self.c(y[-1][2]))
                        else: self.binders.append(self.binder(y))
        if None in self.binders: self.why = "binder"; return
        v = self.find(d, VAL, 3)
        self.val = v and (self.c(v[1]), self.c(v[2])); self.valkind = v and v[0]
        self.body = None
        if v and v[0] == P + "Command.declValSimple":
            kids = v[3:]
            if len(kids) >= 2: self.body = (self.c(kids[1][1]), self.c(kids[1][2]))
        self.ok = True

    def find(self, t, kinds, depth):
        for x in t[3:]:
            if isinstance(x, list) and x:
                if x[0] in kinds: return x
        if depth:
            for x in t[3:]:
                if isinstance(x, list) and x and x[0] not in ("", "ident") and x[0] not in VAL:
                    r = self.find(x, kinds, depth - 1)
                    if r: return r
        return None

    def keyword(self, t):
        words = ("theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "example", "opaque")
        for x in t[3:]:
            if x[0] == "" and x[3] in words: return self.c(x[1]), self.c(x[2])
            if x[0] not in ("", "ident") and x[0] not in VAL | SIG and x[0] != P + "Command.declModifiers":
                r = self.keyword(x)
                if r: return r
        return None

    def binder(self, y):
        a, b = self.c(y[1]), self.c(y[2])
        if y[0] == "ident" or y[0] == P + "Term.hole": return Binder(0, [(a, b)], None, a, b, True)
        if y[0] not in BK: return None
        k = BK[y[0]]; names = []; ty = None; other = False
        kids = y[4:-1]
        if k == 3:
            for x in kids:
                if x[0] == "null" and len(x) > 4 and x[4][0] == "": names = [(self.c(x[3][1]), self.c(x[3][2]))]
                else: ty = (self.c(x[1]), self.c(x[2]))
        else:
            for x in kids:
                if x[0] != "null": return None
                f = x[3]
                if f[0] == "" and f[3] == ":": ty = (self.c(x[-1][1]), self.c(x[-1][2]))
                elif f[0] in ("ident", P + "Term.hole"): names = [(self.c(z[1]), self.c(z[2])) for z in x[3:]]
                else: other = True
        return Binder(k, names, ty, a, b, False, other)

    def s(self, r):
        return self.text[r[0]:r[1]]
