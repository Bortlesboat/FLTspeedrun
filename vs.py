"""vs.py OUT DIR SECS FILE: binder groups that come back in the headers of neighbouring declarations become one `variable`
(with `include`/`omit`, or a section of its own, where that pays).  Every declaration must keep its type.  Result in OUT/new."""
import collections, json, os, re, sys, time
from concurrent.futures import ThreadPoolExecutor
import golf, comp
out, d, secs, rel = sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4]
dot = rel.replace('/', '.'); new = os.path.join(out, 'new'); work = os.path.join(out, 'work'); os.makedirs(new, exist_ok=True); os.makedirs(work, exist_ok=True)
src = os.path.join(d, dot) if os.path.exists(os.path.join(d, dot)) else os.path.join(golf.PROOF, rel)
t0 = time.time(); KW = {'theorem', 'lemma', 'def', 'abbrev', 'instance', 'structure', 'class', 'inductive'}
w = golf.Worker(rel, threads=4, path=os.path.abspath(src)); raw = w.raw.decode('utf-8'); a0 = golf.count(raw)
print(rel, 'loaded', round(time.time() - t0), 's', len(w.cmds), 'commands', 'errors', sum(1 for c in w.cmds if c['errs']), flush=True)
norm = lambda x: ' '.join(x)
NM = re.compile(r"(«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*)$")


class D:
    """one command: its text cut into head | groups | rest"""
    def __init__(self, c):
        self.i = c['i']; self.t = c['text'].rstrip(); self.sp = c['text'][len(self.t):]; self.c = c; self.g = []; self.kind = None; self.keep = ''; self.act = []; self.inc = []
        ts = golf.ltoks(self.t); s = [x[3] for x in ts]; self.first = s[0] if s else ''; k = 0; dep = 0
        while k < len(s) and not (dep == 0 and s[k] in KW):
            dep += (s[k] in golf.OPEN) - (s[k] in golf.CLOSE); k += 1
        self.toks = set(x.split('.')[0] for x in s) | set(s)
        if k >= len(s) or self.first in ('variable', 'open', 'local', 'section', 'namespace', 'end', 'notation', 'attribute', 'set_option', 'include', 'omit') and ' in ' not in ' '.join(s[:k + 1]): return
        self.kind = s[k]; k += 1
        if self.kind in ('structure', 'class', 'inductive'): return
        if k < len(s) and (self.kind != 'instance' or NM.match(s[k]) or '.' in s[k]): k += 1
        self.ha = ts[k - 1][1]; j = k                       # end of the name
        while j < len(s):
            if s[j] in ('(', '[', '{', '⦃', '⟦'):
                e = j; dep = 0
                while e < len(s):
                    dep += (s[e] in golf.OPEN) - (s[e] in golf.CLOSE); e += 1
                    if dep == 0: break
                self.g.append((norm(s[j:e]), sum(x[2] for x in ts[j:e]))); j = e
            elif NM.match(s[j]) or s[j] == '_': self.g.append((s[j], ts[j][2])); j += 1
            else: break
        if j >= len(s) or s[j] not in (':', ':='): self.g = []; self.kind = None; return
        self.hb = ts[j][0]; self.rest = self.t[self.hb:]; self.head = self.t[:self.ha]
    def text(self, drop):
        """the declaration without the groups whose numbers are in drop"""
        if self.kind is None or not drop: return self.t
        g = [x[0] for i, x in enumerate(self.g) if i not in drop]; return self.head + ''.join(' ' + x for x in g) + ' ' + self.rest


L = [D(c) for c in w.cmds]; cost = {}
def names(g):
    """the variables that a group declares"""
    if g[0] not in '([{⦃': return [g]
    if g[0] == '[': return []
    s = g.split()[1:-1]; o = []
    for x in s:
        if x == ':': break
        o.append(x)
    return [x for x in o if x != '_']
# scopes: the number of the innermost open section for every command, and which commands lie in it
stack = [0]; n = 0; scope = []; parent = {0: None}
for x in L:
    if x.first in ('section', 'namespace') or x.t.startswith('noncomputable section'): scope.append(stack[-1]); n += 1; parent[n] = stack[-1]; stack.append(n)
    elif x.first == 'end':
        scope.append(stack[-1])
        if len(stack) > 1: stack.pop()
    else: scope.append(stack[-1])
def inside(k, s):
    z = scope[k]
    while z is not None and z != s: z = parent[z]
    return z == s
PERSIST = ('variable', 'open', 'local', 'attribute', 'set_option', 'universe', 'notation', 'include', 'omit', 'section', 'namespace', 'end', 'noncomputable')
drop = collections.defaultdict(set); plan = []; cache = {}; stat = collections.Counter(); banned = set()


def test(k, extra, inc, dr):
    """does command k keep its constants with the variables extra (in order, after the ones already chosen), include inc, without the groups dr"""
    x = L[k]; V = x.act + extra; I = x.inc + inc
    tx = ''.join(f'variable {g} in ' for g in V) + (f"include {' '.join(I)} in " if I else '') + x.text(drop[k] | dr); key = (k, tx)
    if key not in cache:
        r = w.tryit(x.i, tx, hb=400000).result(900); cache[key] = bool(r.get('ok')); stat['tests'] += 1; stat['ms'] += r.get('ms', 0)
    return cache[key]


def first(k):
    """(number, text, cost) of the first group still in the header"""
    for i, (g, c) in enumerate(L[k].g):
        if i not in drop[k]: return i, g, c
    return None


def solve(G, s):
    """best places for G in scope s: (gain, [(position, command)], uses, ranges of include) or None"""
    c = cost[G]; nm = names(G); inst = G[0] == '['
    K = [k for k in range(len(L)) if inside(k, s)]; U = {k: first(k)[0] for k in K if L[k].kind and first(k) and first(k)[1] == G}
    if len(U) < 2: return None
    lo, hi = min(U), max(U); K = [k for k in K if lo <= k]; T0, T1, C0 = {}, {}, {}
    def one(k):
        x = L[k]
        if k in U:
            T0[k] = test(k, [G], [], {U[k]}); T1[k] = T0[k] or (x.kind in ('theorem', 'lemma') and bool(nm) and test(k, [G], nm, {U[k]})); C0[k] = True if not inst else False
        elif x.kind is None and not x.c['consts']: C0[k] = True
        else: C0[k] = True if not inst and not (set(nm) & x.toks) and k > hi else test(k, [G], [], set()) if inst or set(nm) & x.toks else True
    with ThreadPoolExecutor(4) as ex: list(ex.map(one, K))
    decl = {q for p in plan for q, o in p[1] if 'V' in o}; ends = {q for p in plan for q, o in p[1] if o == 'E'}; secs_ = {q for p in plan for q, o in p[1] if 'S' in o}
    INF = -10**9; ST = 5; best = [INF] * ST; best[0] = 0; back = []; ic = 1 + len(nm)
    for k in K:
        x = L[k]; thm = x.kind in ('theorem', 'lemma'); real = x.kind is not None or bool(x.c['consts'])
        # moves between two commands
        cand = [[(best[a], a, '') for a in range(ST)][b] for b in range(ST)]
        opt = {b: [cand[b]] for b in range(ST)}
        opt[1].append((best[0] - c - 1, 0, 'V')); opt[3].append((best[0] - c - 2, 0, 'SV'))
        if nm: opt[2] += [(best[0] - c - 1 - ic, 0, 'VI'), (best[1] - ic, 1, 'I')]; opt[4] += [(best[0] - c - 2 - ic, 0, 'SVI'), (best[3] - ic, 3, 'I')]; opt[1].append((best[2] - ic, 2, 'O')); opt[3].append((best[4] - ic, 4, 'O'))
        opt[0] += [(best[3] - 1, 3, 'E'), (best[4] - 1, 4, 'E'), ]
        st = [max(opt[b], key=lambda z: z[0]) for b in range(ST)]; new_ = []
        for b in range(ST):
            v = st[b][0]; own = scope[k] == s
            if st[b][2] and not own: v = cand[b][0]; st[b] = cand[b]                 # only at the level of this section
            if b and 'V' not in st[b][2] and (k in decl or k in ends or k in secs_ and b > 2): v = INF     # the order of the variables and the nesting stay as they were tested
            if b in (3, 4) and own and x.first in PERSIST and ' in ' not in ' '.join(x.t.split()[:12]) and x.kind is None: v = INF
            if b in (1, 3): v = v + (c if T0.get(k) else 0) if (T0.get(k) or C0[k]) else INF
            if b in (2, 4):
                if k in U: v = v + c if T1[k] else INF
                elif thm or not C0[k]: v = INF
            new_.append(v)
        back.append(st); best = new_
    end = max(range(ST), key=lambda b: best[b] - (1 if b in (3, 4) else 0)); g = best[end] - (1 if end in (3, 4) else 0)
    if g < 1: return None
    ops = []; uses = []; b = end; act = {}
    if end in (3, 4): ops.append((K[-1] + 1, 'E'))
    for k, st in zip(reversed(K), reversed(back)):
        if b: act[k] = b
        if b in (1, 3) and T0.get(k) or b in (2, 4) and k in U: uses.append(k)
        if st[b][2]: ops.append((k, st[b][2]))
        b = st[b][1]
    return g, ops[::-1], {k: U[k] for k in uses}, act, nm


def cands():
    C = collections.defaultdict(list)
    for k, x in enumerate(L):
        if x.kind and not x.c['errs']:
            f = first(k)
            if f:
                cost[f[1]] = f[2]; z = scope[k]
                while z is not None: C[f[1], z].append(k); z = parent[z]
    r = [((len(v) - 1) * cost[g] - 1, g, z) for (g, z), v in C.items() if len(v) > 1 and (g, z) not in banned]; r = [x for x in r if x[0] >= 2]; r.sort(key=lambda x: (-x[0], -x[2])); return r


tot = 0
while time.time() - t0 < secs:
    r = cands()
    if not r: break
    # the most promising ones; the best real gain is taken
    pick = None
    for e, g, z in r:
        if pick and e <= pick[0]: break
        try: s = solve(g, z)
        except Exception as ex: s = None; print('!!', repr(ex)[:200], g, flush=True)
        if s is None: banned.add((g, z)); continue
        if not pick or s[0] > pick[0]: pick = (s[0], g, z, s)
    if not pick: break
    gain, G, z, (_, ops, uses, act, nm) = pick; tot += gain; banned.add((G, z)) if len(uses) < 2 else None
    for k, i in uses.items(): drop[k].add(i)
    for k, b in act.items():
        L[k].act = L[k].act + [G]
        if b in (2, 4): L[k].inc = L[k].inc + nm
    plan.append((G, ops, nm, uses)); banned.add((G, z))
    print(f"{rel} {gain} for {G} uses {len(uses)} {''.join(o + ' ' for _, o in ops)} total {tot} tests {stat['tests']} {time.time()-t0:.0f}s", flush=True)


def build(skip):
    """the file with the chosen variables"""
    at = collections.defaultdict(list); dr = collections.defaultdict(set)
    for q, (G, ops, nm, uses) in enumerate(plan):
        if q in skip: continue
        for k, o in ops:
            for x in o: at[k].append(({'E': 0, 'O': 1, 'S': 2, 'V': 3, 'I': 4}[x], q, x, G, nm))
        for k, i in uses.items(): dr[k].add(i)
    parts = []; e = 0; b = w.raw
    for k, x in enumerate(L):
        parts.append(b[e:x.c['start']].decode('utf-8')); ins = sorted(at.get(k, []), key=lambda z: z[:2]); out_ = []; last = None
        for _, q, o, G, nm in ins:
            word = {'E': 'end', 'S': 'section', 'V': 'variable ' + G, 'I': 'include ' + ' '.join(nm), 'O': 'omit ' + ' '.join(nm)}[o]
            if o in 'VIO' and last == o: out_[-1] += word[word.index(' '):]
            else: out_.append(word)
            last = o
        # onto a variable line that stands right before
        if out_ and out_[0].startswith('variable ') and k and L[k - 1].first == 'variable' and ' in ' not in L[k - 1].t and '\n' not in parts[-1].strip(' ') and parts[-2:-1] and parts[-2].startswith('variable'):
            parts[-2] = parts[-2].rstrip() + out_[0][8:] + '\n'; out_ = out_[1:]
        parts.append(''.join(o + '\n' for o in out_)) if out_ else None
        parts.append(x.text(dr[k]) + x.sp); e = x.c['stop']
    parts.append(b[e:].decode('utf-8'))
    tail = [z for z in at.get(len(L), [])]
    return ''.join(parts) + ''.join('end\n' for z in tail)


w.close(); time.sleep(1); skip = set(); owner = {n: k for k, x in enumerate(L) for n in x.c['consts']}
for r in range(12):
    if len(skip) == len(plan): print(rel, 'VS nothing', flush=True); break
    t = build(skip); wr = comp.wrap(t); msgs, sec = comp.compile(rel, wr, work, keep=False); done = msgs[-1]; bad = set()
    lines = wr.split('\n'); cm = []
    import cut
    for a, b_, nm in cut.commands(wr): cm.append((wr.count('\n', 0, a) + 1, wr.count('\n', 0, b_) + 1, nm))
    nmk = {x.c['consts'][0]: k for k, x in enumerate(L) if x.c['consts']}; short = collections.defaultdict(list)
    for n_, k in nmk.items(): short[n_].append(k)
    for m in msgs:
        if m['op'] == 'error':
            for a, b_, nm in cm:
                if a <= m['line'] <= b_ and nm:
                    for n_, k in nmk.items():
                        if n_ == nm or n_.endswith('.' + nm): bad.add(k)
        elif m['op'] in ('missing', 'changed') and m['name'] in owner: bad.add(owner[m['name']])
    print(f"{rel} build {r} tokens {a0} -> {golf.count(wr)} ({a0-golf.count(wr)}) errors {done.get('errors')} changed {done.get('changed')} bad {len(bad)} {sec:.0f}s", flush=True)
    for m in msgs[:3]:
        if m['op'] != 'done': print('    ', m.get('line'), m.get('name'), str(m.get('msg'))[:200].replace('\n', ' '), flush=True)
    if done['op'] == 'done' and not done['errors'] and not done['changed']:
        open(os.path.join(new, dot), 'w', encoding='utf-8', newline='\n').write(wr); print(f"{rel} VS OK saved {a0-golf.count(wr)} of {a0} in {time.time()-t0:.0f}s", flush=True); break
    # take back the last chosen group that touches a bad command
    more = set()
    for k in bad:
        q = [i for i, p in enumerate(plan) if i not in skip and (k in p[3] or min(o[0] for o in p[1]) <= k <= max([o[0] for o in p[1] if o[1] == 'E'] + [10**9]))]
        if q: more.add(q[-1])
    if not more: more = {max(i for i in range(len(plan)) if i not in skip)}
    skip |= more
