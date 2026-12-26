"""inl.py OUT DIR SECS FILE: for every place of FILE where a lemma from cand.json is used: the shortest text that does without
the lemma (its proof put there), each checked by Lean on its own.  One json line per place in OUT/<file>.jsonl."""
import collections, json, os, re, sys, threading, time, traceback
from concurrent.futures import ThreadPoolExecutor
import golf
from model import root
from p1 import ATOMS, write_name
import p2

NAME = p2.NAME; COMP = re.compile(r"«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*|\d+")
LISTS = {'simp', 'rw', 'simpa', 'simp_all', 'grind', 'rwa', 'erw', 'nth_rw', 'norm_num', 'field_simp', 'nlinarith', 'linarith', 'simp_rw', 'dsimp', 'unfold', 'positivity', 'push_cast', 'norm_cast'}
plain = lambda s: s.replace('«', '').replace('»', '').replace('_root_.', '')


class No(Exception): pass


def names(text): return {root(z[3]) for z in golf.ltoks(text) if not z[3].startswith('.') and z[3] not in ATOMS and NAME.match(z[3])}


def atomic(v):
    ts = golf.ltoks(v)
    if len(ts) == 1: return bool(NAME.match(v)) or v[0].isdigit() or v in ('J',)
    return ts[0][3] in golf.OPEN and golf.balanced(ts, 0, len(ts)) and not golf.balanced(ts, 0, len(ts) - 1) and all(not golf.balanced(ts, 0, k) for k in range(1, len(ts)))


def subst(text, mp, used=None):
    """replace the variables mp (name -> text) in a term or a tactic block"""
    out = []; last = 0; ts = golf.ltoks(text); spots = p2.field_spots(text)
    for k, (a, b, c, s) in enumerate(ts):
        if s.startswith('.') or s in ATOMS or a in spots: continue
        m = NAME.match(s)
        if not m or root(s) not in mp: continue
        if k + 1 < len(ts) and ts[k + 1][3] == ':=' and k and ts[k - 1][3] in ('(', '{', ',', 'with'): continue      # a named argument or a field
        v = mp[root(s)]; rest = s[m.end():]
        if used is not None: used.add(root(s))
        if v is None or v == '_' and rest: raise No('value of ' + s)
        out.append(text[last:a])
        if rest and v[0].isdigit() or not atomic(v): v = '(' + v + ')'
        elif rest and v[0] in '([{⟨' : pass
        out.append(v + rest); last = b
    out.append(text[last:]); return ''.join(out)


def tactics(P):
    """the lines of a tactic block, the first one with indentation 0"""
    body = P[2:]; assert P.startswith('by')
    if not body.lstrip(' ').startswith('\n'):
        l = body.strip(' ').split('\n'); ind = [len(x) - len(x.lstrip()) for x in l[1:] if x.strip()]; m = min(ind, default=0)
        return [l[0]] + [' ' * (2 + len(x) - len(x.lstrip()) - m) + x.lstrip() for x in l[1:]]
    l = body.split('\n')[1:]
    while l and not l[0].strip(): l = l[1:]
    c = len(l[0]) - len(l[0].lstrip()); return [x[c:] if x[:c].strip() == '' else x.lstrip() for x in l]


def split_args(text):
    """[text of an argument] of `f a b ..` after f; F takes the rest as one argument; None if it is something else"""
    ts = golf.ltoks(text); out = []; k = 0; n = len(ts)
    while k < n:
        a, b, c, s = ts[k]
        if s in ('F', '<|', '$'): out.append(text[ts[k + 1][0]:].strip() if k + 1 < n else ''); return out
        if s in golf.OPEN:
            st = 1; j = k + 1
            while j < n and st: st += ts[j][3] in golf.OPEN; st -= ts[j][3] in golf.CLOSE; j += 1
        elif s in ATOMS and s not in ('J',) or s in golf.CLOSE: return None
        else: j = k + 1
        while j < n and ts[j][3].startswith('.') and len(ts[j][3]) > 1 and ts[j][0] == ts[j - 1][1]: j += 1
        out.append(text[a:ts[j - 1][1]]); k = j
    return out


def values(T, u, region, off):
    """two maps from the header variables of T to texts: from the source where possible, and as Lean prints them"""
    args = u['args']; src = {}; A = {}; B = {}
    toks = golf.ltoks(region); first = toks[0][3] if toks else ''
    expl = [i for i, p in enumerate(T['params']) if p[1] == 0]
    cs = [plain(z) for z in COMP.findall(first)]; short = plain(T['name']).split('.')[-1]
    if toks and short in cs and cs[-1] == short:
        rest = split_args(region[toks[0][1]:])
        if rest is not None:
            dotted = '.'.join(cs) != plain(T['name']) and len(cs) > 1 and not plain(T['name']).endswith('.' + '.'.join(cs))
            pos = [r for r in rest if not re.match(r'\((«?[\w]+»?)\s*:=', r)]; E = list(expl)
            if dotted:
                recv = first[:first.rfind('.')]; h = None
                for i in E:
                    if i < len(args) and plain(args[i][3]) == plain(recv): h = i; break
                if h is None and E: h = E[0]
                if h is not None: src[h] = recv; E.remove(h)
            for i, r in zip(E, pos):
                if r == '..': break
                if r != '_': src[i] = r
            for r in rest:
                m = re.match(r'\((«?[\w]+»?)\s*:=\s*(.*)\)$', r, re.S)
                if m:
                    for i, p in enumerate(T['params']):
                        if p[0] == plain(m[1]): src[i] = m[2]
    for i, p in enumerate(T['params']):
        v = args[i] if i < len(args) else None; a = b = None
        if v is not None:
            if v[2] == 1 and not v[4] and re.match(r"[^\W\d][\w'₀-₉]*$", v[3]): a = b = write_name(v[3])
            else:
                b = v[3] if v[2] == 0 and not v[4] and '?' not in v[3] and '✝' not in v[3] and len(v[3]) < 160 else None
                a = src.get(i, b); b = b or a
        elif i in src: a = b = src[i]
        if p[0]: A[p[0]] = a; B[p[0]] = b
    return A, B, src


def from_proof(T, u, occ):
    """the arguments of T at this place as the finished proof has them, if there is only one possibility"""
    norm = lambda x: ' '.join(str(x[3]).split()); args = u['args']; out = {}
    for o in occ:
        if all(i >= len(o) or args[i][4] or '?' in args[i][3] or norm(args[i]) == norm(o[i]) or args[i][1] == 3 for i in range(len(args))): out[tuple(norm(x) for x in o if x[1] != 3)] = o
    return next(iter(out.values())) if len(out) == 1 else None


def readable(v):
    if v[2] == 1: return write_name(v[3]) if not v[4] and re.match(r"[^\W\d][\w'₀-₉]*$", v[3]) else None
    return v[3] if not v[4] and '?' not in v[3] and '✝' not in v[3] and len(v[3]) < 200 else None


class Site:
    def __init__(self, w, c, base, T, u, a, b, tok, occ=()):
        self.occ = from_proof(T, u, occ) if occ else None
        self.w, self.c, self.T, self.u = w, c, T, u; self.text = c['text']; self.a, self.b, self.tok = a, b, tok
        self.steps = base['csteps']

    def line(self, p):
        l = self.text.rfind('\n', 0, p) + 1; return l

    def col(self, p): return p - self.line(p)

    def bodies(self):
        """(proof text as lines, statement or None, tactic block?) with the values put in"""
        T, seen = self.T, set()
        A, B, src = values(T, self.u, self.text[self.a:self.b], self.a); nh = T['nh']; bound = {plain(T['P'][x[0]:x[1]]).split('.')[0] for x in T['ids'] if x[3]}
        extra = [i for i in range(nh, len(T['params'])) if i < len(self.u['args']) or i in src]
        hdr = {p[0] for p in T['params'][:nh] if p[0]}; maps = [(A, 0), (B, 0)]
        if self.occ:
            C = {p[0]: readable(self.occ[i]) for i, p in enumerate(T['params']) if p[0] and i < len(self.occ)}
            if self.lst: maps.append((C, 1))
            maps.append(({k: B.get(k) or C.get(k) for k in hdr}, 0))
        else: C = {}
        maps.append(({k: B.get(k) or C.get(k) or '_' for k in hdr}, int(bool(self.lst))))
        for M, full in maps:
            mp = {k: v for k, v in M.items() if k in hdr}
            P = T['P']; S = T['S']
            if hdr & bound & names(P): P = self.freshen(P, hdr & bound, set(mp)); 
            clash = bound & {z for v in mp.values() if v for z in names(v)}
            if clash: P = self.freshen(P, clash, names(P) | {z for v in mp.values() if v for z in names(v)})
            miss = [] if full else [p for i, p in enumerate(T['params'][:nh]) if i >= len(self.u['args']) and i not in src and p[1] == 0]
            try: P1 = subst(P, mp if not miss else {k: v for k, v in mp.items() if k not in {p[0] for p in miss}})
            except No: continue
            try: S1 = subst(S, mp) if not miss else None
            except No: S1 = None
            by = T['by']; L = tactics(P1) if by else None
            if miss:
                nm = ' '.join(write_name(p[0]) if p[0] in names(P) else '_' for p in miss)
                if by: L = ['intro ' + nm] + L
                else: P1 = ' '.join('ν ' + z for z in nm.split()) + ' ' + P1
            if extra and not miss:                       # arguments after the header: the proof begins with intro or a function
                vals = [(src.get(i) or (M.get(T['params'][i][0]) if i < len(self.u['args']) else None)) for i in extra]
                if by:
                    m = re.match(r'intro((?: +«?[^\W\d][\w\']*»?| +_)+) *$', L[0])
                    if not m or any(v is None for v in vals): L = None
                    else:
                        ns = m[1].split()
                        if len(ns) < len(vals): L = None
                        else:
                            mp2 = {plain(n): v for n, v in zip(ns, vals) if n != '_'}; left = ns[len(vals):]
                            try: body = subst('\n'.join(L[1:]), mp2)
                            except No: body = None
                            if body is None or not body.strip() and not left: L = None
                            else: L = (['intro ' + ' '.join(left)] if left else []) + body.split('\n')
                else:
                    m = re.match(r'((?:(?:ν|fun) )?)', P1); ts = golf.ltoks(P1); k = 0; mp2 = {}
                    ok = True
                    for v in vals:
                        if k + 1 < len(ts) and ts[k][3] == 'ν' and NAME.match(ts[k + 1][3]) and v is not None: mp2[root(ts[k + 1][3])] = v; k += 2
                        else: ok = False; break
                    if ok:
                        try: P1 = subst(P1[ts[k][0]:], mp2)
                        except No: ok = False
                    if not ok: P1 = None
                if L is None and by or P1 is None:
                    if S1 is None: continue
                    tail = ' '.join('(' + v + ')' if v and not atomic(v) else v or '_' for v in vals)
                    key = ('wrapped', P1, S1, tail)
                    if key in seen: continue
                    seen.add(key); yield (tactics(subst(P, mp)) if by else None, None if by else subst(P, mp), S1, tail); continue
            key = ('\n'.join(L) if by else P1, S1)
            if key in seen: continue
            seen.add(key); yield (L, None if by else P1, S1, '')

    def freshen(self, P, clash, taken):
        out = P; ren = {}
        for c in clash:
            for s in "₁₂₃₄₅₆₇₈₉":
                if c.rstrip('₀₁₂₃₄₅₆₇₈₉') + s not in taken: ren[c] = c.rstrip('₀₁₂₃₄₅₆₇₈₉') + s; taken = taken | {ren[c]}; break
        ids = [x for x in self.T['ids']]; return subst(out, {k: write_name(v) for k, v in ren.items()})

    def forms(self):
        """[(cost, start, end, text)]"""
        t = self.text; a, b = self.a, self.b; T = self.T; out = []; self.lst = None
        inside = [s for s in self.steps if s[0] <= a and b <= s[1]]
        ncol = max([self.col(s[0]) for s in inside if 'Tactic' in s[2] and 'tacticSeq' not in s[2]], default=2) + 2
        lcol = len(t[self.line(a):]) - len(t[self.line(a):].lstrip(' ')); ncol = max(ncol, lcol + 2) if inside else lcol + 4
        toks = golf.ltoks(t); k0 = next(k for k, z in enumerate(toks) if z[0] >= a); k1 = next(k for k in range(k0, len(toks)) if toks[k][1] >= b)
        prev = toks[k0 - 1][3] if k0 else ''; nxt = toks[k1 + 1][3] if k1 + 1 < len(toks) else ''
        par = prev == '(' and nxt == ')'
        lst = self.lst = self.inlist(toks, k0)
        if lst: out += self.listforms(toks, k0, k1, lst)
        for L, Pt, S1, tail in self.bodies():
            def term(col):
                if L is None:
                    l = Pt.split('\n'); m = min([len(x) - len(x.lstrip()) for x in l[1:] if x.strip()], default=0)
                    return '\n'.join([l[0]] + [' ' * (col + len(x) - len(x.lstrip()) - m) + x.lstrip() for x in l[1:]])
                if len(L) == 1: return 'by ' + L[0]
                return 'by\n' + '\n'.join(' ' * col + x for x in L)
            X = term(ncol)
            if tail:
                y = f'({X} : {S1}) {tail}'; out.append((a, b, '(' + y + ')' if not par else y)); continue
            for s in inside:                             # the whole step
                h = t[s[0]:a].strip()
                if s[1] == b and h in ('exact', 'apply', 'refine') and L is not None:
                    c = self.col(s[0]); out.append((s[0], s[1], '\n'.join([L[0]] + [' ' * c + x for x in L[1:]])))
            out.append((a, b, X))
            if not par: out.append((a, b, '(' + X + ')'))
            if S1:
                S2 = ' '.join(S1.split()); y = f'{X} : {S2}'
                out.append((a, b, y if par else '(' + y + ')'))
                if lst: out.append((a, b, f'show {S2} from {X}'))
                if prev == ':=':                         # have h := ..
                    out.append((toks[k0 - 1][0], b, f': {S2} := {X}'))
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

    def listforms(self, toks, k0, k1, lst):
        t = self.text; T = self.T; k, w = lst; out = []
        l = k0 - 1 if toks[k0 - 1][3] in ('←', '<-', '-') else k0
        if toks[k1 + 1][3] == ',': x, y = toks[l][0], toks[k1 + 2][0]
        elif toks[l - 1][3] == ',': x, y = toks[l - 1][0], toks[k1][1]
        else: x, y = toks[l][0], toks[k1][1]
        if toks[l - 1][3] == '[' and toks[k1 + 1][3] == ']':
            only = toks[k - 1][3] == 'only'; out.append((toks[k - 1][0] if False else toks[k][0], toks[k1 + 1][1], ''))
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
    dot = rel.replace('/', '.'); os.makedirs(out, exist_ok=True); src = os.path.join(d, dot); src = src if os.path.exists(src) else os.path.join(golf.PROOF, rel)
    cand = json.load(open('cand.json', encoding='utf-8')); INFO = {}; short = collections.defaultdict(list)
    for f in os.listdir('tinfo'):
        for x in json.load(open('tinfo/' + f, encoding='utf-8'))['decls']:
            if x['name'] in cand: INFO[x['name']] = x; short[plain(x['name']).split('.')[-1]].append(x['name'])
    t0 = time.time(); w = golf.Worker(rel, threads=int(os.environ.get('GOLF_THREADS', '3')), path=os.path.abspath(src)); log = open(os.path.join(out, dot + '.jsonl'), 'w', encoding='utf-8'); lk = threading.Lock(); st = collections.Counter()
    print(f"{rel} loaded {time.time()-t0:.0f}s", flush=True)
    own = {n: c['i'] for c in w.cmds for n in c['consts']}; todo = []
    for c in w.cmds:
        if not c['consts'] or c['errs']: continue
        ts = golf.ltoks(c['text']); hit = [(a, b, s, n) for a, b, q, s in ts if NAME.match(s) or s.startswith('.') for n in {n for z in COMP.findall(s) for n in short.get(plain(z), ())}]
        hit = [h for h in hit if own.get(h[3]) != c['i']]
        if hit: todo.append((c, hit))
    pool = ThreadPoolExecutor(int(os.environ.get('GOLF_JOBS', '4')))

    def tryit(c, x, y, z, hb):
        try: return w.tryit(c['i'], c['text'][:x] + z + c['text'][y:], hb, 60000).result(150)
        except Exception as e: return {'ok': False, 'why': 'stuck'}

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
        o = w.ask({'op': 'occ', 'i': c['i'], 'names': sorted({h[3] for h in hit}), 'ms': 90000}).result(150).get('occ') or []
        OCC = {n: z for n, z in zip(sorted({h[3] for h in hit}), o) if isinstance(z, list)}; st['occ'] += len(OCC); st['occ failed'] += len(o) - len(OCC)
        u = w.ask({'op': 'uses', 'i': c['i'], 'spots': [[inv[a], [inv[b], n]] for a, b, s, n in hit]}).result(300)['uses']
        hb = 0
        for (a, b, s, n), v in zip(hit, u):
            if not isinstance(v, dict): continue
            T = INFO[n]; x, y = ch[v['a']], ch[v['b']]; best = None; tried = 0; err = ''
            cs = COMP.findall(s); sh = plain(n).split('.')[-1]
            if plain(cs[-1]) != sh:                      # a projection of the lemma in the same word
                j = max(i for i, z in enumerate(cs) if plain(z) == sh); p = 0
                for i in range(j + 1): p = s.index(cs[i], p) + len(cs[i])
                x, y = a, a + p
                dotnext = True
            else: dotnext = False
            try:
                site = Site(w, c, r, T, v, x, y, s, OCC.get(n) or ()); fs = site.forms()
                if dotnext: fs = [z for z in fs if z[3].startswith('(')]
            except Exception: fs = []; err = traceback.format_exc()[-300:]
            fs = [f for f in fs if f[0] < T['cost'] - 1][:18]; ferr = []
            for i in range(0, len(fs), 3):
                part = fs[i:i + 3]; rs = list(pool.map(lambda f: tryit(c, f[1], f[2], f[3], hb), part)); tried += len(part)
                for f, q in zip(part, rs):
                    if q.get('ok'): best = f; break
                    err = err or str(q.get('err') or q.get('why'))[:160]; ferr.append([f[3][:300], str(q.get('err') or q.get('why'))[:200]])
                if best: break
            st['sites'] += 1; st['done'] += bool(best)
            with lk:
                log.write(json.dumps({'T': n, 'U': c['consts'][0], 'i': c['i'], 'a': a, 'b': b, 'edit': best, 'tried': tried, 'err': '' if best else err, 'forms': len(fs), 'first': ferr if not best else [], 'occ': None if best else [[z[0], z[1], z[3][:50], z[4]] for z in (site.occ or [])] if 'site' in dir() else None, 'u': None if best else [x, y, [[z[0], z[1], z[3][:60]] for z in v['args']]], 'pre': None if best else c['text'][max(0, x - 40):y + 25]}, ensure_ascii=False) + '\n'); log.flush()
        w.send({'op': 'forget', 'i': c['i']})
    with ThreadPoolExecutor(int(os.environ.get('GOLF_CMDS', '3'))) as ex:
        for f in [ex.submit(one, z) for z in todo]:
            try: f.result()
            except Exception: print('problem', traceback.format_exc()[-400:], flush=True)
    print(f"{rel} commands {len(todo)} places {st['sites']} worked {st['done']} in {time.time()-t0:.0f}s {dict(st)}", flush=True); w.close()


if __name__ == '__main__': main()
