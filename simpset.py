"""simpset.py OUT DIR FILE [SECS]: names that stand in simp lists get `attribute [local simp]` for a stretch of the file, and leave the lists.
Every command is tried by Lean with the names switched on; then the whole new file is compiled."""
import collections, json, os, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
import golf, comp
out, d, rel = sys.argv[1:4]; SECS = float(sys.argv[4]) if len(sys.argv) > 4 else 5000
dot = rel.replace('/', '.'); os.makedirs(out + '/new', exist_ok=True); os.makedirs(out + '/work', exist_ok=True)
src = os.path.join(d, dot) if os.path.exists(os.path.join(d, dot)) else os.path.join(golf.PROOF, rel)
t0 = time.time(); raw = open(src, encoding='utf-8').read(); a0 = golf.count(raw)
w = golf.Worker(rel, threads=4, path=os.path.abspath(src)); C = w.cmds
LISTS = {'simp', 'simp_all', 'simpa', 'norm_num', 'dsimp'}; BYS = {'By.simp', 'By.simp_all', 'By.simpa', 'By.norm_num'}
T = [golf.ltoks(c['text']) for c in C]; W = [[x[3] for x in t] for t in T]
print(rel, 'loaded', round(time.time() - t0), 's', len(C), 'commands, errors', sum(1 for c in C if c['errs']), flush=True)


def calls(ws):
    """[(index of the word, index of '[' or None, index of ']' or None, [(i, j) of the items])] of the simp calls without `only`"""
    r = []; i = 0
    while i < len(ws):
        if ws[i] in LISTS and (i == 0 or ws[i - 1] not in ('[', 'local', '@[', ',')):
            j = i + 1
            while j + 1 < len(ws) and ws[j] in ('+', '-') and ws[j + 1].isalpha(): j += 2
            if j < len(ws) and ws[j] == 'only': i = j; continue
            if j < len(ws) and ws[j] == '[':
                k = j + 1; dd = 1; it = [[k, k]]
                while k < len(ws) and dd:
                    dd += (ws[k] in golf.OPEN) - (ws[k] in golf.CLOSE)
                    if dd == 1 and ws[k] == ',': it.append([k + 1, k + 1])
                    elif dd: it[-1][1] = k + 1
                    k += 1
                r.append((i, j, k - 1, [tuple(x) for x in it if x[1] > x[0]])); i = k; continue
            r.append((i, None, None, []))
        elif ws[i] in BYS: r.append((i, None, None, []))
        i += 1
    return r


def looks(x): return ('.' in x or '_' in x or x[0].isupper() or x[0] == '«' or len(x) > 4) and x not in ('this', '*') and x[0] not in '←-*('
def cut(k, A, minus=()):
    """text of command k without the names A in its lists, and with -X for the names `minus`"""
    t = C[k]['text']; ts = T[k]; ws = W[k]; ed = []
    for i, j, e, it in calls(ws):
        if j is None:
            if minus:
                s = ws[i]
                if s in BYS: ed.append((ts[i][0], ts[i][1], '(by ' + s[3:] + ' [' + ', '.join('-' + x for x in minus) + '])'))
                else: ed.append((ts[i][1], ts[i][1], ' [' + ', '.join('-' + x for x in minus) + ']'))
            continue
        keep = [(a, b) for a, b in it if not (b - a == 1 and ws[a] in A)]
        if len(keep) == len(it) and not minus: continue
        items = [t[ts[a][0]:ts[b - 1][1]] for a, b in keep] + ['-' + x for x in minus]
        if items: ed.append((ts[j][0], ts[e][1], '[' + ', '.join(items) + ']'))
        else:
            a, b = ts[j][0], ts[e][1]
            while a and t[a - 1] == ' ': a -= 1
            z = ws[e + 1] if e + 1 < len(ws) else None
            if i and ws[i - 1] == 'by' and 'By.' + ws[i] in BYS and j == i + 1 and (z is None or z in golf.CLOSE or z == ','): ed.append((ts[i - 1][0], b, 'By.' + ws[i]))
            else: ed.append((a, b, ''))
    for a, b, s in reversed(ed): t = t[:a] + s + t[b:]
    return t


N = collections.Counter()
def ok(k, A, text):
    if time.time() - t0 > SECS or w.p.poll() is not None: return False
    A = [x for x in A]; N['tests'] += 1
    x = ('attribute [local simp] ' + ' '.join(A) + ' in\n' if A else '') + text; t = time.time()
    r = w.ask({'op': 'try', 'i': C[k]['i'], 'text': x, 'hb': 0, 'quiet': 1, 'ms': 40000}).result(timeout=400)
    N['ms'] += int(1000 * (time.time() - t))
    return bool(r.get('ok')) and r.get('ms', 0) < 3 * (C[k]['ms'] or 0) + 4000


own = {}; pool = collections.Counter(); simpish = []
for k, c in enumerate(C):
    if not c['consts'] or c['errs']: continue
    cl = calls(W[k])
    if not cl: continue
    simpish.append(k); o = collections.Counter()
    for i, j, e, it in cl:
        for a, b in it:
            if b - a == 1 and looks(W[k][a]): o[W[k][a]] += 3 if len(it) == 1 else 2
    own[k] = o
    for x in o: pool[x] += 1
decl = {}
for k, c in enumerate(C):
    for n in c['consts']:
        for x in pool:
            y = x.replace('«', '').replace('»', '')
            if n == y or n.endswith('.' + y): decl.setdefault(x, k)
# which names are lemmas or definitions that can be marked at all?
good = {}
def usable(x):
    k = next(k for k in simpish if x in own[k])
    r = w.ask({'op': 'try', 'i': C[k]['i'], 'text': f'attribute [local simp] {x} in\nexample : True := trivial', 'hb': 0, 'quiet': 1, 'ms': 40000}).result(timeout=400)
    return x, bool(r.get('ok')) or str(r.get('err')).startswith("['missing")          # the attribute itself was accepted
EX = ThreadPoolExecutor(6)
for x, r in EX.map(usable, list(pool)): good[x] = r
P = [x for x in pool if good[x]]
print('names', len(pool), 'usable', len(P), 'simp commands', len(simpish), f'{time.time()-t0:.0f}s', flush=True)
# scopes
scope = {0: (-1, len(C), None)}; st = [0]; ins = []
for k, ws in enumerate(W):
    ins.append(st[-1]); h = ws[0] if ws else ''
    if h in ('section', 'namespace') or ws[:2] == ['noncomputable', 'section']: scope[k + 1] = [k, len(C), st[-1]]; st.append(k + 1)
    elif h == 'end' and len(st) > 1: s = st.pop(); scope[s] = (scope[s][0], k, scope[s][2]); ins[-1] = s
def chain(k):
    s = ins[k]; q = k; r = [(s, q)]
    while scope[s][2] is not None: q = scope[s][0]; s = scope[s][2]; r.append((s, q))
    return r                                     # (scope, the command of that scope that holds k), from inside out
known = {k: [x for x in P if decl.get(x, -1) < k] for k in simpish}
REM = {}; HARM = {}


def harm(k, A):
    if not A: return []
    if ok(k, A, C[k]['text']): return []
    if len(A) == 1: return list(A)
    m = len(A) // 2; return harm(k, A[:m]) + harm(k, A[m:])


def study(k):
    o = [x for x in own[k] if x in known[k]]; u = [x for x in known[k] if x not in own[k]]
    if ok(k, known[k], cut(k, set(o))): REM[k] = o; HARM[k] = []; return
    if o:
        if ok(k, o, cut(k, set(o))): REM[k] = o
        else:
            r = [x for x in o if ok(k, [x], cut(k, {x}))] if len(o) > 1 else []
            while r and not ok(k, r, cut(k, set(r))): r = r[:-1]
            REM[k] = r
    else: REM[k] = []
    HARM[k] = harm(k, u) if u else []


list(EX.map(study, simpish))
print('studied', f'{time.time()-t0:.0f}s', dict(N), 'removable', sum(len(v) for v in REM.values()), 'harm', sum(len(v) for v in HARM.values()), flush=True)
json.dump({'rem': {str(k): v for k, v in REM.items()}, 'harm': {str(k): v for k, v in HARM.items()}, 'own': {str(k): dict(v) for k, v in own.items()}}, open(out + '/new/' + dot + '.study.json', 'w'), ensure_ascii=False)
pen = {k: sum(4 if j is None and W[k][i] not in BYS else 5 if j is None else 3 for i, j, e, it in calls(W[k])) for k in simpish}
BLACK = set()


def plan():
    """[(command index, scope end, names)]"""
    ch = collections.defaultdict(list)
    for x in P:
        ben = {k: own[k][x] for k in simpish if x in REM.get(k, [])}; hrm = {k for k in simpish if x in HARM.get(k, [])}
        if not ben: continue
        best = None
        for s in {s for k in ben for s, q in chain(k)}:
            end = scope[s][1]; qs = sorted({q for k in ben for s2, q in chain(k) if s2 == s and q > decl.get(x, -1)})
            for q in qs:
                if (x, q, s) in BLACK: continue
                v = sum(e for k, e in ben.items() if q <= k < end) - sum(pen[k] for k in hrm if q <= k < end) - 1
                z = (v, -len(chain(q)), -q, q, s)
                if v > 0 and (best is None or z > best): best = z
        if best:
            v, _, _, q, s = best; end = scope[s][1]; lo = max(scope[s][0], decl.get(x, -1)) + 1
            for k in hrm:
                if k < q: lo = max(lo, next((a for s2, a in chain(k) if s2 == s), k) + 1)
            ch[s].append((q, lo, v, x))
    pl = []
    for s, v in ch.items():
        v = sorted(v)
        while v:
            q = v[0][0]; g = [z for z in v if z[1] <= q]; v = [z for z in v if z[1] > q]
            if sum(z[2] for z in g) > 5: pl.append((q, scope[s][1], [z[3] for z in g]))
    return sorted(pl)


for rnd in range(4):
    pl = plan(); act = {k: [x for q, e, v in pl if q <= k < e for x in v] for k in simpish}; new = {}; bad = {}
    def final(k):
        A = list(dict.fromkeys(act[k])); o = [x for x in own[k] if x in A]
        if not A: return
        r = [x for x in o if x in REM[k]]; t = cut(k, set(r))
        if ok(k, A, t): new[k] = t; return
        if r:
            for x in r:
                t = cut(k, set(r) - {x})
                if ok(k, A, t): new[k] = t; return
            if ok(k, A, C[k]['text']): new[k] = C[k]['text']; return
        # switch names off again
        h = [x for x in A if x in HARM.get(k, [])]
        for rr in ([r, []] if r else [[]]):
            if h and ok(k, A, cut(k, set(rr), h)): new[k] = cut(k, set(rr), h); return
            m = [x for x in A if x not in own[k]]
            if m and ok(k, A, cut(k, set(rr), m)):
                for x in list(m):
                    m2 = [y for y in m if y != x]
                    if ok(k, A, cut(k, set(rr), m2)): m = m2
                new[k] = cut(k, set(rr), m); return
        bad[k] = [x for x in A if not ok(k, [x], C[k]['text'])] or A[-1:]
    list(EX.map(final, simpish))
    g = sum(golf.count(C[k]['text']) - golf.count(t) for k, t in new.items()) - sum(5 + len(v) for q, e, v in pl)
    print('round', rnd, 'places', len(pl), 'names', sum(len(v) for q, e, v in pl), 'net', g, 'failing', len(bad), [(C[k]['consts'][:1], v[:3]) for k, v in list(bad.items())[:4]], f'{time.time()-t0:.0f}s', flush=True)
    # commands that cost more than they give: is a name worth it there?
    if not bad: break
    for k, v in bad.items():
        HARM[k] = list(set(HARM[k]) | set(v)); REM[k] = [x for x in REM[k] if x not in v]; pen[k] = 1000
w_new = dict(new)


def build(new, pl):
    b = raw.encode('utf-8'); at = collections.defaultdict(list); o = []; e = 0
    for q, _, v in pl: at[q] += v
    for k, c in enumerate(C):
        if k in at: o.append(b[e:c['start']]); e = c['start']; o.append(('attribute [local simp] ' + ' '.join(dict.fromkeys(at[k])) + '\n').encode('utf-8'))
        if k in new and new[k] != c['text']: o.append(b[e:c['start']]); o.append(new[k].encode('utf-8')); e = c['stop']
    o.append(b[e:]); return comp.wrap(b''.join(o).decode('utf-8'))


w.close(); time.sleep(1)
import cut as CUT
env = dict(os.environ, LEAN_PATH=golf.lean_path())
for rnd in range(6):
    t = build(w_new, pl); p = out + '/work/' + dot; open(p, 'w', encoding='utf-8', newline='\n').write(t); t1 = time.time()
    r = subprocess.run(['timeout', '1500', 'lean', '--json', '-DautoImplicit=false', p], capture_output=True, text=True, encoding='utf-8', env=env); er = []
    for l in r.stdout.split('\n'):
        try: m = json.loads(l)
        except Exception: continue
        if m.get('severity') == 'error': er.append((m['pos']['line'], ' '.join(m['data'].split())[:240]))
    print('compile', rnd, 'tokens', a0, '->', golf.count(t), a0 - golf.count(t), 'errors', len(er), f'{time.time()-t1:.0f}s', er[:3], flush=True)
    if not er: open(out + '/new/' + dot, 'w', encoding='utf-8', newline='\n').write(t); print(rel, 'SS OK saved', a0 - golf.count(t), 'of', a0, f'{time.time()-t0:.0f}s', flush=True); break
    sts = [0]
    for l in t.split('\n'): sts.append(sts[-1] + len(l) + 1)
    names = [(a, nm) for a, b, nm in CUT.commands(t)]; byname = {}
    for k, c in enumerate(C):
        z = CUT.commands(c['text']); byname.setdefault(z[-1][2] if z else None, k)
    ch = 0
    for line, msg in er:
        nm = max((x for x in names if x[0] <= sts[line - 1]), default=(0, None))[1]; k = byname.get(nm) if nm else None
        if k is None: continue
        A = list(dict.fromkeys(act.get(k, []))); m = [x for x in A if x not in own.get(k, {})]
        safe = cut(k, set(), m)
        if w_new.get(k) != safe: w_new[k] = safe; ch += 1
    if not ch: print(rel, 'SS NOT OK', flush=True); break
