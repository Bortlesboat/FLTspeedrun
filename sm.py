"""sm.py OUT DIR SECS FILE: neighbouring sections become one (their common variables are then written once), and variables that
begin several sections move in front of them.  Every declaration must keep its type.  Result in OUT/new."""
import collections, json, os, re, sys, time
from concurrent.futures import ThreadPoolExecutor
import golf, comp, cut
out, d, secs, rel = sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4]
dot = rel.replace('/', '.'); new = os.path.join(out, 'new'); work = os.path.join(out, 'work'); os.makedirs(new, exist_ok=True); os.makedirs(work, exist_ok=True)
src = os.path.join(d, dot) if os.path.exists(os.path.join(d, dot)) else os.path.join(golf.PROOF, rel)
t0 = time.time(); text = open(src, encoding='utf-8').read(); a0 = golf.count(text); orig = text


def groups(t):
    """the groups of a variable line: [(text as written, normal form, cost)]"""
    ts = golf.ltoks(t); s = [x[3] for x in ts]; i = 1; o = []
    while i < len(s):
        if s[i] in ('(', '[', '{', '⦃'):
            dp = 0; j = i
            while j < len(s):
                dp += (s[j] in golf.OPEN) - (s[j] in golf.CLOSE); j += 1
                if dp == 0: break
        else: j = i + 1
        o.append((t[ts[i][0]:ts[j - 1][1]], ' '.join(s[i:j]), sum(x[2] for x in ts[i:j]))); i = j
    return o


def names(n):
    if n[0] not in '([{⦃': return [n]
    s = n.split()[1:-1]
    if n[0] == '[': return []
    r = []
    for x in s:
        if x == ':': break
        r.append(x)
    return [x for x in r if x != '_']


def isvar(t): return t.startswith('variable') and not re.search(r'\bin\b', t)
def issec(t): return t.split()[:1] == ['section'] or t.split()[:2] == ['noncomputable', 'section']
def isend(t): return t.split()[:1] == ['end']


def merged(A, X, B):
    """commands of `A end X section B end` as one section: the text after the last command of A; (text, note)"""
    have = {}; inc = []
    for t in A:
        if isvar(t):
            for w_, n, c in groups(t):
                if n[0] == '[': have[n] = n
                for y in names(n): have[y] = n
        elif t.startswith('include'): inc += t.split()[1:]
        elif t.startswith('omit') and ' in' not in t: inc = [y for y in inc if y not in t.split()]
    o = []
    if inc: o.append('omit ' + ' '.join(inc))
    o += X
    for t in B:
        if isvar(t):
            keep = []
            for w_, n, c in groups(t):
                nm = names(n)
                if n[0] == '[':
                    if have.get(n) == n: continue
                    keep.append(w_); have[n] = n; continue
                if nm and all(have.get(y) == n for y in nm): continue
                # the same variable with other brackets
                if nm and n[0] in '({' and ':' in n and all(have.get(y) and have[y][0] in '({' and have[y][1:-1].split(' : ', 1)[1:] == n[1:-1].split(' : ', 1)[1:] and y in names(have[y]) for y in nm):
                    keep.append(n[0] + ' '.join(nm) + n[-1])
                else: keep.append(w_)
                for y in nm: have[y] = n
            if keep: o.append('variable ' + ' '.join(keep))
        else: o.append(t)
    return o


stat = collections.Counter(); fail = set()
for rnd in range(12):
    if time.time() - t0 > secs: break
    p = os.path.join(work, 'sm_' + dot); open(p, 'w', encoding='utf-8', newline='\n').write(text)
    w = golf.Worker(rel, threads=4, path=os.path.abspath(p)); C = [c['text'].strip() for c in w.cmds]; n = len(C); bad = sum(1 for c in w.cmds if c['errs'])
    if rnd == 0: print(rel, 'loaded', round(time.time() - t0), 's', n, 'commands, errors', bad, flush=True)
    # sections: (start, end, level)
    st = []; S = []; up = {}
    for i, t in enumerate(C):
        if issec(t) or t.startswith('namespace'): st.append(i)
        elif isend(t) and st: a = st.pop(); S.append((a, i)); up[a] = st[-1] if st else -1
    S = [(a, b) for a, b in S if issec(C[a])]; S.sort(); by = {a: b for a, b in S}; cand = []
    for a, b in S:
        nxt = [(x, y) for x, y in S if x > b and up[x] == up[a]]
        if nxt:
            x, y = nxt[0]; X = C[b + 1:x]
            if not any(issec(t) or isend(t) or t.startswith('namespace') for t in X):
                A = [t for t in C[a + 1:b]]; dep = 0; top = []
                for t in A:                                             # only what stands directly in the section
                    if issec(t) or t.startswith('namespace'): dep += 1
                    elif isend(t): dep -= 1
                    elif dep == 0: top.append(t)
                B = C[x + 1:y]; k = 0; dep = 0; M = merged(top, X, B)
                if C[a].split()[:1] != C[x].split()[:1] and C[a].split()[0] == 'section' and C[x].split()[0] == 'noncomputable': pass
                old = sum(golf.count(t) for t in C[b:y + 1]); tx = '\n'.join(M + ['end']) + '\n'; g = old - golf.count(tx)
                key = 'M' + tx
                if g > 0 and key not in fail: cand.append((g, 'merge', b, y, tx, key, a))
    # variables that begin sections of the same level
    par = collections.defaultdict(list)
    for a, b in S:
        if a + 1 < b and isvar(C[a + 1]): par[up[a]].append((a, b))
    for z, L in par.items():
        for q in range(len(L) - 1):
            (a, b), (x, y) = L[q], L[q + 1]; g1, g2 = groups(C[a + 1]), groups(C[x + 1]); k = 0
            while k < min(len(g1), len(g2)) and g1[k][1] == g2[k][1]: k += 1
            if not k: continue
            for kk in sorted({k, 1}, reverse=True):
                H = ' '.join(v[0] for v in g1[:kk]); r1 = g1[kk:]; r2 = g2[kk:]
                O = ['variable ' + H] + [C[a]] + (['variable ' + ' '.join(v[0] for v in r1)] if r1 else []) + C[a + 2:x] + [C[x]] + (['variable ' + ' '.join(v[0] for v in r2)] if r2 else []) + C[x + 2:y + 1]
                tx = '\n'.join(O) + '\n'; g = sum(golf.count(t) for t in C[a:y + 1]) - golf.count(tx); key = 'H' + tx
                if g > 0 and key not in fail: cand.append((g, 'hoist', a, y, tx, key, a))
    cand.sort(key=lambda z: -z[0]); cand = cand[:60]
    if not cand: w.close(); break
    def go(c):
        t1 = time.time(); r = w.seg(c[2], c[3], c[4], hb=0).result(1500); stat['seg'] += 1; stat['s'] += time.time() - t1; return bool(r.get('ok')), (r.get('err') or [''])[0]
    with ThreadPoolExecutor(4) as ex: R = list(ex.map(go, cand))
    w.close(); time.sleep(1); ok = [c for c, r in zip(cand, R) if r[0]]; why = collections.Counter(re.sub(r'\d+|«[^»]*»', '', r[1])[:60] for r in R if not r[0])
    for c, r in zip(cand, R):
        if not r[0]: fail.add(c[5])
    take = []; used = set()
    for c in ok:
        rg = set(range(c[6], c[3] + 1))
        if rg & used: continue
        take.append(c); used |= rg
    raw = w.raw; parts = []; e = 0
    for c in sorted(take, key=lambda z: z[2]):
        parts.append(raw[e:w.cmds[c[2]]['start']].decode('utf-8')); parts.append(c[4]); e = w.cmds[c[3]]['stop']
    parts.append(raw[e:].decode('utf-8')); b0 = golf.count(text)
    if take: text = ''.join(parts)
    print(f"{rel} round {rnd} tried {len(cand)} possible {len(ok)} taken {len(take)} saves {b0-golf.count(text)} total {a0-golf.count(text)} {time.time()-t0:.0f}s {why.most_common(3)}", flush=True)
    if not take: break
if text != orig:
    wr = comp.wrap(text); msgs, sec = comp.compile(rel, wr, work, keep=False); done = msgs[-1]
    print(f"{rel} build tokens {a0} -> {golf.count(wr)} errors {done.get('errors')} changed {done.get('changed')} {sec:.0f}s", flush=True)
    if done['op'] == 'done' and not done['errors'] and not done['changed']:
        open(os.path.join(new, dot), 'w', encoding='utf-8', newline='\n').write(wr); print(f"{rel} SM OK saved {a0-golf.count(wr)} of {a0} in {time.time()-t0:.0f}s {dict(stat)}", flush=True)
    else: print(rel, 'SM NOT OK', msgs[:3], flush=True)
else: print(rel, 'SM nothing', round(time.time() - t0), 's', flush=True)
