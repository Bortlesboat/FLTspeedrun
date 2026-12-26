"""simpdel.py OUT DIR FILE [SECS]: which @[simp] lemmas does each command of FILE need, and what could stand in for one of them.
Result: OUT/<file>.json {command: {name, need: [...], fix: {lemma: [extra tokens, new text]}}}"""
import collections, json, os, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
import golf
from simplib import calls, change
out, d, rel = sys.argv[1:4]; SECS = float(sys.argv[4]) if len(sys.argv) > 4 else 5000; dot = rel.replace('/', '.'); os.makedirs(out, exist_ok=True)
J = json.load(open('simplem.json', encoding='utf-8')); L = {x['name']: x for x in J['L']}; before = set(J['closure'].get(rel, []))
src = os.path.join(d, dot) if os.path.exists(os.path.join(d, dot)) else os.path.join(golf.PROOF, rel); t0 = time.time()
w = golf.Worker(rel, threads=4, path=os.path.abspath(src)); C = w.cmds; P = lambda s: s.replace('«', '').replace('»', '')
N = collections.Counter(); at = {n: k for k, c in enumerate(C) for n in c['consts']}
print(rel, 'loaded', round(time.time() - t0), 's', len(C), 'commands, errors', sum(1 for c in C if c['errs']), flush=True)
def ok(k, off, text):
    if time.time() - t0 > SECS or w.p.poll() is not None: return False
    N['tests'] += 1; x = ('attribute [-simp] ' + ' '.join(off) + ' in\n' if off else '') + text
    r = w.ask({'op': 'try', 'i': C[k]['i'], 'text': x, 'hb': 0, 'quiet': 1, 'ms': 60000}).result(timeout=400)
    return bool(r.get('ok')) and r.get('ms', 0) < 3 * (C[k]['ms'] or 0) + 4000
def has(k, n):
    r = w.ask({'op': 'try', 'i': C[k]['i'], 'text': f'attribute [-simp] {n} in\nexample : True := trivial', 'hb': 0, 'quiet': 1, 'ms': 40000}).result(timeout=400)
    return bool(r.get('ok')) or str(r.get('err')).startswith("['missing")
todo = [k for k, c in enumerate(C) if c['consts'] and not c['errs'] and calls([x[3] for x in golf.ltoks(c['text'])])]
if not todo: json.dump({}, open(out + '/' + dot + '.json', 'w')); print(rel, 'SD nothing'); sys.exit()
last = todo[-1]; EX = ThreadPoolExecutor(6)
cand = [n for n, x in L.items() if x['file'] in before or x['file'] == rel and at.get(P(n), 1e9) < last]
good = [n for n, r in zip(cand, EX.map(lambda n: has(last, n), cand)) if r]
print('lemmas in sight', len(cand), 'switchable', len(good), 'commands', len(todo), f'{time.time()-t0:.0f}s', [n for n in cand if n not in good][:5], flush=True)
RES = {}; lk = threading.Lock()
def study(k):
    t = C[k]['text']; vis = [n for n in good if L[n]['file'] != rel or at.get(P(n), 1e9) < k]; ws = [x[3] for x in golf.ltoks(t)]; off = []; need = []
    if not vis: return
    def solve(A):
        if ok(k, off + A, t): off.extend(A); return
        if len(A) == 1: need.append(A[0]); return
        m = len(A) // 2; solve(A[:m]); solve(A[m:])
    solve(vis); fix = {}; n = len(calls(ws))
    for x in need:
        H = [h for h in L[x]['H'] if P(h) != P(x)][:6]; best = None; opts = []
        for h in H: opts.append((h,))
        if len(H) > 1: opts.append(tuple(H))
        full = [o for o in opts]
        for o in full:
            nt = change(t, add=o)
            if best and golf.count(nt) - golf.count(t) >= best[0]: continue
            if ok(k, [x], nt): best = (golf.count(nt) - golf.count(t), nt, list(o), None)
        if best and len(best[2]) > 2:           # which of the names are needed
            o = list(best[2])
            for h in list(o):
                p = [z for z in o if z != h]
                if p and ok(k, [x], change(t, add=p)): o = p
            nt = change(t, add=o); best = (golf.count(nt) - golf.count(t), nt, o, None)
        if best and n > 1:                      # which of the calls needs them
            for q in range(n):
                nt = change(t, add=best[2], which={q}); c = golf.count(nt) - golf.count(t)
                if c < best[0] and ok(k, [x], nt): best = (c, nt, best[2], q); break
        if best: fix[x] = best
    with lk: RES[k] = {'name': (C[k]['consts'] or ['?'])[0], 'text': t, 'need': need, 'fix': fix, 'cost': golf.count(t)}
list(EX.map(study, todo))
json.dump(RES, open(out + '/' + dot + '.json', 'w', encoding='utf-8'), ensure_ascii=False)
print(rel, 'SD done', len(RES), 'of', len(todo), 'needs', sum(len(r['need']) for r in RES.values()), 'with a stand-in', sum(len(r['fix']) for r in RES.values()), dict(N), f'{time.time()-t0:.0f}s', flush=True); w.close()
