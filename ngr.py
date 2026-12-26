"""ngr.py DIR [min]: repeated balanced token runs per file: what a local notation (or an abbreviation) could save"""
import collections, os, sys
import golf
D = sys.argv[1]; tot = 0; rows = []; SEP = {',', ';', ':=', '=>', '|', '·', '<;>', 'by', 'at', 'with', 'using', 'in', 'from', 'fun', 'let', 'have', 'show', ':', '∀', '∃', '∑', '∏', '<|', '|>.', '←', '→', '↔', '∧', '∨', '=', '≤', '<', '≥', '>', '..', '*', '/', '+', '-', '^', '•', '∈', '⊆', '•', 'then', 'else', 'if'}
def runs(ts, lo=2, hi=14):
    n = len(ts); S = [x[3] for x in ts]
    for i in range(n):
        d = 0; c = 0
        if S[i] in golf.CLOSE or S[i] in SEP: continue
        for j in range(i, min(n, i + hi)):
            s = S[j]
            if s in golf.OPEN: d += 1
            elif s in golf.CLOSE:
                d -= 1
                if d < 0: break
            c += ts[j][2]
            if d == 0 and j - i + 1 >= lo and s not in SEP: yield i, j + 1, c
for f in golf.files():
    q = D + '/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read(); ts = golf.ltoks(t); C = collections.Counter(); cost = {}; ends = {}
    # commands: a run may not cross a line that starts in column 0
    st = [a for a, b, c, s in ts if a == 0 or t[a - 1] == '\n']; bound = set(st); cur = 0; cid = []
    for a, b, c, s in ts:
        if a in bound: cur += 1
        cid.append(cur)
    pos = collections.defaultdict(list)
    for i, j, c in runs(ts):
        if cid[i] != cid[j - 1]: continue
        k = tuple(x[3] for x in ts[i:j]); pos[k].append(i); cost[k] = c
    best = []; used = [False] * len(ts); s = 0; res = []
    G = lambda k, n: n * (cost[k] - 1) - cost[k] - 4
    cand = sorted(((G(k, len(v)), k) for k, v in pos.items() if len(v) > 2 and G(k, len(v)) > 3), reverse=True)
    for g, k in cand:
        L = len(k); hit = []
        last = -99
        for i in pos[k]:
            if i >= last and not any(used[i:i + L]): hit.append(i); last = i + L
        if G(k, len(hit)) < 4: continue
        for i in hit:
            for x in range(i, i + L): used[x] = True
        s += G(k, len(hit)); res.append((G(k, len(hit)), len(hit), ' '.join(k)))
    tot += s; res.sort(reverse=True); rows.append((s, f, res[:7]))
rows.sort(reverse=True); print('sum', tot)
for r in rows[:22]: print(r[0], r[1][-44:], r[2])
