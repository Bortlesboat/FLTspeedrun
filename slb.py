"""slb.py DIR: upper bound for `attribute [local simp] a b c` per file: names in simp lists"""
import collections, os, sys
import golf, cut
D = sys.argv[1]; SI = {'simp', 'simp_all', 'simpa', 'field_simp', 'norm_num', 'push_cast', 'simp_rw'}
tot = 0; rows = []; hist = collections.Counter()
for f in golf.files():
    q = D + '/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
    U = collections.defaultdict(lambda: [0, 0])
    for a, b, nm in cut.commands(t):
        w = [x[3] for x in golf.ltoks(t[a:b])]; i = 0
        while i < len(w):
            if w[i] in SI and i + 1 < len(w) and w[i + 1] == '[':
                j = i + 2; d = 1; it = [[]]
                while j < len(w) and d:
                    d += (w[j] in golf.OPEN) - (w[j] in golf.CLOSE)
                    if d == 1 and w[j] == ',': it.append([])
                    elif d: it[-1].append(w[j])
                    j += 1
                for x in it:
                    if len(x) == 1 and ('.' in x[0] or '_' in x[0]) and not x[0].split('.')[0] in ('h', 'this', 'hx', 'he') and not x[0].startswith('h.') and len(x[0]) > 5:
                        e = 3 if len(it) == 1 else 2
                        if len(it) == 1 and w[i - 1] == 'by' and w[i] in ('simp', 'simp_all') and (j >= len(w) or w[j] in golf.CLOSE or w[j] in (',', '|', '⟩')): e = 4
                        U[x[0]][0] += 1; U[x[0]][1] += e
                i = j
            else: i += 1
    g = sum(max(0, s - 1) for n, s in U.values()); m = sum(max(0, s - 1) for n, s in U.values() if n >= 2)
    for n, s in U.values(): hist[min(n, 6)] += 1
    if g > 5: tot += g - 5; rows.append((g - 5, m, f, len(U), sorted(((n, s, x) for x, (n, s) in U.items()), reverse=True)[:5]))
rows.sort(reverse=True); print('bound', tot, 'names used twice or more', sum(r[1] for r in rows), dict(hist))
for r in rows[:25]: print(r)
