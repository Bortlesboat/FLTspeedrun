"""acct.py REL: where the text costs more than the plan said"""
import sys, named, p2, p3, golf
rel = sys.argv[1]; F, p1 = p2.load(rel); P = p3.Plan3(F, p1, dict(named=named.named(rel), at=named.with_at())); g = P.run3(); t = P.text3()
by, ev = P.lines(); w = [(o, i) for o, i in P.where if i is not None]; txt = {}
for k, (o, i) in enumerate(w):
    e = w[k + 1][0] if k + 1 < len(w) else len(t); txt[i] = t[o:e]
print('plan', g, 'real', golf.count(F.raw.decode('utf-8')) - golf.count(t))
# headers: old text of the declaration minus its old binders plus the planned header
import p1 as P1
tot = 0
for i in P.items:
    x = P.bycmd[i]; r = P.p1[i]; base = golf.count(x.text[:r['at']]) + golf.count(x.text[r['endb']:]); new = golf.count(P.decl_text(x)); d = new - base - P.hcost(i)
    tot += d
    if d: print('decl', i, d, P.decl_text(x)[:150].replace('\n', ' '))
print('headers', tot); lt = 0
for c in sorted(set(by) | set(ev)):
    z = P.linecost(by.get(c, [])); c0 = 1 + z[0]
    for q, k in ev.get(c, []): c0 += 1 if k in z[2] else 3; z[2].add(k)
    d = golf.count(txt[-c - 1]) - c0; lt += d
    if d: print('line', c, d, txt[-c - 1][:200])
print('lines', lt)
for x in F.cmds:
    if x.i not in P.items and x.i in txt and x.word != 'variable':
        d = golf.count(txt[x.i]) - golf.count(x.text)
        if d: print('other', x.i, d, x.text[:80], '->', txt[x.i][:80])
