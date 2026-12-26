import sys, p2, p3
from p2 import *
for rel in sys.argv[1:]:
    F, p1 = p2.load(rel); P = p3.Plan3(F, p1, {}); P.build(); P._end = {}
    P.hc = {i: P.hcost(i) for i in P.items}; P.refresh(); P.remap_kinds()
    for i in P.everyone():
        if i in P.items or i in P.keptD: ok = P.check(i)
        else: ok = P.check_nota(i)
        if ok: continue
        x = P.bycmd[i]; print('==', rel, i, 'items' if i in P.items else 'kept' if i in P.keptD else 'nota', x.text[:110].replace('\n', ' '))
        if i in P.items:
            it = P.items[i]; us = {q: P.find(sl) for q, sl in P.use[i].items()}; sl = set(us.values())
            why = []
            if len(sl) < len(us): why.append('same slot twice')
            last = (-1, 0); hdr = False
            for q, t in enumerate(it):
                y = us.get(q)
                if y is None:
                    if t.kind == 0: hdr = True
                    continue
                s = P.S[y]
                if not P.vis(s, i): why.append(f'{q} {t.name} not visible')
                p = P.pos(s)
                if t.kind == 0:
                    if hdr or p < last: why.append(f'{q} {t.name} order')
                    last = p
                for d in t.deps:
                    if d not in us or P.pos(P.S[us[d]]) >= p: why.append(f'{q} {t.name}:{t.ty} dep {d} {it[d].name}')
                if (s.ty or P.anchored.get(y)) and P.ikey(i, q) != P.skey(s) and t.u != s.org: why.append(f'{q} {t.name} key')
            if P.ok[i]['kw'] == 'theorem':
                for s in P.inst:
                    if s.id not in sl and P.idep[s.id] <= sl and P.vis(s, i): why.append('extra ' + F.vars[s.org].ty + ' deps ' + ' '.join(F.vars[d].name or F.vars[d].ty for d in F.vars[s.org].deps))
            print('    ', why[:4])
        elif i in P.keptD:
            w, inc = P.keptD[i]; print('     whole', [F.vars[u].name or F.vars[u].ty for u in w], 'inc', inc and [F.vars[u].name or F.vars[u].ty for u in inc], P.p1.get(i, {}).get('why', '')[:200])
            if inc is not None:
                sl = {P.find(P.slotof[u]) for u in inc}
                print('     extra', [F.vars[s.org].ty for s in P.inst if s.id not in sl and P.idep[s.id] <= sl and P.vis(s, i)][:4])
