"""show3.py REL CMD..: old and new text of commands, and the variables a declaration uses"""
import sys, named, p2, p3, golf
N = named.named(); A = named.with_at()
def show(rel, cs, n=260):
    F, p1 = p2.load(rel); P = p3.Plan3(F, p1, dict(named=named.named(rel), at=A)); P.run3(); t = P.text3(); lines = {}
    for o, i in P.where:
        if i is not None and i < 0: lines[-i - 1] = t[o:t.index('\n', o)]
    print('=====', rel, dict(P.log))
    for c in cs:
        x = P.bycmd[c]
        print('--', c, 'items' if c in P.items else 'kept ' + str(P.p1.get(c, {}).get('why', ''))[:80]); print('  OLD', x.text[:n].replace('\n', ' '))
        for l in sorted(lines):
            if l == c or l == max([z for z in lines if z <= c], default=-1): print('  LINE', l, lines[l][:300])
        if c in P.items:
            print('  NEW', P.decl_text(x)[:n].replace('\n', ' '))
            print('  ', ' '.join(f"{p3.BR[z.kind][0]}{z.name}:{z.ty[:18] if z.typed else '~'}>{'H' if P.map[c][q] == 'H' else P.slots[P.map[c][q]].name}{'!' if q in P.prots[c] else ''}" for q, z in enumerate(P.items[c])).replace('\n', ' ')[:500])
        elif c in P.keptD:
            w, inc = P.keptD[c]; print('   uses', [(F.vars[u].src, F.vars[u].kind, P.slots[P.uidslot[u]].name) for u in sorted(w)], 'inc', inc is not None)
if __name__ == '__main__': show(sys.argv[1], [int(z) for z in sys.argv[2:]])
