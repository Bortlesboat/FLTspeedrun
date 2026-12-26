import sys,p2,golf
F,p1=p2.load(sys.argv[1]); P=p2.Plan(F,p1,{}); t=P.run()
tot=0
for s in sorted(P.slots.values(),key=lambda s:s.pos):
    ty=P.tytext(s.ty) if s.ty else ''
    print(s.pos[0],'()  {}  ⦃⦄ []'.split()[s.kinds[0][1]],(s.name or '')[:8].ljust(8),'uses',str(s.uses).rjust(3),'forced' if s.uid else '      ','cost',1+golf.count(ty) if ty else 1,ty[:90].replace('\n',' '),'' if s.key is not None or s.uid else '(pool)', 'end',s.end)
print(dict(P.log))
import collections
C=collections.Counter()
for i,it in P.items.items():
    for q,x in enumerate(it):
        if P.map[i][q]=='H': C[('()  {}  ⦃⦄ []'.split()[x.kind],x.ty.replace('\n',' ')[:100] if x.typed else '', 'ment' if x.ment else 'hyp', P.pop[(x.canon,1)])]+=1
for k,c in C.most_common(60): print(c,k)
