import sys,p2,golf
F,p1=p2.load(sys.argv[1]); P=p2.Plan(F,p1,{}); t=P.run()
K='()  {}  ⦃⦄ []'.split()
for i in getattr(P,'fail',[])[:int(sys.argv[2]) if len(sys.argv)>2 else 6]:
    it=P.items[i]; print('== cmd',i,P.ok[i]['name'][-50:],P.ok[i]['kw'])
    for q,x in enumerate(it):
        s=P.slots.get(P.uidslot.get(x.u)) if x.forced else None
        print('   ',q,K[x.kind],x.name,'|',x.ty.replace('\n',' ')[:60],'| deps',x.deps,'forced' if x.forced else x.o,'ment' if x.ment else 'hyp', (s.pos,s.name,s.kinds,s.end) if s else '')
