import golf,sys,json,time
rel='OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean'
t=time.time(); w=golf.Worker(rel); print('loaded',time.time()-t,len(w.cmds))
c=[c for c in w.cmds if c['proofs']][5]
print(c['text'][:600]); r=w.ask({'op':'base','i':c['i'],'text':c['text']}).result(100); print(r['ok'],len(r['steps']),len(r['terms']),len(r['idents']))
print(json.dumps(r['tree'],ensure_ascii=False)[:1500])
print(w.ask({'op':'sig','i':c['i']}).result(100))
raw=c['text'].encode(); sp=[(x[0],x[1],x[2]) for x in r['idents'] if x[2] and '.' in x[2]][:6]
print(sp); u=w.ask({'op':'uses','i':c['i'],'spots':[[a,[b,n]] for a,b,n in sp]}).result(100); print(json.dumps(u,ensure_ascii=False)[:3000])
w.close()
