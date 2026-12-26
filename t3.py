# smoke test of the step checker: every recorded step, re-run unchanged, must give the same goals
import time, golf, sys, json, collections
rel=sys.argv[1]; lim=int(sys.argv[2]) if len(sys.argv)>2 else 40
t=time.time(); w=golf.Worker(rel,threads=4)
print('loaded',w.info,round(time.time()-t,1),flush=True)
print(sum(c['ms'] for c in w.cmds),'ms',len(w.cmds),'cmds; errors',[(c['i'],c['errs'][:1]) for c in w.cmds if c['errs']][:3])
big=sorted((c for c in w.cmds if c['proofs']),key=lambda c:-len(c['text']))[:lim]
stat=collections.Counter(); tb=tl=0; bad=[]
for c in big:
    k=c['i']; t=time.time(); b=w.base(k,c['text']); 
    if not b['ok']: print('base failed',c['consts'],b); continue
    w.send({'op':'steps','i':k}); st=w.q.get(timeout=900); tb+=time.time()-t
    raw=c['text'].encode(); S=st['steps']
    t=time.time(); fs=[]
    for i,s in enumerate(S):
        if not s[3]: continue
        col=len(raw[:s[0]].decode().split('\n')[-1])
        fs.append((i,s,w.ask({'op':'local','s':i,'e':i,'text':' '*col+raw[s[0]:s[1]].decode(),'hb':200000})))
    for i,s,f in fs:
        r=f.result(); stat[(r.get('why'),r.get('diff'))]+=1
        if not r['ok'] and len(bad)<14: bad.append((s[2],r,raw[s[0]:s[1]].decode()[:100]))
    tl+=time.time()-t; print(c['consts'][:1],c['ms'],'ms; steps',len(S),round(tb,1),round(tl,1),flush=True)
print('commands',len(big),'base+steps',round(tb,1),'s; local',round(tl,1),'s'); print(stat)
for b in bad: print(b)
c=big[3]; k=c['i']; w.base(k,c['text']); w.send({'op':'steps','i':k}); st=w.q.get(timeout=900); raw=c['text'].encode()
print(c['consts'],'steps',len(st['steps']),'terms',len(st['terms']),'idents',len(st['idents']),st['idents'][:6])
t=time.time(); fs=[(x,w.ask({'op':'tclose','t':x[3],'text':q,'hb':20000}),q) for x in st['terms'][:30] for q in ('grind','simp','assumption')]
for x,f,q in fs:
    r=f.result()
    if r['ok']: print('tclose',q,r['ms'],raw[x[0]:x[1]].decode()[:80])
print(round(time.time()-t,1)); t=time.time()
fs=[(i,w.ask({'op':'search','s':i,'hb':20000})) for i,s in enumerate(st['steps'][:12]) if s[3]]
for i,f in fs: print('search',i,raw[st['steps'][i][0]:st['steps'][i][1]].decode()[:50],str(f.result())[:300])
print(round(time.time()-t,1)); w.close()
