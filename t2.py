# smoke test of every worker operation on one small file
import time, golf, sys, json
rel=sys.argv[1]
t=time.time()
w=golf.Worker(rel,threads=3)
print('loaded',w.info,round(time.time()-t,1),flush=True)
print(sum(c['ms'] for c in w.cmds), 'ms total;', len(w.cmds),'cmds; tokens',sum(golf.count(c['text']) for c in w.cmds))
bad=[c for c in w.cmds if c['errs']]
print('commands with errors',len(bad),[ (c['i'],c['errs'][:1]) for c in bad[:3]])
for c in w.cmds[:6]: print(c['i'],c['kind'],c['ms'],c['hb'],c['errs'],c['consts'][:3],repr(c['text'][:80]))
k=max(range(len(w.cmds)),key=lambda i:w.cmds[i]['ms'])
c=w.cmds[k]; print('slowest',k,c['ms'],c['consts'])
t=time.time(); print('base',w.base(k,c['text']),round(time.time()-t,2),flush=True)
t=time.time(); print('same text',w.tryit(k,c['text']).result(),round(time.time()-t,2),flush=True)
t=time.time(); fs=[w.tryit(k,c['text']+' ') for _ in range(4)]; print('4 parallel',[f.result().get('ms') for f in fs],round(time.time()-t,2),flush=True)
ts=golf.toks(c['text']); a=ts[-1][0]
t=time.time(); print('last token cut',w.tryit(k,c['text'][:a]).result(),round(time.time()-t,2),flush=True)
w.send({'op':'steps','i':k}); st=w.q.get(timeout=600)
print('steps',len(st['steps']),'refs',len(st['refs']))
b=c['text'].encode()
for i,s in enumerate(st['steps'][:25]): print(i,s[2],s[3],s[4],repr(b[s[0]:s[1]].decode()[:70]))
json.dump(st,open('steps.json','w'))
S=st['steps']
t=time.time()
fs=[(i,w.ask({'op':'run','s':i,'text':'grind','hb':20000})) for i in range(0,min(len(S),12))]
for i,f in fs: print('run grind',i,f.result())
print(round(time.time()-t,2),flush=True)
t=time.time()
fs=[(i,w.ask({'op':'search','s':i,'hb':20000})) for i in range(0,min(len(S),4))]
for i,f in fs: print('search',i,f.result())
print(round(time.time()-t,2),flush=True)
w.close()
