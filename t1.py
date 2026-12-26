import time, golf
t=time.time()
w=golf.Worker('OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean',threads=3)
print('loaded',w.info,round(time.time()-t,1))
print(sum(c['ms'] for c in w.cmds), 'ms total;', len(w.cmds),'cmds; tokens',sum(golf.count(c['text']) for c in w.cmds))
for c in w.cmds[:12]: print(c['i'],c['kind'],c['ms'],c['hb'],c['errs'],c['consts'][:3],repr(c['text'][:80]))
k=max(range(len(w.cmds)),key=lambda i:w.cmds[i]['ms'])
c=w.cmds[k]; print('slowest',k,c['ms'],c['consts']); 
t=time.time(); print(w.base(k,c['text']),round(time.time()-t,2))
t=time.time(); print(w.tryit(k,c['text']).result(),round(time.time()-t,2))
t=time.time(); fs=[w.tryit(k,c['text']+' ') for _ in range(4)]; print([f.result()['ms'] for f in fs],round(time.time()-t,2))
ts=golf.toks(c['text']); a=ts[-1][0]
t=time.time(); print(w.tryit(k,c['text'][:a]).result(),round(time.time()-t,2))
tr=w.tree(k); print(str(tr)[:600])
w.close()
