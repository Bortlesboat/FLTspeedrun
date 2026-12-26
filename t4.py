import golf,sys,json
w=golf.Worker(sys.argv[1],threads=2)
def show(t,raw,d=0,lim=5):
    if not t: return
    if t[0]=='' or t[0]=='ident': print('  '*d+repr(t[3])[:50]); return
    print('  '*d+t[0].replace('Lean.Parser.','').replace('Command.','C.').replace('Term.','T.'),'|',raw[t[1]:t[2]].decode()[:50].replace('\n','\\n'))
    if d<lim:
        for x in t[3:]: show(x,raw,d+1,lim)
seen=set()
for c in w.cmds:
    k=c['text'].split()[0]
    if '@[' in c['text'][:3]: k='@'+c['text'].split(']')[1].split()[0]
    if k in ('open','variable','section','end','noncomputable') and k in seen: continue
    if k in seen or (k=='section'): continue
    seen.add(k); print('=====',c['i'],c['kind'],repr(c['text'][:120])); w.send({'op':'tree','i':c['i']}); t=w.q.get()['tree']; show(t,c['text'].encode() if False else w.raw)
w.close()
