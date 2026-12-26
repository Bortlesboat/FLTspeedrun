"""declarations by the number of places that mention them (by last name component)"""
import golf, json, os, re, collections, model
from model import root, DECL
fr=golf.frozen(); tok=collections.Counter(); where=collections.defaultdict(list); decl={}
files=[f for f in golf.files()]
comp=re.compile(r"«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*")
info={}
for f in files:
    t=open(golf.PROOF+'/'+f,encoding='utf-8').read().replace('\r\n','\n'); ts=golf.ltoks(t)
    i=0; n=len(ts)
    names=set()
    for k in range(n-1):
        if ts[k][3] in DECL and ts[k+1][3] not in('(',':','{','['):
            names.add(k+1)
    for k,(a,b,c,s) in enumerate(ts):
        if k in names: continue
        cs=comp.findall(s)
        for z in cs: tok[z.strip('«»')]+=1; 
        for z in cs:
            if len(where[z.strip('«»')])<4: where[z.strip('«»')].append((f,a,s))
    info[f]=(t,ts)
json_out=[]
T=collections.Counter()
for f in files:
    if f in fr: continue
    m=f.replace('/','.')[:-5]
    p='ctx/'+m+'.ctx.json'
    if not os.path.exists(p): continue
    d=json.load(open(p,encoding='utf-8'))
    t=info[f][0]; raw=t.encode('utf-8')
    for c in d['cmds']:
        tx=raw[c['start']:c['stop']].decode('utf-8'); ts=golf.ltoks(tx)
        kw=next((x[3] for x in ts if x[3] in DECL),None)
        if kw is None or not c['consts']: continue
        k=next(q for q,x in enumerate(ts) if x[3]==kw)
        if k+1>=len(ts): continue
        nm=comp.findall(ts[k+1][3])
        if not nm or ts[k+1][3] in(':','(','{','['): continue
        last=nm[-1].strip('«»'); u=tok[last]; attr=ts[0][3]=='@['
        cost=sum(x[2] for x in ts)
        T[(kw,min(u,6))]+=1; T[(kw,min(u,6),'cost')]+=cost
        if kw in('theorem','lemma') and u==1:
            w=where[last][0]
            # statement cost: tokens before := 
            de=0; st=0
            for q,x in enumerate(ts):
                if x[3] in golf.OPEN: de+=1
                elif x[3] in golf.CLOSE: de-=1
                elif de==0 and x[3]==':=': break
                st+=x[2]
            T['stmt1']+=st; T['same file']+= w[0]==f
            json_out.append((f,c['i'],ts[k+1][3],st,cost,w[0],w[1],w[2]))
for k in sorted((k for k in T if isinstance(k,tuple) and len(k)==2)): print(k,T[k],'tokens',T[k+('cost',)])
print('single-use theorems',len(json_out),'statement tokens',T['stmt1'],'used in the same file',T['same file'])
json.dump(json_out,open('once.json','w',encoding='utf-8'),ensure_ascii=False)
