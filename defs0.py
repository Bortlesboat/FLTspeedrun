import golf, os, collections, re, sys, cut
from inl import COMP, plain
D=sys.argv[1]; T={}
use=collections.Counter(); lis=collections.Counter(); defs={}
for f in golf.files():
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf8').read()
    for a,b,nm in cut.commands(t):
        ts=golf.ltoks(t[a:b]); w=[x[3] for x in ts]
        own=nm.split('.')[-1] if nm else None; seen=False; br=[]
        for i,s in enumerate(w):
            if s=='[': br.append(i and w[i-1] in ('simp','rw','unfold','simpa','simp_rw','norm_num','dsimp','only','simp_all','grind','rwa','erw'))
            elif s==']' and br: br.pop()
            for z in COMP.findall(s):
                z=plain(z)
                if z==own and not seen: seen=True; continue
                use[z]+=1
                if br and br[-1] or i and w[i-1] in ('unfold','delta'): lis[z]+=1
        if nm and w and any(k in w[:6] for k in ('def','abbrev')):
            d=0; p=None
            for i,s in enumerate(w):
                if s in golf.OPEN: d+=1
                elif s in golf.CLOSE: d-=1
                elif s==':=' and d==0: p=i; break
            if p is None: continue
            body=golf.count(t[a:b][ts[p][1]:]); 
            # binders in the head
            defs[nm]=(golf.count(t[a:b]),body,f,t[a:b],w[:p])
C=collections.Counter(d[0] for d in defs.values())
print(len(defs),'defs cost',sum(d[0] for d in defs.values()))
R=[]
for n,(c,b,f,t,h) in defs.items():
    k=use[n.split('.')[-1]]; l=lis[n.split('.')[-1]]; r=k-l
    g=c-r*(b+1)+l*2
    R.append((g,k,l,c,b,n,f.split('/')[-1],t))
R.sort(key=lambda x:-x[0])
pos=[r for r in R if r[0]>=3]
print('positive',len(pos),sum(r[0] for r in pos)); print(collections.Counter(min(r[1]-r[2],6) for r in pos))
for r in pos[:70]: print(r[:7],' '.join(r[7].split())[:170])
