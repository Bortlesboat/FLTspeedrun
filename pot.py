"""how much inlining could bring: theorems by number of textual uses, header and proof cost"""
import golf, json, os, re, collections, sys
from model import root, DECL
comp=re.compile(r"«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*")
fr=golf.frozen(); tok=collections.Counter(); D=[]
for f in golf.files():
    q='best/'+f.replace('/','.'); src=q if os.path.exists(q) else golf.PROOF+'/'+f
    t=open(src,encoding='utf-8').read().replace('\r\n','\n'); ts=golf.ltoks(t); n=len(ts); names=set()
    starts=[k for k in range(n) if (k==0 or '\n' in t[ts[k-1][1]:ts[k][0]]) and ts[k][0]-(t.rfind('\n',0,ts[k][0])+1)==0]
    for a,b in zip(starts,starts[1:]+[n]):
        seg=ts[a:b]; kw=next((j for j,x in enumerate(seg[:14]) if x[3] in DECL),None)
        if kw is None or kw+1>=len(seg) or seg[kw+1][3] in (':','(','{','['): continue
        names.add(a+kw+1)
        if f in fr: continue
        nl=comp.findall(seg[kw+1][3])
        if not nl: continue
        nm=nl[-1].strip('«»'); de=0; st=0; prf=None
        for j,x in enumerate(seg):
            if x[3] in golf.OPEN: de+=1
            elif x[3] in golf.CLOSE: de-=1
            elif de==0 and x[3]==':=': prf=j; break
            st+=x[2]
        if prf is None: continue
        D.append((f,seg[kw][3],nm,st,sum(x[2] for x in seg[prf+1:]),seg[0][3]=='@['))
    for k,(a,b,c,s) in enumerate(ts):
        if k in names: continue
        for z in comp.findall(s): tok[z.strip('«»')]+=1
G=collections.defaultdict(lambda:[0,0,0]); 
for f,kw,nm,st,p,at in D:
    n=tok[nm]
    if kw not in('theorem','lemma'): 
        G[(kw,'attr' if at else '',min(n,5))][0]+=1; G[(kw,'attr' if at else '',min(n,5))][1]+=st+p; continue
    g=st+1-(n-1)*p+2*n-1 if n else st+p+1
    k=('thm','attr' if at else '',min(n,8)); G[k][0]+=1; G[k][1]+=st+p+1; G[k][2]+=max(0,g)
for k in sorted(G): print(k,G[k])
print('sum of possible',sum(v[2] for k,v in G.items()), 'without attributes', sum(v[2] for k,v in G.items() if k[1]==''))

print('--- never named')
for f,kw,nm,st,p,at in sorted(D,key=lambda z:-(z[3]+z[4])):
    if tok[nm]==0 and kw in('theorem','lemma') and not at: print(f,nm,st,p)
print('--- attr', [(nm,st+p) for f,kw,nm,st,p,at in D if tok[nm]==0 and at][:20])
