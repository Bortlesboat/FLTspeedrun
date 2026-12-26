"""Count the explicit binders of theorem headers that are never mentioned again in the header (hypotheses)."""
import golf, re, collections
from binders_lib import groups, DECL
import sim
fr=golf.frozen(); T=collections.Counter(); H=collections.Counter(); ex=[]
for f in golf.files():
    if f in fr: continue
    t=open(golf.PROOF+'/'+f,encoding='utf-8').read(); ts=golf.ltoks(t); n=len(ts)
    i=0
    while i<n:
        if ts[i][3] not in('theorem','lemma'): i+=1; continue
        i+=1
        if re.match(r'[\w«]',ts[i][3]): i+=1
        gs=[]
        while True:
            a=i; g,j=groups(ts,i,n)
            # keep token ranges
            k=i
            for x in g:
                d=0; e=k
                while True:
                    if e>=n: print('unclosed',f,t[ts[k][0]:ts[k][0]+200].replace('\n',' ')); break
                    s=ts[e][3]
                    if s in golf.OPEN: d+=1
                    elif s in golf.CLOSE:
                        d-=1
                        if d==0: break
                    e+=1
                gs.append((x,k,e+1)); k=e+1
            i=j
            if i<n and re.match(r"^[\w«»₀-₉']+$",ts[i][3]) and ts[i][3] not in(':',':=','|','where'):
                gs.append((('bare',(ts[i][3],),'',1),i,i+1)); i+=1
            else: break
        if ts[i][3]!=':': T['no colon']+=1; continue
        # statement until := or |
        d=0; j=i
        while j<n:
            s=ts[j][3]
            if s in golf.OPEN: d+=1
            elif s in golf.CLOSE: d-=1
            elif d==0 and s in(':=',): break
            elif d==0 and s=='|' and ts[j-1][3] not in('∣',) and t[ts[j][0]-3:ts[j][0]]=='\n  ' : break
            j+=1
        st=ts[i:j]; T['theorems']+=1
        # trailing explicit binders whose names are not mentioned later
        later=set(sim.root(x[3]) for x in st); m=0; names=0
        for (o,ns,ty,c),a,b in reversed(gs):
            if o!='(' or not ty: break
            if any(sim.root(x) in later for x in ns): break
            m+=1; names+=len(ns); T['tokens in tail hyps']+=c
        body=ts[j+1][3] if j+1<n else ''; b2=ts[j+2][3] if j+2<n else ''
        k='by intro' if body=='by' and b2=='intro' else 'by rintro' if body=='by' and b2=='rintro' else 'by' if body=='by' else 'fun' if body in('fun','λ') else 'term'
        if m:
            T['with tail hyps']+=1; T['tail binders']+=m; T['tail names']+=names; H[(k,min(names,6))]+=1
            # old cost per binder 3+names+|ty| ; new: per name |ty|+1 (repeat type for several names), + intro names
            sv=0
            T['save']+= (2*names - (1 if k=='by' else 2 if k=='term' else 0)) if m==names else 0
            T['multi']+= m!=names
print(dict(T)); 
for k,v in sorted(H.items(),key=str): print(k,v)
