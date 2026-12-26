"""how often is a name repeated in the simp lists of one file"""
import collections, os, sys
sys.stdout.reconfigure(encoding='utf-8')
import golf
W={'simp','simpa','simp_all','dsimp','simp_rw','grind','field_simp','norm_num','unfold','push_cast','norm_cast','rw','rwa','nlinarith','linarith','simp?','simp_all?'}
tot=collections.Counter(); best=[]; names=collections.Counter()
SY=collections.Counter()
for f in golf.files():
    if f in golf.frozen(): continue
    q='best/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read(); ts=golf.ltoks(t); n=len(ts); C=collections.defaultdict(collections.Counter)
    for x in ts:
        if not (x[3][0].isalnum() or x[3][0] in '_«.'): SY[x[3]]+=1
    i=0
    while i<n:
        w=ts[i][3]
        if w in W:
            j=i+1; only=False
            while j<n and ts[j][3] in ('only','!','?','at'): only|=ts[j][3]=='only'; j+=1
            if j<n and ts[j][3]=='[':
                d=0; k=j; item=[]; items=[]
                while k<n:
                    s=ts[k][3]
                    if s in golf.OPEN: d+=1
                    if s in golf.CLOSE:
                        d-=1
                        if d==0: items.append(item); break
                    if d==1 and s==',': items.append(item); item=[]
                    elif not(d==1 and s=='['): item.append(s)
                    k+=1
                g='simp' if w in('simp','simpa','simp_all','dsimp','field_simp','norm_num') else w
                for it in items:
                    if len(it)==1 and not only: C[g][it[0]]+=1
                    elif len(it)==1: C[g+' only'][it[0]]+=1
                i=k
        i+=1
    for g,c in C.items():
        for nm,k in c.items():
            tot[g]+=k
            if g=='simp' and k>=4: best.append((2*k-6,k,nm,f[-40:]))
            if g=='grind' and k>=4: best.append((2*k-7,k,'grind '+nm,f[-40:]))
print(dict(tot)); best.sort(reverse=True); print(len(best), sum(b[0] for b in best)); 
for b in best[:40]: print(b)
print(SY.most_common(40))
