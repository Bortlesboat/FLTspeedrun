"""destructuring patterns in binder position: how many and how many tokens a plain name would save"""
import collections, os, sys
import golf
from args import Scan
D='best'; N=collections.Counter(); G=collections.Counter(); ex=collections.defaultdict(list); names_=collections.Counter()
def parg(sc,j):
    """end of a pattern that begins at token j"""
    ts=sc.ts
    if j>=sc.n: return None
    if ts[j][3] in ('mk','receipt'):
        e=j+1
        for _ in range(2 if ts[j][3]=='mk' else 3):
            e=parg(sc,e)
            if e is None: return None
        return e
    if ts[j][3] in golf.OPEN: return sc.op[j]+1 if j in sc.op else None
    r=sc.arg(j); return None if r is None or r[1] else r[0]
def leaves(ts,a,b): return [ts[i][3] for i in range(a,b) if ts[i][3] not in ('⟨','⟩',',','|','(',')','mk','receipt')]
def note(w,ts,a,b):
    """pattern ts[a:b]"""
    s=[ts[i][3] for i in range(a,b)]
    if not s or s[0] not in ('⟨','mk','receipt'): return
    lv=leaves(ts,a,b); kind='rfl' if 'rfl' in lv else 'alt' if '|' in s else 'empty' if not lv else 'plain'
    N[w,kind]+=1; G[w,kind]+=len(s)-1; 
    if kind=='plain': names_[len(lv)]+=1
    if len(ex[w,kind])<4: ex[w,kind].append(' '.join(x[3] for x in ts[max(0,a-1):b+4]))
for f in golf.files():
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read(); sc=Scan(t); ts=sc.ts; n=sc.n
    for i in range(n):
        s=ts[i][3]
        if s in ('ν','μ','names'):
            j=i+1
            for _ in range({'ν':1,'μ':2,'names':3}[s]):
                r=parg(sc,j)
                if r is None: break
                note(s,ts,j,r); j=r
        elif s in ('intro','rintro'):
            j=i+1; ln=t.count('\n',0,ts[i][0])
            while j<n and t.count('\n',ts[j-1][1],ts[j][0])==0 and ts[j][3] not in (';','<;>',')','|',','):
                r=parg(sc,j)
                if r is None: break
                note(s,ts,j,r); j=r
        elif s in ('obtain','have','let'):
            j=i+1
            if j<n and ts[j][3] in ('⟨','mk','receipt'):
                r=parg(sc,j)
                if r and r<n and ts[r][3] in (':=',':'): note(s+(' :' if ts[r][3]==':' else ''),ts,j,r)
        elif s=='fun':
            j=i+1
            while j<n and ts[j][3] not in ('=>','|',':'):
                e=sc.op[j]+1 if ts[j][3] in golf.OPEN and j in sc.op else j+1; note(s,ts,j,e); j=e
        elif s=='with' and i+1<n and ts[i+1][3]=='⟨' and i+1 in sc.op: note(s,ts,i+1,sc.op[i+1]+1)
for k in sorted(N,key=lambda z:-G[z]): print(k,N[k],'tokens a plain name saves',G[k]); [print('      ',x[:140]) for x in ex[k]]
print(sum(N.values()),sum(G.values()),'plain',sum(v for k,v in N.items() if k[1]=='plain'),sum(v for k,v in G.items() if k[1]=='plain')); print(sorted(names_.items()))
