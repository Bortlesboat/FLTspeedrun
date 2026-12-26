import sys,os,collections
ROOT=sys.argv[1]; 
sys.path.insert(0,os.path.join(ROOT,'judge'))
import flttokens as F
R=F.rules()
files=[]
for r,d,fs in os.walk(os.path.join(ROOT,'proof-tokens')):
    d[:]=[x for x in d if x!='.lake']
    for f in fs:
        if f.endswith('.lean'): files.append(os.path.join(r,f))
T={}
for p in files:
    t=open(p,encoding='utf-8').read()
    T[p]=[t[k[1]:k[2]] for k in F.Lexer(t,R).tokens()]
import re
isname=re.compile(r"^[«A-Za-zα-ωℝℕℤℚℂ_].*")
for n in (2,3,4,5,6,7,8):
    C=collections.Counter()
    for p,ts in T.items():
        last={}
        for i in range(len(ts)-n+1):
            g=tuple(ts[i:i+n])
            if g in last and i<last[g]+n: continue   # non overlapping
            last[g]=i; C[g]+=1
    rows=sorted(((c*(n-1),c,g) for g,c in C.items() if c>=8),reverse=True)[:int(sys.argv[2])]
    print('=== n',n)
    for s,c,g in rows: print(s,c,' '.join(g))
