import collections, os, sys
import golf
from args import Scan
D=sys.argv[1]; C=collections.Counter(); tot=0; H=collections.Counter()
for f in golf.files():
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read(); sc=Scan(t)
    for x in sc.ts: C[x[3]]+=1; tot+=1
print(tot,len(C))
a=C.most_common(150)
print(' | '.join(f'{k} {v}' for k,v in a))
