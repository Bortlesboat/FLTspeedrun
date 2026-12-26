"""dotcount.py: long names followed by a plain name: could be x.f instead"""
import sys, os, collections, re
sys.path.insert(0,'.'); import golf
C=collections.Counter(); X=collections.defaultdict(list)
for f in golf.files():
    q='best5/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf8').read()
    if not t.strip(): continue
    T=[x[3] for x in golf.ltoks(t)]
    for i in range(len(T)-1):
        a,b=T[i],T[i+1]
        if a.count('.')>=1 and re.match(r"[A-Z«]",a) and re.match(r"^[\w«][\w«»₁₂₃'.]*$",b) and b not in ('by','fun','at','with','from') and not b[0].isdigit():
            C[a]+=1; X[a].append((f.split('/')[-1],' '.join(T[max(0,i-3):i+4])))
print(sum(C.values()))
for a,n in C.most_common(60): print(n,a,'|',X[a][0],'|',X[a][len(X[a])//2])
