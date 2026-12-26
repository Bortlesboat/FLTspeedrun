"""etas.py DIR: `ν x F f x` and the like (f alone would do)"""
import sys, os, collections, re
sys.path.insert(0,'.'); import golf
D=sys.argv[1]; C=collections.Counter(); X=collections.defaultdict(list)
nm=lambda x: bool(re.match(r"^[\w«][\w«»₁₂₃₄₀₅'.!?]*$",x)) and not x[0].isdigit()
for f in golf.files():
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf8').read()
    T=[x[3] for x in golf.ltoks(t)]
    for i in range(1,len(T)-6):
        if T[i]=='ν' and nm(T[i+1]):
            x=T[i+1]; b=T[i+2:i+9]; k=None
            if b[0]=='F' and nm(b[1]) and b[2]==x: k='F f x'
            elif b[0]=='G' and nm(b[1]) and nm(b[2]) and b[3]==x and b[2]!=x: k='G f a x'
            elif b[0]=='W' and nm(b[1]) and nm(b[2]) and nm(b[3]) and b[4]==x: k='W f a b x'
            elif b[0]=='p' and nm(b[1]) and b[2]==x: k='p f x'
            elif nm(b[0]) and b[1]==x and b[0]!=x and not nm(b[2]) : k='f x'
            elif nm(b[0]) and nm(b[1]) and b[2]==x and b[0]!=x and b[1]!=x: k='f a x'
            if k: C[k]+=1; X[k].append((f.split('/')[-1],' '.join(T[max(0,i-3):i+9])))
        if T[i]=='fun' and nm(T[i+1]) and T[i+2]=='=>':
            C['fun']+=1
print(C)
for k in X:
    print('==',k)
    for a in X[k][:14]: print('  ',a)
