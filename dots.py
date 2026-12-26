"""dots.py DIR: places `Ns.f x` where x is a local name: x.f would be one token less"""
import sys, os, collections, re
sys.path.insert(0,'.'); import golf, gd
ATOMS=set(l.split('\t')[0] for l in open('E:/oss/FLTspeedrun/judge/tokens/allowed_words.txt',encoding='utf8') if not l.startswith('#'))
D=sys.argv[1]; C=collections.Counter(); X=collections.defaultdict(list)
glob=set()
for f in golf.files():
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf8').read()
    T=[x[3] for x in golf.ltoks(t)]
    for i in range(len(T)-1):
        if T[i] in ('def','abbrev','theorem','lemma','structure','class','inductive'): glob.add(T[i+1].replace('_root_.',''))
print(len(glob))
def isloc(x):
    if not re.match(r"^[\w«][\w«»₁₂₃₄₀₅'.!?]*$",x) or x[0].isdigit() or x in ATOMS: return False
    r=x.split('.')[0]
    return not (r[0].isupper()) and r not in ('by','fun','rfl','congr','trans','symm','id')
for f in golf.files():
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf8').read()
    T=[x[3] for x in golf.ltoks(t)]
    for i in range(1,len(T)-1):
        a,b=T[i],T[i+1]
        if '.' in a and re.match(r"[A-Z]",a) and not a.startswith('By.') and isloc(b):
            C[a]+=1; X[a].append((f.split('/')[-1],' '.join(T[max(0,i-2):i+4])))
print(sum(C.values()))
for a,n in C.most_common(70): print(n,a.replace('OAI.NumberTheory','O'),'|',X[a][0][1],'|',X[a][len(X[a])//2][1])
