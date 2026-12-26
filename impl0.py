import golf, os, collections, re, json, sys
from args import Scan, split
from inl import COMP, plain
D=sys.argv[1]; info={}
for f in os.listdir('tinfo2'):
    for x in json.load(open('tinfo2/'+f,encoding='utf-8'))['decls']: info[plain(x['name'])]=x
short=collections.defaultdict(set)
for n in info: short[n.split('.')[-1]].add(n)
uses=collections.defaultdict(list)
for f in golf.files():
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf8').read()
    sc=Scan(t); ts=sc.ts
    for j in range(sc.n):
        s=ts[j][3]
        cs=COMP.findall(s)
        if not cs: continue
        l=plain(cs[-1])
        if l not in short or len(short[l])!=1: continue
        n=next(iter(short[l]))
        if j and ts[j-1][3] in ('theorem','lemma'): continue
        # arguments: only plain application written after the name, up to number of explicit params
        E=[i for i,p in enumerate(info[n]['params'] or []) if p[1]==0]
        recv=len(cs)>1 and '.'.join(plain(z) for z in cs)!=n and not n.endswith('.'+'.'.join(plain(z) for z in cs))
        head=ts[j-1][3] if j else ''
        k=j+1; xs=[]
        while len(xs)<len(E):
            if k<sc.n and ts[k][3]=='F' : 
                break
            r=sc.arg(k)
            if r is None or r[1]: break
            xs.append(t[ts[k][0]:ts[r[0]-1][1]]); k=r[0]
        uses[n].append((f,j,recv,head,xs))
tot=collections.Counter(); one=collections.Counter()
BY=collections.Counter()
PO=collections.defaultdict(list)
for n,U in uses.items():
    pr=info[n]['params'] or []; E=[i for i,p in enumerate(pr) if p[1]==0]
    for f,j,recv,head,xs in U:
        EE=E
        if recv:
            pre=n.rsplit('.',1)[0].split('.')[-1]
            h=next((i for i in E if '.'+pre in ' .'+plain(pr[i][2]).split(' ')[0]),None)
            if h is not None: EE=[i for i in E if i!=h]
            else: EE=E[1:]
        for i,x in zip(EE,xs):
            PO[n,i].append(x)
def isprop(ty):
    return bool(re.search(r'[=≤<≥>∈≠∣∀∃∧∨¬⊆↔]|\bPrime\b|Continuous|Differentiable|Tendsto|Injective|Analytic|IsUnit|Monotone|Odd|Even',ty))
da=hy=0; dac=hyc=0; und=collections.Counter(); cl=collections.Counter()
G=[]
for (n,i),xs in PO.items():
    p=info[n]['params'][i]; pp=isprop(p[2]); c=sum(golf.count(x) for x in xs)
    if pp: hy+=len(xs); hyc+=c
    else: da+=len(xs); dac+=c
    u=sum(x=='_' for x in xs); und[pp]+=u
    b=collections.Counter(x for x in xs if x.startswith('By.'))
    if b:
        m,k=b.most_common(1)[0]; cl[pp]+=k
    G.append((c,len(xs),u,n,p[0],p[2][:60],i<info[n]['nh'],b.most_common(2),pp))
print('data args',da,dac,'hyp args',hy,hyc,'underscore',dict(und),'closers',dict(cl))
G.sort(reverse=True)
print('--- data params'); k=0
for g in G:
    if not g[8]: print(g); k+=1
    if k>=45: break
