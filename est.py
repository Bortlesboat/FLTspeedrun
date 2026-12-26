import sim, os, collections, golf, sys
from binders_lib import groups, DECL
import re
def main_const(ts,x):
    h=sim.head(ts)
    nm=ts[h+1][3] if h is not None and h+1<len(ts) else ''
    nm=nm.replace('«','').replace('»','').replace('_root_.','')
    cs=x['consts']
    for c in cs:
        if c['name'].replace('«','').replace('»','')==nm: return c
    for c in cs:
        if c['name'].endswith('.'+nm): return c
    return cs[0] if cs else None
def header(ts):
    """binders written in the header: [(kind, name, type tokens)] in order"""
    i=sim.head(ts); out=[]; n=len(ts)
    if i is None: return out,0
    i+=1
    if i<n and re.match(r'[\w«]',ts[i][3]): i+=1
    a=i
    while i<n:
        g,j=groups(ts,i,n)
        for o,ns,ty,c in g:
            tt=ty.split()
            if o=='[':
                if len(tt)>2 and tt[1]==':': tt=tt[2:]
                out.append((3,'',tuple(tt)))
            else:
                for x in ns: out.append((sim.KIND[o],sim.root(x) or '_',tuple(tt)))
        i=j
        if i<n and re.match(r"^[\w«»₀-₉']+$",ts[i][3]) and ts[i][3] not in(':',':=','|','where'):
            out.append((0,sim.root(ts[i][3]) or '_',())); i+=1
        else: break
    return out,i
tot=collections.Counter()
for f in sorted(os.listdir('ctx')):
    F=sim.File('ctx/'+f); cur=collections.Counter()
    for c in F.cmds:
        ts=golf.ltoks(c['text']); s=[x[3] for x in ts]
        if not s: continue
        if s[0]=='variable':
            g,_=groups(ts,1,len(ts)); cur['V{}[]']+=1
            for o,ns,ty,cc in g: cur['V{}[]' if o in '{[⦃' else 'V()']+=cc
        elif s[0] in('section','end') : cur['sec']+=1
    G=collections.defaultdict(set); I=set(); uses=collections.Counter()
    for i,c,ts,scope,x in F.decls:
        if scope is None: continue
        m=main_const(ts,x)
        if m is None: continue
        inc=[scope[j] for j in m['inc']]
        hb,_=header(ts); g,_=groups(ts,_,len(ts))
        B=[]; byuid={}; byname={}
        for v in inc: B.append((v.kind,v.name,v.ty,[byuid.get(d) for d in v.deps],'v')); byuid[v.uid]=len(B)-1; byname[v.name or '#%d'%len(B)]=len(B)-1
        for k,n,ty in hb:
            sc={nm:idx for nm,idx in byname.items()}
            deps=[]
            for t in ty:
                r=sim.root(t)
                if r in sc and sc[r] not in deps: deps.append(sc[r])
            B.append((k,n,ty,deps,'h')); byname[n or '#%d'%len(B)]=len(B)-1
            if k in(1,2,3): cur['H{}[]']+=1+(0 if ty else 0)
        # attached instances
        att=collections.defaultdict(list); base=[]
        def tyk(b,ref):
            k,n,ty,deps,w=B[b]; names={B[d][1]:d for d in deps if d is not None}
            return ' '.join(('#'+ref(names[sim.root(t)])+t[len(sim.root(t)):] if sim.root(t) in names else t) for t in ty)
        def bs(b): return str(hash((min(B[b][0],1) if B[b][0]!=3 else 3,tyk(b,bs))))
        for b,(k,n,ty,deps,w) in enumerate(B):
            if k==3:
                for d in deps:
                    if d is not None: att[d].append(bs(b))
        memo={}
        def fs(b):
            if b not in memo: memo[b]=str(hash((B[b][0],B[b][1] if not B[b][2] else '',tyk(b,fs),tuple(sorted(att[b])))))
            return memo[b]
        for b,(k,n,ty,deps,w) in enumerate(B):
            if k==3: I.add((tyk(b,fs))); uses['inst']+=1
            elif k in(1,2): G[tyk(b,fs)].add(fs(b)); uses['impl']+=1
    def tc(t): return golf.count(re.sub(r'#-?\d+','x',t)) if t else 0
    new=1+sum(2+len(ns)+(1+tc(t) if t else 0) for t,ns in G.items())+sum(2+tc(t) for t in I)
    # header {} [] tokens now
    h=0
    for c in F.cmds:
        ts=golf.ltoks(c['text']); i=sim.head(ts)
        if i is None or not ts or ts[0][3]=='variable': continue
        i+=1
        if i<len(ts) and re.match(r'[\w«]',ts[i][3]): i+=1
        while i<len(ts):
            g,i=groups(ts,i,len(ts)); h+=sum(cc for o,ns,ty,cc in g if o in '{[⦃')
            if i<len(ts) and re.match(r"^[\w«»₀-₉']+$",ts[i][3]) and ts[i][3] not in(':',':=','|','where'): i+=1
            else: break
    cur['H{}[]']=h
    now=cur['V{}[]']+cur['H{}[]']
    print(f"{F.rel:75s} decls {len(F.decls):4d} now: V {cur['V{}[]']:5d} H {h:5d} sections {cur['sec']:4d} explicit V {cur['V()']:5d}  -> once {new:5d}  names {sum(len(x) for x in G.values()):4d} types {len(G):4d} inst {len(I):4d}")
    tot['now']+=now; tot['sec']+=cur['sec']; tot['new']+=new
print(dict(tot))
