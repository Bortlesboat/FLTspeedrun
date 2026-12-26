"""How many tokens go into binders (in `variable` lines and in the headers of declarations), and what would
be left if every distinct binder of a file were written once."""
import golf, collections, re, sys
DECL={'theorem','lemma','def','abbrev','instance','structure','class','inductive'}
CMD=DECL|{'variable','section','end','namespace','attribute','notation','export','open','example','noncomputable','local','omit','include','set_option','mutual','@[','alias','universe','import','syntax','macro','infix','infixl','infixr','prefix','postfix','private','protected','scoped','deriving','rate_hi'}
fr=golf.frozen(); T=collections.Counter(); rows=[]
def groups(ts,i,n):
    """binder groups from token i on: [(bracket, names, type string, cost)], and the index after them"""
    out=[]
    while i<n and ts[i][3] in ('(','{','[','⦃'):
        o=ts[i][3]; d=0; j=i
        while j<n:
            s=ts[j][3]
            if s in golf.OPEN: d+=1
            elif s in golf.CLOSE:
                d-=1
                if d==0: break
            j+=1
        inner=[x[3] for x in ts[i+1:j]]; c=sum(x[2] for x in ts[i:j+1])
        if o=='[': out.append((o,(),' '.join(inner),c))
        else:
            k=inner.index(':') if ':' in inner else len(inner)
            out.append((o,tuple(inner[:k]),' '.join(inner[k+1:]),c))
        i=j+1
    return out,i
for f in golf.files():
    if f in fr: continue
    t=open(golf.PROOF+'/'+f,encoding='utf-8').read(); ts=golf.toks(t); n=len(ts)
    starts=[i for i,x in enumerate(ts) if (x[0]==0 or t[x[0]-1]=='\n') and x[3] in CMD]
    V=collections.Counter(); H=collections.Counter(); vc=hc=0
    for a,b in zip(starts,starts[1:]+[n]):
        k=ts[a][3]; i=a
        if k=='variable':
            g,_=groups(ts,a+1,b); vc+=1+sum(x[3] for x in g)
            for x in g:
                for nm in (x[1] or ('',)): V[(x[0],nm,x[2])]+=1
            continue
        while i<b and ts[i][3] not in DECL: i+=1
        if i>=b: continue
        i+=1
        if i<b and re.match(r'[\w«]',ts[i][3]): i+=1
        # binders, also bare names
        while i<b:
            g,i=groups(ts,i,b)
            for x in g:
                hc+=x[3]
                for nm in (x[1] or ('',)): H[(x[0],nm,x[2])]+=1
            if i<b and re.match(r'^[\w«»₀-₉\']+$',ts[i][3]) and ts[i][3] not in (':',':=','|','where'): hc+=1; i+=1
            else: break
    # once each: group by bracket and type
    A=V+H; bt=collections.defaultdict(set)
    for (o,nm,ty) in A: bt[(o,ty)].add(nm)
    once=sum(2+(0 if o=='[' else len(ns)+(1 if ty else 0))+golf.count(ty) for (o,ty),ns in bt.items())
    T['variable']+=vc; T['header']+=hc; T['once']+=once; rows.append((vc+hc-once,vc,hc,once,f))
print(dict(T))
for r in sorted(rows,reverse=True)[:25]: print(r)
