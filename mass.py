"""where the tokens are: by kind of command, header and body"""
import collections, os, re, sys
import golf
D=sys.argv[1]; C=collections.Counter(); N=collections.Counter(); binder=collections.Counter()
KW=['theorem','lemma','def','abbrev','instance','variable','section','end','namespace','open','attribute','local','notation','structure','inductive','set_option','universe','include','omit','class','import','export','opaque','alias','scoped']
OPN='([{⟨'; CLO=')]}⟩'
for f in golf.files():
    fr=f in golf.frozen()
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read()
    ts=golf.ltoks(t)
    if fr: C['frozen']+=len(ts); continue
    starts=[]; ls=[0]+[m.end() for m in re.finditer('\n',t)]; lset=set(ls)
    cur=None; cm=[]
    for x in ts:
        a,b,c,s=x
        if a in lset and (s in KW or s in('@[','noncomputable','private','protected','suppress_compilation','mutual')) or not cm: cm.append([])
        cm[-1].append(x)
    for z in cm:
        s=[x[3] for x in z]; k=next((x for x in s if x in KW),s[0]); n=sum(x[2] for x in z); N[k]+=1
        if k in('theorem','lemma','def','abbrev','instance'):
            d=0; cut=len(s)
            for i,x in enumerate(s):
                if x and x[0] in OPN: d+=1
                elif x and x[0] in CLO: d-=1
                elif d==0 and x in(':=','where','|') and i>1: cut=i; break
            h=sum(x[2] for x in z[:cut]); C[k+' header']+=h; C[k+' body']+=n-h
            # binders: tokens in top-level brackets before the ':' at depth 0
            d=0; e=cut
            for i,x in enumerate(s[:cut]):
                if x and x[0] in OPN: d+=1
                elif x and x[0] in CLO: d-=1
                elif d==0 and x==':' : e=i; break
            C[k+' header: binders']+=sum(x[2] for x in z[:e]); C[k+' header: type']+=sum(x[2] for x in z[e:cut])
            if k in('theorem','lemma') and cut<len(s): C[k+(' body: by' if s[cut+1:cut+2]==['by'] else ' body: term')]+=n-h; N[k+(' by' if s[cut+1:cut+2]==['by'] else ' term')]+=1
        else: C[k]+=n
for k,v in sorted(C.items(),key=lambda z:-z[1]): print(v,k,N.get(k,''))
print(dict(N)); print(sum(v for k,v in C.items() if 'header:' not in k and 'body:' not in k))
