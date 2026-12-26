import golf, collections
CMD={'theorem','lemma','def','abbrev','instance','structure','class','inductive','variable','section','end','namespace','attribute','notation','export','open','example','noncomputable','local','omit','include','set_option','mutual','import','alias','universe','syntax','macro','infix','infixl','infixr','prefix','postfix','private','protected','@[','deriving','unseal','irreducible_def'}
fr=golf.frozen(); tot=collections.Counter(); rep=collections.Counter(); n=collections.Counter()
import re
for f in golf.files():
    if f in fr: continue
    t=open(golf.PROOF+'/'+f,encoding='utf-8').read()
    ts=golf.toks(t)
    # a command starts at a token at column 0 (the file indents bodies)
    starts=[i for i,x in enumerate(ts) if (x[0]==0 or t[x[0]-1]=='\n') and x[3] in CMD]
    for a,b in zip(starts,starts[1:]+[len(ts)]):
        k=ts[a][3]; c=sum(x[2] for x in ts[a:b]); tot[k]+=c; n[k]+=1
        if k=='variable': rep[' '.join(x[3] for x in ts[a:b])]+=1
print(sum(tot.values()))
for k,c in tot.most_common(): print(k,n[k],c)
print(rep.most_common(30))
