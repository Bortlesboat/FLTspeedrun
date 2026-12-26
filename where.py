"""where do the tokens go: by kind of command and by part"""
import collections, os, sys, re
sys.stdout.reconfigure(encoding='utf-8')
import golf, cut
from model import DECL
d=sys.argv[1] if len(sys.argv)>1 else 'best'
K=collections.Counter(); N=collections.Counter(); H=collections.Counter(); TAC=collections.Counter()
for f in golf.files():
    if f in golf.frozen(): continue
    q=d+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read()
    for a,b,nm in cut.commands(t):
        ts=golf.ltoks(t[a:b]); c=golf.count(t[a:b])
        kw=next((x[3] for x in ts if x[3] in DECL or x[3] in('variable','open','section','end','namespace','attribute','notation','export','include','omit','set_option','instance','local','universe','import','noncomputable','deriving','alias','macro_rules','infixl','infixr','infix','scoped')),ts[0][3])
        K[kw]+=c; N[kw]+=1
        if kw in DECL or kw=='instance':
            st=0; i=0
            for i,x in enumerate(ts):
                if x[3] in golf.OPEN: st+=1
                elif x[3] in golf.CLOSE: st-=1
                elif x[3]==':=' and st==0: break
            else: i=len(ts)
            # colon of the statement
            st=0; j=0
            for j,x in enumerate(ts[:i]):
                if x[3] in golf.OPEN: st+=1
                elif x[3] in golf.CLOSE: st-=1
                elif x[3]==':' and st==0: break
            H['head binders']+=j; H['statement']+=max(0,i-j); 
            by=i+1<len(ts) and ts[i+1][3]=='by'; H['tactic proof' if by else 'term proof/value']+=len(ts)-i
print(sum(K.values())); print([(k,v,N[k]) for k,v in K.most_common(30)]); print(H)
