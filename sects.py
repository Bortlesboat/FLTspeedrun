"""what the sections of the text hold"""
import collections, os, re, sys
import golf
from args import Scan
D=sys.argv[1]; C=collections.Counter(); ex=collections.defaultdict(list)
CMD={'theorem','lemma','def','abbrev','instance','variable','section','end','namespace','open','attribute','local','notation','structure','inductive','set_option','universe','include','omit','noncomputable','mutual','class','scoped','@[','private','protected','import','alias','suppress_compilation'}
def cmds(t):
    """commands by their first word at column 0"""
    out=[]; 
    for m in re.finditer(r'^(?=\S)(?!/-|-/|--)([^\s(\[{:]+|@\[)',t,re.M): out.append((m.start(),m[1]))
    return out
tot=0; last=0
for f in golf.files():
    if f in golf.frozen(): continue
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read()
    cs=cmds(t); st=[]
    for k,(p,w) in enumerate(cs):
        e=cs[k+1][0] if k+1<len(cs) else len(t); body=t[p:e].strip()
        C['cmd '+w]+=1
        if w in('section','namespace') or body.startswith('noncomputable section'): st.append([w,body,k,collections.Counter()])
        elif w=='end':
            if st:
                s=st.pop(); tot+=1; key=(s[0],'named' if len(s[1].split())>1 else '', ' '.join(sorted(x for x in s[3] if x in('open','attribute','local','notation','set_option','include','omit','universe','instance'))),)
                C[key]+=1
                rest=[c for c in cs[k+1:] if c[1] not in('end','section')]
                if len(ex[key])<3: ex[key].append(f+':'+str(t.count('\n',0,cs[s[2]][0])+1)+' '+str(dict(s[3])))
        elif st: st[-1][3][w]+=1
    C['open at end']+=len(st)
for k,v in C.most_common(): print(v,k,ex.get(k,'') )
print(tot)
