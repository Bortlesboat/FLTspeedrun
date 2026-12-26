"""reps.py DIR: terms that come back often enough in one section for a local notation to pay"""
import collections, os, sys
sys.stdout.reconfigure(encoding='utf-8')
import golf, cut
d=sys.argv[1]; ALL=[]; tot=0
HEAD={'theorem','lemma','def','variable','section','end','open','local','notation','attribute','set_option','instance','abbrev','structure','class','include','omit','namespace','export','example','inductive'}
STARTOK={'(','F','G','W','V','X','w','P','S','T','M','B','C','K','<|','=','≤','<','∈','↔','→','∧','∨',',',':=',':','+','*','-','/','⊔','⊓','R','names','cap','J','eK','Z','OVal','exact','apply','refine','from','⟨','▸','•','≠','∘','¬','k','Res','u','«','fee','mk','receipt','tail','Q','E','L','|','^','{','[','with','using','at'}
ENDOK={')',']','}','⟩',',',':=','=','≤','<','∧','∨','→','↔','|>.','<|','by','+','*','-','/','∈','⊔','⊓','with','at','from','▸','•','≠',';','=>','∘','then','else','have','exact','rw','simp','refine','apply','theorem','lemma','def','w','R','K','|','·','^',':','using','⁻¹'}
for f in golf.files():
    if f in golf.frozen(): continue
    q=d+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read()
    # scopes: split at section/end lines (innermost stretches between them)
    cs=cut.commands(t); 
    ts=golf.ltoks(t); s=[x[3] for x in ts]; n=len(s); m={}; st=[]
    for i,x in enumerate(s):
        if x in golf.OPEN: st.append(i)
        elif x in golf.CLOSE and st: j=st.pop(); m[j]=i
    C=collections.defaultdict(list)
    for L in range(3,22):
        last={}
        for i in range(n-L+1):
            if s[i] in golf.CLOSE: continue
            # balanced?
            k=i; ok=True
            while k<i+L:
                if s[k] in golf.OPEN:
                    if k not in m or m[k]>=i+L: ok=False; break
                    k=m[k]+1
                elif s[k] in golf.CLOSE: ok=False; break
                elif s[k] in (',',':=','by',':','|>.','=>') or s[k] in HEAD: ok=False; break
                else: k+=1
            if not ok: continue
            if s[i]=='(' and m[i]==i+L-1: pass
            elif (i and s[i-1] in STARTOK and (i+L>=n or s[i+L] in ENDOK)) and golf_name(s[i]) if False else False: pass
            else: continue
            g=tuple(s[i:i+L])
            if g in last and i<last[g]+L: continue
            last[g]=i; C[g].append(ts[i][0])
    for g,p in C.items():
        L=len(g); k=len(p); gain=k*(L-1)-(4+L-2)
        if gain>=6: ALL.append((gain,k,L,' '.join(g),f[-34:],(p[-1]-p[0])*100//max(1,len(t))))
ALL.sort(reverse=True); print(len(ALL),sum(a[0] for a in ALL))
for a in ALL[:60]: print(a)
