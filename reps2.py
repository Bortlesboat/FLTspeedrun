"""reps2.py DIR: terms (also without brackets) that come back in one file; upper estimate for local notations"""
import collections, os, sys
sys.stdout.reconfigure(encoding='utf-8')
import golf, cut
d=sys.argv[1]
OPS={'=','≤','<','∈','↔','→','∧','∨',',',':=',':','+','*','-','/','⊔','⊓','<|','|>.','≠','∘','•','=>','R','K','▸','∣','≃','→+*','→+','⊆','∪','∩','×','|','with','using','at','from','by','·','<;>',';','>','≥','∉','::','++','≡','%','then','else','if','in','⁻¹','!'}
KW={'theorem','lemma','def','variable','section','end','open','local','notation','attribute','set_option','instance','abbrev','structure','class','include','omit','namespace','export','exact','apply','refine','have','rw','simp','intro','use','rcases','obtain','let','cases','induction','constructor','unfold','change','show','rwa','simpa','only','this','grind','linarith','ext','funext','congr','classical','choose','ring','positivity','omega','norm_num','field_simp','all_goals','gcongr','convert','subst','rfl','tauto','simp_all','nlinarith','decide','left','right','filter_upwards','erw','calc','fun','rintro','split','swap','specialize','exists','symm','trans','simp_rw','nth_rw','conv','push_cast','norm_cast','exact_mod_cast','aesop','case','next','extends','where','deriving','mutual','termination_by','decreasing_by','noncomputable','local'}
GL=collections.Counter(); ALL=[]
for f in golf.files():
    if f in golf.frozen(): continue
    q=d+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read()
    ts=golf.ltoks(t); s=[x[3] for x in ts]; n=len(s); m={}; st=[]
    for i,x in enumerate(s):
        if x in golf.OPEN: st.append(i)
        elif x in golf.CLOSE and st: j=st.pop(); m[j]=i
    C=collections.defaultdict(list)
    def stop(x): return x in OPS or x in KW or x in golf.CLOSE
    for i in range(n):
        # a term chunk starts after a delimiter; it goes on until an operator, keyword or closing bracket at this level; all its prefixes count
        if i and not (s[i-1] in OPS or s[i-1] in golf.OPEN or s[i-1] in KW or s[i-1] in ('F','J')) : continue
        if stop(s[i]): continue
        k=i; ends=[]
        while k<n and not stop(s[k]) and k-i<26:
            k=m[k]+1 if s[k] in golf.OPEN and k in m else k+1
            ends.append(k)
        for e in ends:
            L=e-i
            if L<2: continue
            par=i and e<n and s[i-1]=='(' and s[e]==')'
            C[tuple(s[i:e])].append((i,e,par))
        # whole bracket contents with operators
        if s[i-1] in ('(',':') if i else False:
            j=i; lvl=0
            while j<n and not (s[j] in golf.CLOSE):
                j=m[j]+1 if s[j] in golf.OPEN and j in m else j+1
                if j-i>30: break
            if j<n and j-i<=30 and s[j] in golf.CLOSE and not any(x in(',',':',':=','=>') for x in s[i:j]): C[tuple(s[i:j])].append((i,j,s[i-1]=='('))
    for g,p in C.items():
        p=sorted(set(p)); L=len(g); k=0; last=-1; sv=0
        for i,e,par in p:
            if i<last: continue
            last=e; k+=1; sv+=L-1+2*par
        gain=sv-(4+L)
        if gain>=5 and any(x[0].isalpha() or x[0] in '«ℝℕℤ' for x in g): ALL.append((gain,k,L,' '.join(g),f[-34:],(ts[p[-1][0]][0]-ts[p[0][0]][0])*100//max(1,len(t))))
ALL.sort(reverse=True)
# greedy: only count terms that do not contain or lie in one already taken (same file)
tak=[]; tot=0
for a in ALL:
    if any(b[4]==a[4] and (a[3] in b[3] or b[3] in a[3]) for b in tak): continue
    tak.append(a); tot+=a[0]
print(len(ALL),len(tak),tot)
for a in tak[:90]: print(a)
