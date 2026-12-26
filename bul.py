import collections, os, re, sys
import golf
D='best'; C=collections.Counter(); single=0; multi=0; W=collections.Counter()
for f in golf.files():
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read()
    L=t.split('\n')
    for i,l in enumerate(L):
        s=l.lstrip()
        if s.startswith('· '):
            c=len(l)-len(s)+2; j=i+1; n=1
            while j<len(L) and L[j].strip() and len(L[j])-len(L[j].lstrip())>=c:
                n+= len(L[j])-len(L[j].lstrip())==c; j+=1
            if n==1: single+=1
            else: multi+=1
    for x in golf.ltoks(t): W[x[3]]+=1
print('bullets one step',single,'more steps',multi)
for w in ['·','exact','refine','apply','have','let','obtain','intro','rintro','rw','simp','by','show',':=',':','rcases','cases','constructor','use','at','(',')','[',']',',','⟨','⟩','<|','|>.','=>','fun','ν','μ','J','F','this','<;>',';','calc','suffices','from','change','convert','linarith','norm_num','positivity','grind','simpa','using','theorem','lemma','only','ring','omega','by_cases','with','nlinarith','aesop','unfold','ext','funext','congr','gcongr','classical','all_goals','any_goals','·','case','next','if','then','else','=','≤','<','*','+','-','/','^','↑','∈','∀','∃','→','∧','¬','.','::',':)','variable','end','section','namespace','structure','def','instance','abbrev','where','@[simp]','simp_all','left','right','rfl','infer_instance','exacts','field_simp','push_cast','exact_mod_cast','mod_cast','assumption','trans','symm','congr!','convert!','rwa','subst','contrapose!','by_contra!','by_contra','push_neg','choose','specialize','replace','set','generalize','induction','match','decide','tauto','filter_upwards','simp_rw','erw','nth_rw','dsimp','erewrite','rewrite','repeat','iterate']: 
    if W[w]: print(w,W[w],end='  ')
print(); print(sum(W.values()), W.most_common(150))
