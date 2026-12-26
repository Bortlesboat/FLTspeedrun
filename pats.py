"""how many destructuring patterns are left in the text, by the word in front"""
import collections, os, sys
import golf
D='best'; C=collections.Counter(); K=collections.Counter(); ex=collections.defaultdict(list); tot=0; cho=0
for f in golf.files():
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read(); ts=[x[3] for x in golf.ltoks(t)]
    st=[]; m={}
    for i,s in enumerate(ts):
        if s in golf.OPEN: st.append(i)
        elif s in golf.CLOSE and st: m[st.pop()]=i
    for i,s in enumerate(ts):
        if '.choose' in s: cho+=1
        if s!='⟨': continue
        e=m.get(i); 
        if e is None: continue
        inner=ts[i+1:e]; pat=all(z in '⟨⟩,|_()' or z=='rfl' or (z[0].isalpha() or z[0] in '«ₓαβγδεζηθικλμνξοπρστυφχψωΓΔΘΛΞΠΣΦΨΩ') and '.' not in z or z in ('@','-',':') for z in inner)
        w=ts[i-1]; 
        # first bracket only
        nxt=ts[e+1] if e+1<len(ts) else ''
        if w in ('obtain','rintro','rcases','intro','with','let','have','fun','ν','μ','k','names','|') or (nxt==':=' and w in('obtain','let','have')):
            C[w]+=1; K[w]+=len(inner)+2; 
            if len(ex[w])<12: ex[w].append(' '.join(ts[i-1:e+4]))
print(C, sum(C.values())); print(K); print('choose tokens',cho)
for w in ex: print(w); [print('    ',x[:150]) for x in ex[w]]
