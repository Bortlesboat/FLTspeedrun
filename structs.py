"""structure-level counts: neighbouring variable commands, sections with one declaration, variables used once"""
import collections, os, re, sys
import golf, cut
D=sys.argv[1]; C=collections.Counter(); ex=collections.defaultdict(list)
DEC={'theorem','lemma','def','abbrev','instance','structure','class','inductive','opaque'}
def kind(s):
    for x in s[:12]:
        if x in DEC or x in('variable','section','end','namespace','open','include','omit','local','notation','attribute','set_option','export','universe','import','alias'): return x
    return s[0]
for f in golf.files():
    if f in golf.frozen(): continue
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read()
    cm=[(a,b,[x[3] for x in golf.ltoks(t[a:b])]) for a,b,_ in cut.commands(t)]
    ks=[kind(s) for _,_,s in cm]; line=lambda a:t.count('\n',0,a)+1
    for i in range(len(cm)-1):
        if ks[i]==ks[i+1]=='variable': C['two variable commands in a row']+=1; ex['v2'].append(f'{f}:{line(cm[i][0])}')
        if ks[i]==ks[i+1]=='open' and cm[i][2][-1]!='in': C['two open in a row']+=1
        if ks[i]==ks[i+1]=='include': C['two include in a row']+=1
        if ks[i]=='end' and ks[i+1]=='end': C['end end']+=1
        if ks[i]=='end' and ks[i+1]=='section': C['end section']+=1
    st=[]
    for i,k in enumerate(ks):
        if k in('section','namespace'): st.append(i)
        elif k=='end' and st:
            j=st.pop(); inner=ks[j+1:i]; n=sum(x in DEC for x in inner); oth=[x for x in inner if x not in DEC and x!='variable']
            if ks[j]=='section':
                C['sections']+=1
                if n==1: C['one declaration, others '+' '.join(sorted(set(oth)))]+=1; ex['one '+' '.join(sorted(set(oth)))].append(f'{f}:{line(cm[j][0])}')
                elif n==0: C['no declaration']+=1; ex['none'].append(f'{f}:{line(cm[j][0])}')
                elif n==2: C['two declarations, others '+' '.join(sorted(set(oth)))]+=1
    # last end of the file
    if ks and ks[-1]=='end': C['file ends with end']+=1; ex['endfile'].append(f)
for k,v in C.most_common(70): print(v,k)
for k in ('v2','one ','one include','none','endfile'): print(k,ex[k][:8])
