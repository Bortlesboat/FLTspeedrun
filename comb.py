"""how many places could be written with a shorter sign of the notation table"""
import collections, os, sys
import golf
from args import Scan, closed
D=sys.argv[1]; C=collections.Counter(); ex=collections.defaultdict(list)
def note(k,ts,a,b):
    C[k]+=1
    if len(ex[k])<5: ex[k].append(' '.join(x[3] for x in ts[max(0,a-3):b+3]))
for f in golf.files():
    if f in golf.frozen() or f=='FLT/Terms.lean': continue
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read(); sc=Scan(t); ts=sc.ts; n=sc.n
    s=[x[3] for x in ts]
    for i in range(n):
        if s[i]=='(' and i in sc.op:
            e=sc.op[i]; inn=s[i+1:e]; prev=s[i-1] if i else ''
            # content: head + closed args
            if len(inn)>=2 and (inn[0][0].isalpha() or inn[0][0] in '«.') and inn[0] not in ('fun','by','show','have','let','if','J','F','G','W','V','X','P','K','k','mk','receipt','names','Q','E','R','T','M','B','C','L','S','w','p','u','Z','OVal','eK','Res','cap','tail','Local','fee','calc','match','suffices'):
                r=sc.split(i+1) if False else None
                j=i+2; k=0; ok=True
                while j<e:
                    z=sc.arg(j)
                    if z is None or z[1] or z[0]>e: ok=False; break
                    j=z[0]; k+=1
                if ok and 1<=k<=3: note(('app',k,'dot' if e+1<n and s[e+1].startswith('.') and len(s[e+1])>1 and ts[e+1][0]==ts[e][1] else 'plain', 'binder' if ':' in inn else ''),ts,i,e+1)
            if len(inn)==3 and inn[1] in ('+','*','-','/'): note(('op',inn[1]),ts,i,e+1)
        if i+2<n and s[i]=='0' and s[i+1] in ('<','≤') and s[i-1] not in ('^','*','+','-','/'): note(('0',s[i+1]),ts,i,i+3)
        if i+2<n and s[i+1]=='^' and s[i+2]=='2' : note(('^2',),ts,i,i+3)
        if i+2<n and s[i]=='2' and s[i+1]=='*' : note(('2*',),ts,i,i+3)
        if i+2<n and s[i]=='2' and s[i+1]=='^' : note(('2^',),ts,i,i+3)
        if i+2<n and s[i+1]=='/' and s[i+2]=='2' : note(('/2',),ts,i,i+3)
        if i+2<n and s[i+1]=='+' and s[i+2]=='1' : note(('+1',),ts,i,i+3)
        if i+2<n and s[i+1]=='-' and s[i+2]=='1' : note(('-1',),ts,i,i+3)
        if i+2<n and s[i]=='1' and s[i+1]=='-' : note(('1-',),ts,i,i+3)
        if i+2<n and s[i]=='1' and s[i+1]=='/' : note(('1/',),ts,i,i+3)
        if i+2<n and s[i+1] in ('=','≠','≤') and s[i+2] in ('0','1'): note((s[i+1],s[i+2]),ts,i,i+3)
        if i+2<n and s[i+1]=='_' and s[i+2]=='_' and s[i]!='_' and s[i] not in('fun','ν','μ','names','receipt','mk',',','intro','J','cap','F','G','W','L','V','X','w','Local'): note(('_ _',),ts,i,i+3)
        if s[i]=='-' and s[i+1]=='1' and i and s[i-1] in ('(',',','=','F','*','^','[','<|','≤','<'): note(('neg one',),ts,i,i+2)
        if s[i]=='⟨' and i in sc.op:
            inn=s[i+1:sc.op[i]]
            if inn[:2]==['_',',']: note(('⟨_,',),ts,i,sc.op[i]+1)
            if inn[-2:]==[',','J']: note((',J⟩',),ts,i,sc.op[i]+1)
            note(('anon',),ts,i,sc.op[i]+1)
        if s[i]=='<|' : note(('<|',),ts,i,i+1)
for k,v in C.most_common(): print(v,k); [print('       ',x[:130]) for x in ex[k][:4]]
