"""`have`/`let` steps by number of uses of the name up to the end of the block, and the tokens in their types"""
import collections, os, re, sys
import golf
from args import Scan
D='best'; N=collections.Counter(); G=collections.Counter(); ex=collections.defaultdict(list)
ALL=collections.Counter()
for f in golf.files():
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read(); sc=Scan(t); ts=sc.ts; n=sc.n
    col=lambda i: ts[i][0]-(t.rfind('\n',0,ts[i][0])+1)
    first=lambda i: t[t.rfind('\n',0,ts[i][0])+1:ts[i][0]].strip()==''
    up={}
    st=[]
    for i in range(n):
        if ts[i][3] in golf.OPEN: st.append(i)
        elif ts[i][3] in golf.CLOSE and st: st.pop()
        up[i]=st[-1] if st else -1
    for i in range(n-1):
        s=ts[i][3]
        if s not in ('have','let'): continue
        c=col(i)
        # header: name? (: type)? := or end of line
        j=i+1; nm=None
        if ts[j][3] not in (':',':=') :
            if not re.match(r"[^\W\d]|«",ts[j][3]) or ts[j][3] in ('mk','receipt'): ALL[s,'pattern']+=1; continue
            nm=ts[j][3]; j+=1
        nm=nm or 'this'
        # end of the step: next token at column <= c on a new line, or closing bracket / ; at the same level
        lev=up[i]; e=i+1
        while e<n and not (up[e]==lev and ts[e][3] in (';',) or ts[e][3] in golf.CLOSE and sc.op.get(lev)==e or ('\n' in t[ts[e-1][1]:ts[e][0]] and col(e)<=c)): e+=1
        # colon and :=
        k=j; colon=None; assign=None
        while k<e:
            if up[k]==lev:
                if ts[k][3]==':' and colon is None and assign is None: colon=k
                elif ts[k][3]==':=' and assign is None: assign=k; break
            k+=1
        # scope: until the block ends
        z=e; 
        while z<n and not (ts[z][3] in golf.CLOSE and sc.op.get(lev)==z or ('\n' in t[ts[z-1][1]:ts[z][0]] and col(z)<c)): z+=1
        use=0; m=e
        while m<z:
            r=ts[m][3]
            if nm=='this' and r in('have','let') and ts[m+1][3] in (':=',':'):      # new this: its own value still counts
                # count uses inside that step, then stop
                c2=col(m); y=m+1
                while y<z and not ('\n' in t[ts[y-1][1]:ts[y][0]] and col(y)<=c2 or ts[y][3]==';'): use+= ts[y][3]==nm or ts[y][3].startswith(nm+'.'); y+=1
                break
            use+= r==nm or r.startswith(nm+'.'); m+=1
        ty=(assign or e)-colon-1 if colon else 0; val=e-(assign+1 if assign else e)
        key=(s,'typed' if colon else 'plain','this' if nm=='this' else 'named','1' if use==1 else '0' if use==0 else '2' if use==2 else '3+')
        N[key]+=1; G[key]+=ty
        if len(ex[key])<3: ex[key].append(' '.join(t[ts[i][0]:ts[min(e+12,n-1)][1]].split())[:200])
for k in sorted(N): print(k,N[k],'type tokens',G[k]); [print('       ',x) for x in ex[k]]
print(ALL)
