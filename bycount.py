"""Term-level `by` blocks made of a single tactic, by shape (from tokens; a block ends at a closing bracket,
a comma at its depth, or the next command)."""
import golf, collections, re
CMD={'theorem','lemma','def','abbrev','instance','structure','class','inductive','variable','section','end','namespace','attribute','notation','export','open','example','noncomputable','local','omit','include','set_option','mutual','@[','alias','universe'}
fr=golf.frozen(); shape=collections.Counter(); save=collections.Counter(); ex={}
tacs=collections.Counter()
def args(ts,i):
    # ts[i] is '['; returns (list of args as token lists, index after ']')
    d=0;out=[[]];j=i
    while j<len(ts):
        x=ts[j][3]
        if x in golf.OPEN: d+=1
        elif x in golf.CLOSE:
            d-=1
            if d==0: return out,j+1
        if d==1 and x==',': out.append([])
        elif not(d==1 and x=='[' and j==i): out[-1].append(x)
        j+=1
    return out,j
for f in golf.files():
    if f in fr: continue
    t=open(golf.PROOF+'/'+f,encoding='utf-8').read(); ts=golf.toks(t); n=len(ts)
    for i,x in enumerate(ts):
        if x[3]!='by': continue
        # the end of the block
        d=0;j=i+1;multi=False
        while j<n:
            s=ts[j][3]
            if s in golf.OPEN: d+=1
            elif s in golf.CLOSE:
                if d==0: break
                d-=1
            elif s==',' and d==0: break
            elif s in CMD and (ts[j][0]==0 or t[ts[j][0]-1]=='\n'): break
            if d==0 and j>i+1 and ('\n' in t[ts[j-1][1]:ts[j][0]] or s==';' or s=='<;>'): 
                multi=True
            j+=1
        body=ts[i+1:j]
        if not body or multi: 
            shape['multi']+=1; continue
        h=body[0][3]; k=1; key=h
        if k<len(body) and body[k][3]=='only': key+=' only'; k+=1
        if k<len(body) and body[k][3]=='[':
            a,k=args(ts,i+1+k); k-=i+1
            arr=''.join('←' if y and y[0]=='←' else '' for y in a[:1])
            simple=all(len(y)==1 or (len(y)==2 and y[0]=='←') for y in a)
            key+=f'[{len(a)}{"" if simple else "c"}]'
        if k<len(body) and body[k][3]=='using':
            rest=len(body)-k-1; key+=' using '+('1' if rest==1 else 'e'); k=len(body)
        elif k<len(body): key+=' …'
        shape[key]+=1; tacs[h]+=1
print(sum(shape.values()),'by-blocks'); print(tacs.most_common(40)); print('\n'.join(f'{c:5d} {k}' for k,c in shape.most_common(75)))
