"""binder groups that several declarations of one scope repeat: what a shared `variable` could save"""
import collections, os, re, sys
import golf
D=sys.argv[1]
KW=['theorem','lemma','def','abbrev','instance','variable','section','end','namespace','open','attribute','local','notation','structure','inductive','set_option','universe','include','omit','class','import','export','opaque','alias','scoped']
OPN='([{⟨'; CLO=')]}⟩'
tot=collections.Counter(); ex=[]
for f in golf.files():
    if f in golf.frozen(): continue
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf-8').read()
    ts=golf.ltoks(t); lset=set([0]+[m.end() for m in re.finditer('\n',t)]); cm=[]
    for x in ts:
        if x[0] in lset and (x[3] in KW or x[3] in('@[','noncomputable','private','protected','mutual')) or not cm: cm.append([])
        cm[-1].append(x)
    # scopes: a run of commands; a scope id per section instance
    stack=[0]; sid=0; seq=[]   # (scope, index, groups)
    for i,z in enumerate(cm):
        s=[x[3] for x in z]; k=next((x for x in s if x in KW),s[0])
        if k=='section' or k=='namespace': sid+=1; stack.append(sid); continue
        if k=='end':
            if len(stack)>1: stack.pop()
            continue
        if k in('theorem','lemma','def','abbrev','instance','structure','class','inductive','variable'):
            d=0; cut=len(s); g=[]; st=None
            for j,x in enumerate(s):
                if x and x[0] in OPN:
                    if d==0: st=j
                    d+=1
                elif x and x[0] in CLO:
                    d-=1
                    if d==0 and st is not None: g.append((' '.join(s[st:j+1]),sum(y[2] for y in z[st:j+1])))
                elif d==0 and x in(':=','where',':','|') and j>1: cut=j; break
            seq.append((tuple(stack),i,k,g))
    # per scope: groups repeated in declarations
    occ=collections.defaultdict(list)
    for sc,i,k,g in seq:
        for txt,c in g:
            for depth in range(len(sc)): occ[(sc[:depth+1][-1],txt)].append((i,c,k))
    seen=set(); byscope=collections.defaultdict(set)
    # innermost scope that has all the occurrences; greedy by scope
    items=sorted(occ.items(),key=lambda z:len(z[1]))
    best={}
    for (sc,txt),l in occ.items():
        n=len(l)
        if n<2: continue
        c=l[0][1]; gain=n*c-c-1
        # neighbours: keep runs whose gaps are below 12 commands
        best.setdefault((txt,tuple(i for i,_,_ in l)),(gain,sc,n,c,[k for _,_,k in l]))
    done=collections.defaultdict(set)
    for (txt,ix),(gain,sc,n,c,ks) in sorted(best.items(),key=lambda z:-z[1][0]):
        if any(i in done[txt] for i in ix): continue
        done[txt]|=set(ix); kind={'{':'implicit','[':'instance','(':'explicit','⟨':'x'}[txt[0]]
        # split in runs
        tot[kind]+=gain; tot[kind+' groups']+=1; tot[kind+' occurrences']+=n; ex.append((gain,f,txt,n,ix[:6],ks[:6]))
print(tot)
ex.sort(reverse=True)
for x in ex[:60]: print(x)
