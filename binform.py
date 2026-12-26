import collections, binders_lib as B
C=collections.Counter(); N=collections.Counter()
for f,cmds in B.all_files():
    for k,groups,bare in cmds:
        w='V' if k=='variable' else 'H'
        C[w+' bare']+=bare; N[w+' bare']+=bare
        for o,ns,ty,c in groups:
            key=w+' '+({'[':'[inst]'}.get(o) or (o+('names' if not ty else 'names : T')+{'(':')','{':'}','⦃':'⦄'}[o]))
            if o=='(' and ty and ns and all(n[:1]=='h' for n in ns): key+=' hyp'
            C[key]+=c; N[key]+=1
for k,c in sorted(C.items()): print(f'{k:24s} groups {N[k]:6d} tokens {c:6d}')
