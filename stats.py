"""How many tokens sit in simp / rw / grind argument lists, attribute commands, by-blocks ..."""
import golf, collections
fr=golf.frozen()
argc=collections.Counter(); names=collections.defaultdict(collections.Counter); perfile=collections.defaultdict(lambda: collections.defaultdict(collections.Counter))
heads={'simp','simpa','simp_all','rw','erw','grind','only','field_simp','norm_num','dsimp','simp_rw','unfold','push_cast','nlinarith','linarith','rwa','at'}
attr=0; attrs=collections.Counter(); lens=collections.Counter()
for f in golf.files():
    if f in fr: continue
    t=open(golf.PROOF+'/'+f,encoding='utf-8').read(); ts=golf.toks(t); s=[x[3] for x in ts]
    i=0
    while i<len(s):
        if s[i]=='attribute' or s[i]=='@[':
            j=i+1
            while s[j]!=']': j+=1
            attrs[' '.join(s[i:j+1])]+=1
        if s[i] in heads and i+1<len(s) and s[i+1]=='[':
            d=0;j=i+1;args=[[]]
            while j<len(s):
                x=s[j]
                if x in golf.OPEN: d+=1
                elif x in golf.CLOSE:
                    d-=1
                    if d==0: break
                if d==1 and x==',': args.append([])
                elif not(d==1 and x=='['): args[-1].append(x)
                j+=1
            h=s[i] if s[i]!='only' else s[i-1]+' only'
            lens[h]+=j-i
            argc[h]+=1
            for a in args:
                names[h][' '.join(a)]+=1; perfile[f][h][' '.join(a)]+=1
        i+=1
for h in argc: print(h,'calls',argc[h],'tokens in brackets',lens[h],'args',sum(names[h].values()), 'top',names[h].most_common(14))
print(attrs.most_common(40))
# what a file-local simp set could save at most: an argument used n times in simp calls of a file saves 2n-1
sv=0; rows=[]
for f,hs in perfile.items():
    c=collections.Counter()
    for h in ('simp','simpa','simp_all','simp only','simpa only','simp_all only'):
        if h in hs and 'only' not in h: c.update(hs[h])
    g=sum(2*n-1 for a,n in c.items() if n>=2 and ' ' not in a)
    sv+=max(0,g-5); rows.append((g-5,f,c.most_common(5)))
print('upper bound local simp sets',sv)
for r in sorted(rows,reverse=True)[:12]: print(r)
