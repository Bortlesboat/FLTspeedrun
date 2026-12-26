import subprocess,re,ast,collections,sys
g=lambda *a: subprocess.run(['git',*a],cwd='E:/oss/flt-cmd',capture_output=True).stdout.decode('utf-8','replace')
G=collections.Counter(); S=collections.Counter(); seen=set()
for b in 'b d e f h i j m n o q r s t u'.split():
    best={}
    HS=g('reflog','show','--format=%h',f'fork/lab-out-{b}').split()
    for h in HS[::max(1,len(HS)//14)]:
        l=g('show',h+':log')
        if 'gd2' not in g('ls-tree','--name-only',h).split(): continue
        for m in re.finditer(r'^(\S+\.lean) (\d+)/(\d+) commands (\d+) -> (\d+) \((-?\d+)\) (\d+)s (\{.*\})$',l,re.M):
            if 'pattern' in m[8]: continue
            k=m[1]; best.setdefault(k,(0,'')); 
            if int(m[4])>best[k][0]: best[k]=(int(m[4]),m[8],int(m[7]))
        for m in re.finditer(r"^\s+(\{'local'.*\})\s*$",l,re.M):
            if m[1] not in seen and "'try " not in m[1]:
                seen.add(m[1])
                for k,v in ast.literal_eval(m[1]).items(): S[k]+=v
    for k,v in best.items():
        if v[1]:
            for a,c in ast.literal_eval(v[1]).items(): G[a]+=c
for k,v in G.most_common(60): print(v,k)
print(sum(G.values())); print(dict(S))
