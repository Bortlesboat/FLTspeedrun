import sys, os, re
sys.path.insert(0,'.'); import golf, cut
D=sys.argv[1]; N=int(sys.argv[2]); R=[]
for f in golf.files():
    q=D+'/'+f.replace('/','.'); t=open(q if os.path.exists(q) else golf.PROOF+'/'+f,encoding='utf8').read()
    for a,b,nm in cut.commands(t):
        c=t[a:b]; n=golf.count(c); R.append((n,f.split('/')[-1][:-5],' '.join(c.split())[:int(sys.argv[3])]))
R.sort(reverse=True); print(len(R), sum(r[0] for r in R))
for r in R[:N]: print(r[0],r[1],r[2].replace('OAI.NumberTheory.Transcendence.Tensor.Diagonal','OD').replace('_root_.',''))
