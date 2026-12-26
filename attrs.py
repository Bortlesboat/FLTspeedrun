import json, re, subprocess, sys
import golf
g=lambda *a: subprocess.run(['git',*a],cwd='E:/oss/flt-cmd',capture_output=True).stdout.decode('utf-8','replace')
def head(t):
    ts=[x[3] for x in golf.ltoks(t)]; k=next((i for i,s in enumerate(ts) if s in ('theorem','lemma','def','abbrev','instance','structure','class','inductive','alias','example','variable','notation','attribute')),None)
    return ts[:k+1] if k is not None else ts[:6]
n=0
for b in sys.argv[2].split():
    r='fork/lab-out-'+b
    for f in g('ls-tree','-r','--name-only',r,sys.argv[1]+'/new/').split('\n'):
        if not f.endswith('.part.json'): continue
        D=json.loads(g('show',r+':'+f))
        for k,v in D.items():
            if v and head(k)!=head(v[-1]): n+=1; print(b,f.split('/')[-1][:-10],' '.join(head(k)),'=>',' '.join(head(v[-1])), k.replace('\n',' ')[:80])
print(n)
