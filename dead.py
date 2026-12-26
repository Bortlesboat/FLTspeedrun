import json,collections,golf,re,os,sys
sys.stdout.reconfigure(encoding='utf-8')
D=[json.loads(l) for l in open('dead.jsonl',encoding='utf-8') if l.startswith('{')]
names={f[:-5].replace('/','.'):f for f in golf.files()}; fr={f[:-5].replace('/','.') for f in golf.frozen()}
own={}; cost={}; txt={}
for f in golf.files():
    m=f[:-5].replace('/','.'); p='ctx/'+m+'.ctx.json'
    if not os.path.exists(p): continue
    raw=open(golf.PROOF+'/'+f,'rb').read().replace(b'\r\n',b'\n')
    for c in json.load(open(p,encoding='utf-8'))['cmds']:
        t=raw[c['start']:c['stop']].decode(); k=(m,c['i']); txt[k]=t; cost[k]=golf.count(t)
        for n in c['consts']: own[(m,n['name'] if isinstance(n,dict) else n)]=k
R={(d['m'],d['n']):d for d in D}; live=set()
for (m,n),k in own.items():
    d=R.get((m,n))
    if d and d['r']: live.add(k)
dead=[k for k in set(own.values()) if k not in live]
if __name__=='__main__':
    print('commands with constants',len(set(own.values())),'not reached',len(dead),'tokens',sum(cost[k] for k in dead)); K=collections.Counter()
    for k in dead:
        t=txt[k]; w='attr' if t.startswith('@[') else re.match(r'\S+',t)[0]; K[w]+=1; K[w+' tokens']+=cost[k]
    print(K)
    for k in sorted(dead,key=lambda k:-cost[k])[:30]: print(cost[k],k[0][-34:],k[1],txt[k][:130].replace('\n',' '))
