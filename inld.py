import subprocess,json,sys
sys.stdout.reconfigure(encoding='utf-8')
info={}
import os; TI = os.environ.get('TINFO', 'tinfo2')
for f in os.listdir(TI):
    for x in json.load(open(TI+'/'+f,encoding='utf-8'))['decls']: info[x['name']]=x
g=lambda *a: subprocess.run(['git',*a],cwd='E:/oss/flt-cmd',capture_output=True).stdout.decode('utf-8')
b,f=sys.argv[1:3]; k=0; lo=int(sys.argv[3]); hi=int(sys.argv[4])
for l in g('show',f'fork/lab-out{"" if b=="a" else "-"+b}:{sys.argv[5] if len(sys.argv)>5 else "inlt"}/{f}.jsonl').split('\n'):
    if not l: continue
    r=json.loads(l)
    if r['edit']: continue
    k+=1
    if not lo<=k<=hi: continue
    T=info[r['T']]
    print(f"#{k} {r['T']} in {r['U'][-40:]} forms {r['forms']} | params {[(p[0],p[1]) for p in T['params']]} nh {T['nh']}\n   S: {T['S'][:200]!r}\n   P: {T['P'][:200]!r}\n   SITE: {r['pre']!r}\n   ARGS {r['u'][2]}\n   ERR {r["err"][:200]!r}\n   OCC {r.get("occ")}\n   FIRST {[[z[0][:260],z[1],z[2][:170]] for z in r.get("first",[])[:5]]}")
