import re, subprocess, sys, collections, ast
g=lambda *a: subprocess.run(['git',*a],cwd='E:/oss/flt-cmd',capture_output=True).stdout.decode('utf-8','replace')
T=collections.Counter(); G=collections.Counter()
for b in sys.argv[1].split():
    for l in g('show',f'fork/lab-out-{b}:log').split('\n'):
        m=re.search(r'^\s+(\{.*\})\s*$',l)
        if m and "'local'" in l:
            for k,v in ast.literal_eval(m[1]).items(): T[k]+=v
        m=re.search(r' gain (\{.*?\}) undone',l)
        if m:
            for k,v in ast.literal_eval(m[1]).items(): G[k]+=v
for k in sorted(G,key=lambda z:-G[z]): print(k,'tokens',G[k],'places tried',T.get('try '+k),'worked',T.get('hit '+k))
print({k:v for k,v in T.items() if not k.startswith(('try','hit'))}, sum(G.values()))
