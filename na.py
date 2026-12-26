"""na.py: named arguments whose function (a theorem of the project) no longer has a parameter of that name"""
import json, os, re, subprocess, sys
sys.stdout.reconfigure(encoding='utf-8')
P = {}
for f in os.listdir('tinfo'):
    for x in json.load(open('tinfo/' + f, encoding='utf-8'))['decls']: P.setdefault(x['name'].split('.')[-1], []).append((x['name'], {p[0].strip('«»') for p in x['params']}))
w = subprocess.run(['cygpath', '-w', '/tmp/na.txt'], capture_output=True, text=True).stdout.strip(); n = 0
for l in open(w, encoding='utf-8'):
    m = re.match(r'(\S+) (\d+) (\S+) <- (.*)', l)
    if not m: continue
    f, k, nm, fn = m.groups(); nm = nm.strip('«»')
    for t in fn.split()[:4]:
        c = P.get(t.split('.')[-1].strip('«»'))
        if c:
            n += 1
            if not any(nm in s for _, s in c): print(f, k, nm, '<-', fn[:60], c[0][0], sorted(c[0][1])[:14])
            break
print(n, 'checked')
