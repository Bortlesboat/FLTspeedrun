"""inlshow.py DIR REGEX N: failing places whose first typed error matches"""
import json, os, re, sys
D, rx, N = sys.argv[1], sys.argv[2], int(sys.argv[3]); info = {}
for f in os.listdir('tinfo2'):
    for x in json.load(open('tinfo2/' + f, encoding='utf-8'))['decls']: info[x['name']] = x
k = 0
for f in sorted(os.listdir(D)):
    for l in open(D + '/' + f, encoding='utf-8'):
        r = json.loads(l)
        if r['edit'] or not r['first']: continue
        z = next((z for z in r['first'] if '(show' in z[0][:6] or 'show' == z[0][:4] or ' : ' in z[0]), r['first'][0])
        if not re.search(rx, z[2]): continue
        k += 1
        if k > N: sys.exit()
        T = info[r['T']]
        print(f"#{k} {r['T']} in {r['U'][-50:]} | {[(p[0],p[1]) for p in T['params']]} nh {T['nh']}\n  S: {T['S'][:240]!r}\n  P: {T['P'][:240]!r}\n  SITE: {r['pre']!r}\n  OCC {r['occ']}\n  TRY [{z[1]}] {z[0][:330]!r}\n  ERR {z[2][:260]}")
