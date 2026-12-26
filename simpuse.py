"""simpuse.py REF DIR: @[simp] lemmas of DIR that no simp call used (trace of simptrace.py on bench ref) -> simpdead.json"""
import collections, json, os, re, subprocess, sys
import golf, cut
ref, d = sys.argv[1:3]; G = lambda *a: subprocess.run(['git', *a], cwd='E:/oss/flt-cmd', capture_output=True).stdout.decode('utf-8', 'replace')
used = collections.Counter(); err = 0
for f in G('ls-tree', '-r', '--name-only', ref, 'st/').split('\n'):
    if f.endswith('.json'):
        x = json.loads(G('show', ref + ':' + f)); err += x['err']
        for n, v in x['used'].items(): used[re.sub(r'[«»]', '', n.replace('_root_.', '').lstrip('↓↑←- '))] += len(v)
print('names used', len(used), 'errors', err); tot = collections.Counter(); dead = []; words = collections.Counter(); T = {}
for f in golf.files():
    q = d + '/' + f.replace('/', '.'); T[f] = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
for f, t in T.items():
    for a, b, c, s in golf.ltoks(t):
        for i, z in enumerate(s.replace('«', '').replace('»', '').split('.')): words[z] += 1
for f, t in T.items():
    ns = []
    for a, b, n in cut.commands(t):
        c = t[a:b]; w = c.split()[:2]
        if w and w[0] == 'namespace': ns.append(w[1])
        elif w and w[0] == 'section': ns.append(None)
        elif w and w[0] == 'end' and ns: ns.pop()
        m = re.search(r'@\[([^\]]*)\]', c[:c.find(':=')] if ':=' in c else c)
        if not m or not n or 'simp' not in [z.strip() for z in m[1].split(',')]: continue
        full = n if '_root_.' + n in c.replace('«', '').replace('»', '') else '.'.join([x for x in ns if x] + [n]); tot['simp'] += 1; u = used.get(full, 0) + used.get(full.replace('«', ''), 0)
        if u: tot['used'] += 1; continue
        k = words[n.split('.')[-1]] - 1; dead.append([f, n, golf.count(c), k]); tot['unused'] += 1; tot['cost of those without any mention'] += golf.count(c) if k == 0 else 0; tot['no mention'] += k == 0
json.dump(dead, open('simpdead.json', 'w', encoding='utf-8'), ensure_ascii=False); print(dict(tot))
for x in dead[:60]: print(x)
