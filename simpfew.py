"""simpfew.py REF DIR: @[simp] lemmas with few users: cost, users by simp calls (lines), explicit mentions"""
import collections, json, os, re, subprocess, sys
import golf, cut
ref, d = sys.argv[1:3]; G = lambda *a: subprocess.run(['git', *a], cwd='E:/oss/flt-cmd', capture_output=True).stdout.decode('utf-8', 'replace')
used = collections.defaultdict(list)
for f in G('ls-tree', '-r', '--name-only', ref, 'st/').split('\n'):
    if f.endswith('.json'):
        x = json.loads(G('show', ref + ':' + f))
        for n, v in x['used'].items():
            for l in sorted(set(v)): used[re.sub(r'[«»]', '', n.replace('_root_.', '').lstrip('↓↑←- '))].append((os.path.basename(f)[:-5], l))
words = collections.Counter(); T = {}
for f in golf.files():
    q = d + '/' + f.replace('/', '.'); T[f] = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
    for a, b, c, s in golf.ltoks(T[f]):
        for z in s.replace('«', '').replace('»', '').split('.'): words[z] += 1
R = []; tot = 0
for f, t in T.items():
    for a, b, n in cut.commands(t):
        c = t[a:b]; m = re.search(r'@\[([^\]]*)\]', c[:c.find(':=')] if ':=' in c else c)
        if not m or not n or 'simp' not in [z.strip() for z in m[1].split(',')] or not re.search(r'\b(theorem|lemma)\b', c): continue
        u = used.get(n, []); k = words[n.split('.')[-1]] - 1; g = golf.count(c); R.append((g - 3 * len(u) - 3 * min(k, 9), g, len(u), k, f.split('/')[-1], n, u[:4], ' '.join(c.split())[:150]))
R.sort(key=lambda x: -x[0]); print(len(R), 'cost', sum(r[1] for r in R), 'positive', sum(1 for r in R if r[0] > 0), sum(r[0] for r in R if r[0] > 0), 'users', collections.Counter(min(r[2], 8) for r in R))
json.dump(R, open('simpfew.json', 'w', encoding='utf-8'), ensure_ascii=False)
for r in R[:45]: print(r[0], r[1], r[2], r[3], r[4], r[7])
