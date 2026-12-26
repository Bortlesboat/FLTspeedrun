"""inlfail.py DIR: why places fail: the shortest typed form's error, counted by kind"""
import collections, json, os, re, sys
D = sys.argv[1]; C = collections.Counter(); ex = collections.defaultdict(list); n = ok = 0; nof = 0
for f in os.listdir(D):
    for l in open(D + '/' + f, encoding='utf-8'):
        r = json.loads(l); n += 1; ok += bool(r['edit'])
        if r['edit']: continue
        if not r['first']: nof += 1; C['no forms ' + (r['err'].strip().split('\n')[-1][:80] if r['err'] else '')] += 1; continue
        best = None
        for t, c, e in r['first']:
            m = re.search(r"\d+:\d+ (.*?)(\\n|$)", e); k = re.sub(r"`[^`]*`|«[^»]*»|\?m\.\d+|\d+", '..', m[1] if m else e)[:70]
            if '(show' in t[:6] or ' : ' in t: best = k; break
            best = best or k
        C[best] += 1; ex[best].append((r['T'], r['U'], f))
print(n, 'places', ok, 'worked'); 
for k, v in C.most_common(40): print(v, k, ex[k][:1])
