"""simplem.py DIR: the @[simp] lemmas of DIR -> simplem.json: name, file, cost, names in statement and proof, places that name it"""
import collections, json, os, re, sys
import golf, cut
d = sys.argv[1]; T = {}; IMP = {}; words = collections.defaultdict(list); R = []; order = golf.files()
from simplib import looks
for f in order:
    q = d + '/' + f.replace('/', '.'); T[f] = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
    IMP[f] = [x.replace('.', '/') + '.lean' for x in re.findall(r'^(?:public )?import (\S+)', T[f], re.M)]
    for a, b, c, s in golf.ltoks(T[f]):
        for z in re.sub(r'[«»]', '', s).split('.'): words[z].append((f, a, s))
def closure(f, seen):
    for g in IMP.get(f, []):
        if g in T and g not in seen: seen.add(g); closure(g, seen)
    return seen
CL = {f: sorted(closure(f, set())) for f in order}
for f in order:
    ns = []
    for a, b, n in cut.commands(T[f]):
        c = T[f][a:b]; w = [x[3] for x in golf.ltoks(c)]
        if w[0] == 'namespace': ns.append(w[1]); continue
        if w[0] == 'section' or w[:2] == ['noncomputable', 'section']: ns.append(None); continue
        if w[0] == 'end' and ns: ns.pop(); continue
        if '@[' not in w[:12] or not n: continue
        i = w.index('@['); j = w.index(']', i); at = w[i + 1:j]; k = next((k for k in range(j, min(len(w), j + 6)) if w[k] in ('theorem', 'lemma')), None)
        if 'simp' not in at or k is None: continue
        tok = w[k + 1]; full = tok.replace('_root_.', '') if tok.startswith('_root_.') else '.'.join([x for x in ns if x] + [tok])
        # names in the statement and the proof
        body = w[k + 2:]; e = body.index(':=') if ':=' in body else len(body)
        H = [x for x in dict.fromkeys(body[e:] + body[:e]) if looks(x) and ('.' in x) and not x.startswith('.') and not x.startswith('By.') and not x.endswith('.')]
        last = re.sub(r'[«»]', '', tok).split('.')[-1]
        men = [(g, s) for g, p, s in words[last] if not (g == f and a <= p < b)]
        R.append({'name': full, 'file': f, 'cost': golf.count(c), 'only': at == ['simp'], 'H': H[:9], 'men': len(men), 'last': last, 'text': ' '.join(c.split())[:300]})
json.dump({'L': R, 'closure': CL}, open('simplem.json', 'w', encoding='utf-8'), ensure_ascii=False)
print(len(R), 'cost', sum(r['cost'] for r in R), 'no mention', sum(1 for r in R if not r['men']), collections.Counter(min(9, len(r['H'])) for r in R))
