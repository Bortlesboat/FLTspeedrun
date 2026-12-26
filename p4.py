"""p4.py OUT FILES..: which statements of term proofs can be left out (theorem x : T := t  ->  def x := t)?"""
import json, os, re, sys, time, traceback
from concurrent.futures import ThreadPoolExecutor
import golf, model


def variant(x, r):
    t = x.text
    if r.get('kw') not in ('theorem', 'definition', 'abbrev') or not r.get('type') or not r.get('val'): return None
    v = t[r['val'][0]:r['val'][1]].strip()
    if not v.startswith(':='): v = ':= ' + v
    b = v[2:].strip()
    if re.match(r'by\b', b) or b.startswith('By.') or b.startswith('|') or b == 'rfl': return None
    head = t[:r['endb']]; ts = golf.ltoks(head); k = next((q for q in ts if q[3] in ('theorem', 'lemma')), None)
    if k: head = head[:k[0]] + 'def' + head[k[1]:]
    return head + ' ' + v


def run(rel, out):
    t0 = time.time(); w = golf.Worker(rel, threads=2); F = model.File(rel, w.raw, w.cmds); m = rel.replace('/', '.')[:-5]
    d = {r['i']: r for r in json.load(open(os.path.join(golf.TOOLS, 'p1', m + '.p1.json'), encoding='utf-8'))['decls']}
    c = []
    for x in F.cmds:
        if x.decl and x.i in d:
            v = variant(x, d[x.i])
            if v: c.append((x.i, v, golf.count(x.text) - golf.count(v)))
    t1 = time.time()
    def one(z):
        try: a = w.ask({'op': 'try', 'i': z[0], 'text': z[1], 'hb': 1600000}).result(timeout=600)
        except Exception as e: a = {'ok': False, 'err': [repr(e)]}
        s = 'same' if a['ok'] else 'changed' if 'old' in a else 'no'
        return {'i': z[0], 'st': s, 'save': z[2], 'text': z[1], 'err': '' if s != 'no' else str(a.get('err'))[:120], 'old': a.get('old'), 'new': a.get('new')}
    with ThreadPoolExecutor(3) as ex: res = list(ex.map(one, c))
    json.dump({'file': rel, 'res': res}, open(os.path.join(out, m + '.p4.json'), 'w'), ensure_ascii=False)
    f = lambda s: (sum(1 for r in res if r['st'] == s), sum(r['save'] for r in res if r['st'] == s))
    print(f"{rel} tried {len(res)} same {f('same')} changed {f('changed')} no {f('no')} load {t1-t0:.0f}s work {time.time()-t1:.0f}s", flush=True)
    w.close()


if __name__ == '__main__':
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for rel in sys.argv[2:]:
        try: run(rel, out)
        except Exception: print(rel, 'FAILED', traceback.format_exc()[-600:], flush=True)
