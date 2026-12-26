"""treedump.py OUT DIR FILE..: syntax trees and names of every command of the files -> OUT/<file>.json.gz"""
import gzip, json, os, sys, time
from concurrent.futures import ThreadPoolExecutor
import golf
out, d = sys.argv[1:3]; os.makedirs(out, exist_ok=True)
for rel in sys.argv[3:]:
    dot = rel.replace('/', '.'); src = os.path.join(d, dot) if os.path.exists(os.path.join(d, dot)) else os.path.join(golf.PROOF, rel); t0 = time.time()
    w = golf.Worker(rel, threads=4, path=os.path.abspath(src)); res = [None] * len(w.cmds); trees = {}
    print(rel, 'loaded', round(time.time() - t0), 's', len(w.cmds), 'errors', sum(1 for c in w.cmds if c['errs']), flush=True)
    def one(k):
        c = w.cmds[k]
        try: r = w.ask({'op': 'base', 'i': c['i'], 'text': c['text'], 'hb': 0}).result(timeout=900)
        except Exception as e: r = {'ok': False, 'err': str(e)}
        w.send({'op': 'forget', 'i': c['i']})
        res[k] = {'i': c['i'], 'start': c['start'], 'stop': c['stop'], 'text': c['text'], 'consts': c['consts'], 'ok': r.get('ok'), 'tree': r.get('tree'), 'idents': r.get('idents'), 'err': None if r.get('ok') else str(r.get('err'))[:200]}
    with ThreadPoolExecutor(4) as ex: list(ex.map(one, range(len(w.cmds))))
    json.dump(res, gzip.open(out + '/' + dot + '.json.gz', 'wt', encoding='utf-8'), ensure_ascii=False); bad = [r for r in res if not r['ok']]
    print(rel, 'done', round(time.time() - t0), 's', 'without tree', len(bad), [(r['i'], r['text'][:50], r['err'][:80]) for r in bad[:4]], flush=True); w.close()
