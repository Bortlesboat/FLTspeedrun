"""tinfo.py OUT DIR FILES..: what inlining needs to know about every theorem of a file (its parameters, statement and
proof as text, the names in the proof), written to OUT/<file>.json"""
import json, os, re, sys, time
from concurrent.futures import ThreadPoolExecutor
import golf
from model import root


def find(t, kinds, out=None):
    out = [] if out is None else out
    if isinstance(t, list) and t:
        if t[0] in kinds: out.append(t); return out
        for x in t[3:]: find(x, kinds, out)
    return out


C = 'Lean.Parser.Command.'


def nbinders(sg):
    """number of variables that the header itself declares"""
    n = 0
    for x in sg[3:]:
        if not isinstance(x, list) or not x: continue
        if x[0] == 'Lean.Parser.Term.typeSpec': continue
        for y in (x[3:] if x[0] == 'null' else [x]):
            if y[0] in ('ident', 'Lean.Parser.Term.hole', 'Lean.Parser.Term.instBinder'): n += 1
            elif y[0] in ('Lean.Parser.Term.explicitBinder', 'Lean.Parser.Term.implicitBinder', 'Lean.Parser.Term.strictImplicitBinder'):
                kids = [z for z in y[3:] if isinstance(z, list) and z and z[0] == 'null']; n += len([z for z in kids[0][3:] if z[0] in ('ident', 'Lean.Parser.Term.hole')])
            else: return None
    return n


def one(w, c, ctx):
    r = w.ask({'op': 'base', 'i': c['i'], 'text': c['text']}).result(900)
    w.send({'op': 'forget', 'i': c['i']})
    if not r.get('ok'): return None
    raw = c['text'].encode('utf-8'); cut = lambda a, b: raw[a:b].decode('utf-8')
    sg = find(r['tree'], {C + 'declSig'}); v = find(r['tree'], {C + 'declValSimple'}); idn = find(r['tree'], {C + 'declId'})
    if len(sg) != 1 or len(v) != 1 or len(idn) != 1: return None
    ts = [x for x in sg[0][3:] if isinstance(x, list) and x and x[0] == 'Lean.Parser.Term.typeSpec']
    tm = [x for x in v[0][3:] if isinstance(x, list) and x and x[0] != '']
    if len(ts) != 1 or not tm: return None
    if len(tm) > 1 and any(cut(x[1], x[2]).strip() for x in tm[1:]): return None        # where, termination_by
    sa = ts[0][1]; S = cut(sa, ts[0][2]); assert S.startswith(':'); k = len(S) - len(S[1:].lstrip()); sa += len(S[:k].encode('utf-8')); S = S[k:]
    pa, pb = tm[0][1], tm[0][2]
    s = w.ask({'op': 'sig', 'i': c['i']}).result(300)
    names = set(c['proofs']); sig = [z for z in s.get('sigs', []) if z['name'] in names]
    if len(sig) != 1: return None
    ids = []
    for x in r['idents']:
        if pa <= x[0] and x[1] <= pb: ids.append([len(cut(pa, x[0])), len(cut(pa, x[1])), x[2], x[5]])
    head = cut(0, idn[0][1]); nb = nbinders(sg[0]); inc = [len(z['inc']) for z in ctx.get(c['i'], []) if z['name'] == sig[0]['name']]
    if nb is None or not inc: return None
    return {'i': c['i'], 'name': sig[0]['name'], 'cost': golf.count(c['text']), 'head': head, 'params': [[a[0], a[1], a[3]] for a in sig[0]['args'][:-1]] if sig[0]['args'] else None,
            'nh': inc[0] + nb, 'S': S, 'P': cut(pa, pb), 'by': tm[0][0] == 'Lean.Parser.Term.byTactic', 'pcol': len(cut(0, pa)) - (cut(0, pa).rfind('\n') + 1), 'ids': ids, 'ms': r['ms']}


if __name__ == '__main__':
    out, d = sys.argv[1], sys.argv[2]; os.makedirs(out, exist_ok=True)
    for rel in sys.argv[3:]:
        t0 = time.time(); q = os.path.join(d, rel.replace('/', '.')); src = q if os.path.exists(q) else os.path.join(golf.PROOF, rel)
        w = golf.Worker(rel, threads=4, path=os.path.abspath(src)); L = [c for c in w.cmds if c['proofs'] and not c['errs']]
        w.send({'op': 'ctx'}); ctx = {}
        while True:
            m = w.q.get(timeout=900)
            if m.get('op') == 'end': break
            if m.get('vars') is not None: ctx[m['i']] = m['consts']
        def go(c):
            try: return one(w, c, ctx)
            except Exception as e: return {'i': c['i'], 'fail': repr(e)[:200]}
        with ThreadPoolExecutor(4) as ex: R = [x for x in ex.map(go, L) if x]
        w.close(); ok = [x for x in R if 'fail' not in x]
        json.dump({'rel': rel, 'decls': ok}, open(os.path.join(out, rel.replace('/', '.') + '.json'), 'w', encoding='utf-8'), ensure_ascii=False)
        print(rel, 'theorems', len(L), 'read', len(ok), 'failed', [x for x in R if 'fail' in x][:2], round(time.time() - t0), 's', flush=True)
