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
    try: return one2(w, c, ctx, r) if r.get('ok') else None
    finally: w.send({'op': 'forget', 'i': c['i']})


def local_notations(cmds):
    """command number -> {atoms: body or None (with operands)} of the local notations in force there"""
    out = {}; st = [{}]
    for c in cmds:
        out[c['i']] = dict(st[-1]); ts = golf.ltoks(c['text']); s = [x[3] for x in ts]
        if not s: continue
        w = s[1] if s[0] == 'noncomputable' and len(s) > 1 else s[0]
        if w in ('section', 'namespace'): st.append(dict(st[-1]))
        elif w == 'end':
            if len(st) > 1: st.pop()
        elif w == 'local' and s[1] == 'notation':
            a = s.index('=>'); at = ' '.join(x.strip('"').strip() for x in s[:a] if x.startswith('"')); par = any(not x.startswith('"') and x not in ('local', 'notation', ':', 'max') and not x[0].isdigit() for x in s[2:a])
            st[-1][at] = None if par else c['text'][ts[a + 1][0]:]
    return out


def one2(w, c, ctx, r):
    raw = c['text'].encode('utf-8'); cut = lambda a, b: raw[a:b].decode('utf-8')
    sg = find(r['tree'], {C + 'declSig'}); v = find(r['tree'], {C + 'declValSimple'}); idn = find(r['tree'], {C + 'declId'})
    isdef = not sg; sg = sg or find(r['tree'], {C + 'optDeclSig'})
    if len(sg) != 1 or len(v) != 1 or len(idn) != 1: return None
    ts = [x for x in sg[0][3:] if isinstance(x, list) and x and x[0] == 'Lean.Parser.Term.typeSpec']
    if isdef: ts = [z for x in sg[0][3:] if isinstance(x, list) and x and x[0] == 'null' for z in x[3:] if isinstance(z, list) and z and z[0] == 'Lean.Parser.Term.typeSpec']
    tm = [x for x in v[0][3:] if isinstance(x, list) and x and x[0] != '']
    if len(ts) != 1 and not (isdef and not ts) or not tm: return None
    if len(tm) > 1 and any(cut(x[1], x[2]).strip() for x in tm[1:]): return None        # where, termination_by
    S = None
    if ts: sa = ts[0][1]; S = cut(sa, ts[0][2]); assert S.startswith(':'); k = len(S) - len(S[1:].lstrip()); S = S[k:]
    pa, pb = tm[0][1], tm[0][2]
    s = w.ask({'op': 'sig', 'i': c['i']}).result(300)
    h = w.ask({'op': 'hdr', 'i': c['i'], 'a': pa, 'b': pb, 'by': int(tm[0][0] == 'Lean.Parser.Term.byTactic')}).result(300)
    if not h.get('ok'): return {'i': c['i'], 'fail': 'hdr ' + str(h.get('why')) + ' ' + c['consts'][0]}
    names = set(c['proofs']); sig = [z for z in s.get('sigs', []) if z['name'] in names]
    if len(sig) != 1: return None
    ids = []
    for x in r['idents']:
        if pa <= x[0] and x[1] <= pb: ids.append([len(cut(pa, x[0])), len(cut(pa, x[1])), x[2], x[5]])
    head = cut(0, idn[0][1]); H = h['vars']; pn = [a[0] for a in sig[0]['args'][:-1]]
    if isdef:                                        # every section variable is in scope there; only those that are used are parameters
        base = lambda z: z.split('✝')[0]; keep = []; pk = [a[1] for a in sig[0]['args'][:-1]]
        for x in H:
            j = len(keep)
            if j < len(pn) and (x[1] == 3) == (pk[j] == 3) and (x[1] == 3 or base(x[0]) == base(pn[j])): keep.append(x)
        H = keep
    if len(H) > len(pn) or any(x[1] != 3 and x[0] != y for x, y in zip(H, pn)): return {'i': c['i'], 'fail': f"header {[x[0] for x in H]} {pn} {c['consts'][0]}"}
    return {'i': c['i'], 'name': sig[0]['name'], 'cost': golf.count(c['text']), 'head': head, 'def': isdef, 'params': [[a[0], a[1], a[3]] for a in sig[0]['args'][:-1]] if sig[0]['args'] else None,
            'nh': len(H), 'H': H, 'nota': c.get('nota', {}), 'S': S, 'P': cut(pa, pb), 'by': tm[0][0] == 'Lean.Parser.Term.byTactic', 'pcol': len(cut(0, pa)) - (cut(0, pa).rfind('\n') + 1), 'ids': ids, 'ms': r['ms']}


if __name__ == '__main__':
    out, d = sys.argv[1], sys.argv[2]; os.makedirs(out, exist_ok=True)
    for rel in sys.argv[3:]:
        t0 = time.time(); q = os.path.join(d, rel.replace('/', '.')); src = q if os.path.exists(q) else os.path.join(golf.PROOF, rel)
        w = golf.Worker(rel, threads=4, path=os.path.abspath(src)); L = [c for c in w.cmds if c['proofs'] and not c['errs']]
        ctx = {}; LN = local_notations(w.cmds)
        for c in w.cmds: c['nota'] = LN[c['i']]
        def go(c):
            try: return one(w, c, ctx)
            except Exception as e: return {'i': c['i'], 'fail': repr(e)[:200]}
        with ThreadPoolExecutor(4) as ex: R = [x for x in ex.map(go, L) if x]
        w.close(); ok = [x for x in R if 'fail' not in x]
        json.dump({'rel': rel, 'decls': ok}, open(os.path.join(out, rel.replace('/', '.') + '.json'), 'w', encoding='utf-8'), ensure_ascii=False)
        print(rel, 'theorems', len(L), 'read', len(ok), 'failed', [x for x in R if 'fail' in x][:2], round(time.time() - t0), 's', flush=True)
