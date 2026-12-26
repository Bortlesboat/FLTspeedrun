"""p1.py OUT JOBS FILES..: for every declaration, its header with all the binders written out, and which
types Lean can work out by itself."""
import sys, os, json, time, re, traceback
from concurrent.futures import ThreadPoolExecutor
import golf, model
from decl import Decl
from model import BR, root

P = "Lean.Parser."


def specials(t, c, out, fn=None):
    """identifiers that are names of arguments, fields or universes and not references"""
    k = t[0]
    if k in ('', 'ident'): return
    kids = [x for x in t[3:] if x]
    if k == P + 'Term.app':
        f = kids[0]; specials(f, c, out)
        for x in kids[1:]: specials(x, c, out, f)
        return
    if k == P + 'Term.namedArgument':
        for x in kids:
            if x[0] == 'ident': out.append([c(x[1]), c(x[2]), 'arg', [c(fn[1]), c(fn[2])] if fn else None]); break
        for x in kids:
            if x[0] != 'ident': specials(x, c, out)
        # the value may itself be a single name: ( x := y )
        ids = [x for x in kids if x[0] == 'ident']
        return
    if k == P + 'Term.structInstLVal' or k.endswith('structInstLVal'):
        for x in kids:
            if x[0] == 'ident': out.append([c(x[1]), c(x[2]), 'field', None])
        return
    if k in (P + 'Command.structExplicitBinder', P + 'Command.structImplicitBinder', P + 'Command.structSimpleBinder', P + 'Command.structInstBinder', P + 'Command.ctor'):
        for x in kids:
            if x[0] == 'ident': out.append([c(x[1]), c(x[2]), 'fname', None])
            elif x[0] == 'null' and x[3] and all(y[0] == 'ident' for y in x[3:] if y):
                for y in x[3:]: out.append([c(y[1]), c(y[2]), 'fname', None])
            else: specials(x, c, out)
        return
    if k.startswith(P + 'Level.') or k == P + 'Term.explicitUniv' and False:
        for x in kids:
            if x[0] == 'ident': out.append([c(x[1]), c(x[2]), 'level', None])
            else: specials(x, c, out)
        return
    if k == 'null' and fn is not None:
        for x in kids: specials(x, c, out, fn)
        return
    for x in kids: specials(x, c, out)


def main_const(name, consts):
    nm = name.replace('«', '').replace('»', '').replace('_root_.', '')
    for c in consts:
        if c['name'].replace('«', '').replace('»', '') == nm: return c
    for c in consts:
        if c['name'].replace('«', '').replace('»', '').endswith('.' + nm): return c
    return consts[0] if consts else None


ATOMS = {l.split()[0] for l in open(os.path.join(golf.ROOT, 'judge/tokens/allowed_atoms.txt'), encoding='utf-8') if l.strip() and not l.startswith('#')}


SYMBOLS = set('σφψζΛωΩπΓθ')           # written plain they are notation wherever the right namespace is open


def write_name(n):
    return '«' + n + '»' if n in ATOMS or n in SYMBOLS else n


def rename(text, ren):
    """replace the variables `ren` (old root -> new root) in a term or type"""
    out = []; last = 0
    for a, b, c, s in golf.ltoks(text):
        if s.startswith('.') or s in ATOMS: continue
        r = root(s)
        if r in ren:
            m = re.match(r"«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜ]*", s)
            out.append(text[last:a]); out.append(write_name(ren[r]) + s[m.end():]); last = b
    out.append(text[last:])
    return ''.join(out)


def same_args(old, new):
    """the same arguments and conclusion in another order (explicit ones in the same order)"""
    if not old or not new or len(old) != len(new): return False
    key = lambda x: ('' if x[1] == 3 or '✝' in x[0] else x[0], x[1], x[3])
    if sorted(map(key, old)) != sorted(map(key, new)): return False
    return [key(x) for x in old if x[1] == 0] == [key(x) for x in new if x[1] == 0]


def binder_text(b, typed):
    src, kind, ty, raw = b['n'], b['k'], b['ty'], b['raw']
    if raw: return raw
    if kind == 3: return '[' + (src + ' : ' if src else '') + ty + ']'
    return BR[kind][0] + src + (' : ' + ty if ty and typed else '') + BR[kind][1]


def prepare(F, x, tree, ctx):
    d = Decl(x.text, tree, x.start); r = {'i': x.i, 'ok': False, 'why': ''}
    if not d.ok: r['why'] = 'parse ' + d.why; return r, None
    sp = []; specials(tree, d.c, sp); r['sp'] = sp
    r['kw'] = d.kind; r['name'] = d.s(d.name) if d.name else ''; r['at'] = d.at
    r['type'] = d.type; r['val'] = d.val; r['vk'] = d.valkind; r['pre'] = [p[2] for p in d.prefix]
    endb = d.binders[-1].b if d.binders else d.at
    r['endb'] = endb
    c = ctx.get(x.i)
    if c is None or c['vars'] is None: r['why'] = 'no ctx'; return r, None
    m = main_const(r['name'], c['consts'])
    if m is None: r['why'] = 'no const'; return r, None
    r['args'] = m['args']; r['const'] = m['name']
    # an own binder with the name and type of a section variable is not that variable
    nh = sum(max(1, len(b.names)) for b in d.binders); hdn = {root(d.s(z)) for b in d.binders for z in b.names}
    ix = list(m['inc'])
    while ix and len(ix) + nh > len(m['args']) - 1:
        c1 = [j for j in ix if x.vars[j].name in hdn]
        if not c1: break
        ix.remove(c1[-1])
    m['inc'] = ix
    inc = [x.vars[j].uid for j in ix]; r['inc'] = inc
    if any(p[2].endswith('variable') or p[2].endswith('omit') or p[2].endswith('include') for p in d.prefix): r['why'] = 'prefix'; return r, None
    words = {t[3] for t in x.ts}
    pins = set()
    for at, u in x.nota:
        if at and at[0] in words: pins |= u
    prop = r['kw'] == 'theorem'
    if prop: pins |= x.inc
    r['npins'] = len(pins)
    kept = F.closure(pins, x.vars) if (pins or prop) else set()
    if not prop: kept &= set(inc)
    # explicit arguments stay in order: what comes before a kept one is kept as well
    ch = True
    while ch:
        ch = False
        ex = [u for u in inc if F.vars[u].kind == 0]
        lastk = max([q for q, u in enumerate(ex) if u in kept], default=-1)
        new = [u for u in ex[:lastk] if u not in kept]
        if new:
            k2 = F.closure(kept | set(new), x.vars)
            if not prop: k2 &= set(inc)
            if k2 != kept: kept = k2; ch = True
    r['kept'] = sorted(kept)
    B = []
    for j in m['inc']:
        u = x.vars[j].uid
        if u in kept: continue
        v = F.vars[u]; B.append({'n': v.src, 'k': v.kind, 'ty': v.ty, 'raw': '', 'o': 'v', 'u': u})
    hd = []
    for b in d.binders:
        if b.other: hd.append({'n': ' '.join(d.s(z) for z in b.names), 'k': b.kind, 'ty': '', 'raw': x.text[b.a:b.b], 'o': 'h'}); continue
        ty = d.s(b.ty) if b.ty else ''
        for z in (b.names or [None]): hd.append({'n': d.s(z) if z else '', 'k': b.kind, 'ty': ty, 'raw': '', 'o': 'h'})
    hn = {root(b['n']) for b in hd if b['n']}
    if len({root(b['n']) for b in hd if b['n'] and b['n'] != '_'}) < sum(1 for b in hd if b['n'] and b['n'] != '_'):
        r['why'] = 'double name'; r['b'] = B + hd; return r, None
    ren = {}
    for b in B:
        n0 = root(b['n']) if b['n'] else None
        if n0 in hn: ren[n0] = n0 + "₉"
    if ren:
        for b in B:
            b['ty'] = rename(b['ty'], ren)
            if b['n'] and root(b['n']) in ren: b['n'] = ren[root(b['n'])]
        r['ren'] = ren
    r['b'] = B + hd
    return r, d


def compose(r, d, typed):
    t = d.text
    hdr = ' '.join(binder_text(b, y) for b, y in zip(r['b'], typed))
    if r['kw'] == 'theorem' and d.val:
        return t[:r['at']] + ' ' + hdr + ' ' + t[r['endb']:d.val[0]].strip() + ' := sorry'
    return t[:r['at']] + ' ' + hdr + ' ' + t[r['endb']:].lstrip()


def accept(m):
    if not m['ok'] and 'old' in m and same_args(m['old'], m['new']): m['ok'] = True; m['perm'] = True
    return m


def work(w, r, d, stat):
    def ask(typed):
        stat['tries'] += 1
        return accept(w.ask({'op': 'try', 'i': r['i'], 'text': compose(r, d, typed), 'hb': 400000, 'sorry': 1}).result(timeout=300))
    n = len(r['b']); full = [True] * n
    m = ask(full)
    if not m['ok']:
        pos = {u: j for j, u in enumerate(r['inc'])}; nv = len(r['inc']); h = 0; ch = False
        ren = r.get('ren', {})
        for b in r['b']:
            if b['o'] == 'v': j = pos[b['u']]
            else: j = nv + h; h += 1
            if not b['ty'] and not b['raw'] and b['k'] != 3 and j < len(r['args']) - 1:
                b['ty'] = re.sub(r'Type (u_\d+|\([^()]*\))', 'Type*', rename(r['args'][j][3], ren if b['o'] == 'v' else {})); b['fp'] = 1; ch = True
        if ch: m = ask(full)
    if not m['ok']: r['why'] = 'expand: ' + str(m.get('err', ['?'])[0])[:400] + (' OLD ' + str(m['old'])[:600] + ' NEW ' + str(m['new'])[:600] if 'old' in m else ''); return
    r['ok'] = True; r['perm'] = bool(m.get('perm'))
    rest = r['b']; hdr = [b['ty'] + ' ' + b['raw'] for b in rest]
    stm = d.text[r['endb']:(d.val[0] if r['kw'] == 'theorem' and d.val else len(d.text))]
    cand = []
    allr = [set(model.roots(h)) for h in hdr]; sr = set(model.roots(stm))
    for q, b in enumerate(rest):
        if b['raw'] or not b['ty'] or b['k'] == 3: continue
        n0 = root(b['n'])
        if n0 in sr or any(n0 in allr[z] for z in range(n) if z != q): cand.append(q)
    def typed(drop): return [q not in drop for q in range(n)]
    ok = set()
    if cand:
        if ask(typed(set(cand)))['ok']: ok = set(cand)
        elif len(cand) > 1:
            fs = [(q, w.ask({'op': 'try', 'i': r['i'], 'text': compose(r, d, typed({q})), 'hb': 400000, 'sorry': 1})) for q in cand]
            stat['tries'] += len(fs)
            good = [q for q, f in fs if accept(f.result(timeout=300))['ok']]
            if good:
                if ask(typed(set(good)))['ok']: ok = set(good)
                else:
                    for q in reversed(good):
                        if ask(typed(ok | {q}))['ok']: ok.add(q)
    for q, b in enumerate(rest): b['t'] = 0 if (q in ok or not b['ty']) and b['k'] != 3 and not b['raw'] else 1


REDO = json.load(open(os.path.join(golf.TOOLS, 'redo.txt'))) if os.environ.get('REDO') else None


def run(rel, out):
    t0 = time.time(); w = golf.Worker(rel, threads=2)
    w.send({'op': 'ctx'}); ctx = {}
    while True:
        m = w.q.get(timeout=900)
        if m is None or m.get('op') == 'end': break
        ctx[m['i']] = m
    F = model.File(rel, w.raw, w.cmds)
    bad = F.check(ctx)
    trees = {}
    ds = [x for x in F.cmds if x.decl]
    old = None
    if REDO and rel in REDO:                    # only some declarations; the others keep their old result
        old = json.load(open(os.path.join(golf.TOOLS, 'p1', rel.replace('/', '.')[:-5] + '.p1.json'), encoding='utf-8'))['decls']
        ds = [x for x in ds if x.i in set(REDO[rel])]
    for x in ds: w.send({'op': 'tree', 'i': x.i})
    for x in ds:
        m = w.q.get(timeout=300); trees[m['i']] = m['tree']
    t1 = time.time(); stat = {'tries': 0}; res = []
    prep = []
    for x in ds:
        try: r, d = prepare(F, x, trees[x.i], ctx)
        except Exception as e:
            r, d = {'i': x.i, 'ok': False, 'why': 'py ' + repr(e) + traceback.format_exc()[-300:]}, None
        res.append(r)
        if d: prep.append((r, d))
    def one(p):
        try: work(w, p[0], p[1], stat)
        except Exception as e: p[0]['ok'] = False; p[0]['why'] = 'py ' + repr(e)
    with ThreadPoolExecutor(3) as ex: list(ex.map(one, prep))
    if old is not None:
        new = {r['i']: r for r in res}; res = [new.get(r['i'], r) for r in old]
    json.dump({'file': rel, 'decls': res}, open(os.path.join(out, rel.replace('/', '.')[:-5] + '.p1.json'), 'w'), ensure_ascii=False)
    n = len(res); k = sum(r['ok'] for r in res)
    dropped = sum(golf.count(b['ty']) + 1 for r in res if r['ok'] for b in r['b'] if b['ty'] and not b['t'])
    print(f"{rel} decls {n} ok {k} model-bad {len(bad)} tries {stat['tries']} dropped-type tokens {dropped} load {t1-t0:.0f}s work {time.time()-t1:.0f}s", flush=True)
    why = {}
    for r in res:
        if not r['ok']: z = re.sub(r'\d+', '#', r['why'])[:90]; why[z] = why.get(z, 0) + 1
    for z, c in sorted(why.items(), key=lambda q: -q[1])[:5]: print('    ', c, z, flush=True)
    w.close()


if __name__ == '__main__':
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for rel in sys.argv[2:]:
        try: run(rel, out)
        except Exception: print(rel, 'FAILED', traceback.format_exc()[-600:], flush=True)
