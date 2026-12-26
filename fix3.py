"""fix3.py OUT FILES..: plan the new variables of a file, compile the result, and go back to the old text
wherever Lean disagrees, until the file compiles and every constant has its old statement."""
import collections, json, os, re, sys, time, traceback
import golf, p2, p3, comp, named

ROUNDS = 16
STRICT = set(open(os.path.join(golf.TOOLS, 'strict.txt'), encoding='utf-8').read().split()) if os.path.exists(os.path.join(golf.TOOLS, 'strict.txt')) else set()
COMMON = {'mk', 'inj', 'ext', 'val', 'symm', 'trans', 'mp', 'mpr', 'le', 'lt', 'of', 'map', 'comp', 'add', 'mul', 'sum', 'left', 'right', 'refl', 'mono', 'cast', 'bound', 'pos', 'nonneg', 'zero', 'one', 'casesOn', 'rec', 'recOn', 'noConfusion', 'fst', 'snd', 'id', 'smul', 'sub', 'neg'}


def nonspace(text):
    """number of characters that are not white space before each position"""
    out = [0] * (len(text) + 1); k = 0
    for i, ch in enumerate(text):
        out[i] = k; k += not ch.isspace()
    out[len(text)] = k
    return out


def differs(m):
    o, n = m.get('old') or [], m.get('new') or []
    if m['op'] != 'changed': return ''
    sh = lambda l: ' '.join('(){}⦃⦄[]'[2 * k:2 * k + 2].join(['', '']) + str(a) for a, k, t in l[:-1] if k < 4)
    so = sorted((k, t) for a, k, t in o); sn = sorted((k, t) for a, k, t in n)
    return ' OLD ' + sh(o)[:200] + ' NEW ' + sh(n)[:200] + ' WHY ' + str(m.get('why'))


def run(rel, out, NAMED, AT):
    t0 = time.time(); level = collections.Counter(); st = {'mode': {}, 'nohoist': set(), 'keepsec': set(), 'frozen': set(), 'nonew': set(), 'full': set(), 'same': set()}
    best = None; hist = []
    for r in range(ROUNDS):
        F, d1 = p2.load(rel)
        P = p3.Plan3(F, d1, dict(mode=dict(st['mode']), nohoist=set(st['nohoist']), keepsec=set(st['keepsec']), frozen=set(st['frozen']), nonew=set(st['nonew']), full=set(st['full']), same=set(st['same']), named=named.named(rel), at=AT))
        P.run3(); t = P.text3(); a = golf.count(F.raw.decode('utf-8')); b = golf.count(t); w = comp.wrap(t)
        for again in range(4):
            msgs, sec = comp.compile(rel, w, os.path.join(out, 'work'))
            done = msgs[-1]
            if done['op'] == 'done': break
            time.sleep(30 + 40 * again)                 # most likely the memory was full
        lines = w.split('\n'); starts = [0]
        for l in lines: starts.append(starts[-1] + len(l) + 1)
        ns = nonspace(w); nt = nonspace(t); wh = sorted((nt[o], i) for o, i in P.where if i is not None)
        def cmdat(line, col):
            k = ns[min(starts[line - 1] + col, len(w))]; hit = None
            for o, i in wh:
                if o <= k: hit = i
                else: break
            return hit
        owner = {}
        for x in F.cmds:
            for c in x.info.get('consts', []): owner[c] = x.i
        bad = {}; vbad = {}; failing = set()
        for m in msgs:
            if m['op'] == 'error':
                i = cmdat(m['line'], m['col']); u = re.search(r"[Uu]nknown (?:identifier|constant|declaration|namespace)\s+[`'‘]([^`'’]+)", m['msg'])
                if u and u[1].split('.')[-1].strip('«»') in failing: continue
                if i is None: continue
                txt = '<' + lines[m['line'] - 1][max(0, m['col'] - 30):m['col'] + 40].strip() + '> ' + m['msg'][:200]
                if i < 0: vbad.setdefault(-i - 1, txt)
                else:
                    bad.setdefault(i, txt)
                    failing |= {c.split('.')[-1].strip('«»') for c in P.bycmd[i].info.get('consts', [])}
        soft = []
        for m in msgs:
            if m['op'] == 'changed' and m['name'] in owner and level[owner[m['name']]] >= 3 and m.get('old') and m.get('new') and [k for a_, k, t_ in m['old']] == [k for a_, k, t_ in m['new']] \
                    and str(m.get('why')).startswith(('concl', 'arg')): soft.append(m['name']); continue
            if m['op'] in ('missing', 'changed') and m['name'] in owner: bad.setdefault(owner[m['name']], m['op'] + ' ' + m['name'] + differs(m))
        for m in msgs:                                  # the order of arguments matters for the constants in strict.txt
            if m['op'] == 'order' and m['name'] in STRICT and m['name'] in owner: bad.setdefault(owner[m['name']], 'changed order ' + m['name'])
        hist.append((b, len(bad), len(vbad), round(sec)))
        print(f"{rel} round {r} tokens {a} -> {b} ({a-b}) errors {done.get('errors')} changed {done.get('changed')} bad {len(bad)} lines {len(vbad)} {sec:.0f}s {dict(P.log)}", flush=True)
        for i, m in list(vbad.items())[:3]: print('     line', i, m[:160].replace('\n', ' '), flush=True)
        for i, m in sorted(bad.items(), key=lambda z: (not z[1].startswith(('changed', 'missing')), z[0]))[:8]: print('    ', i, 'L' + str(level[i]), (P.bycmd[i].text[:50] + ' :: ' + m[:420]).replace('\n', ' '), flush=True)
        if done['op'] == 'done' and not done['errors'] and (not done['changed'] or len(soft) == done['changed']) and not any(z.startswith('changed order') for z in bad.values()):
            if soft: print('     accepted with a statement written in another way:', soft[:8], flush=True)
            open(os.path.join(out, 'new', rel.replace('/', '.')), 'w', encoding='utf-8', newline='\n').write(w); best = b; break
        if done['op'] != 'done': print('     DIED', done['msg'][-300:], flush=True); break
        def freeze(i):
            w0 = P.whole(P.bycmd[i], P.p1.get(i))
            for u in w0:
                v = F.vars[u]
                while v.old: v = F.vars[v.old]
                st['frozen'].add(v.uid); st['frozen'].add(u)
                if not v.ty and v.kind != 3:            # a variable that nothing uses may tell its type
                    c = [t.uid for t in P.bycmd[i].vars if t.ty and t.kind != 3 and (u in t.deps or v.uid in t.deps)]
                    st['frozen'] |= set(c[:2])
            for s in P.sec:
                if s['a'] < i and (s['b'] is None or i < s['b']): st['keepsec'].add(s['a'])
        first = min(vbad) if vbad else 10 ** 9
        for c in vbad:                                  # errors in a variable line explain the ones after it
            level[('line', c)] += 1
            for s in P.S:
                if s.alive and s.cmd == c:
                    st['nohoist'].add(('slot', s.org))
                    if isinstance(s.org, tuple): st['nonew'].add(' '.join(z[3] for z in golf.ltoks(P.items[s.org[1]][s.org[2]].ty))) if s.ty or s.kind == 3 else st['mode'].__setitem__(s.org[1], max(1, st['mode'].get(s.org[1], 0)))
                    else: st['frozen'].add(s.org)
        suspects = {}                                   # last component of a constant that failed or changed -> its command
        for i in bad:
            for c in P.bycmd[i].info.get('consts', []):
                z = c.split('.')[-1].strip('«»')
                if z not in COMMON: suspects.setdefault(z, i)
        for m in msgs:
            if m['op'] == 'perm' and m['name'] in owner:
                z = m['name'].split('.')[-1].strip('«»')
                if z not in COMMON: suspects.setdefault(z, -owner[m['name']] - 1)
        hitme = 0
        for i in sorted(bad):
            if i > first and level[('line', first)] < 3: continue
            ws = {c.strip('«»') for z in golf.ltoks(P.bycmd[i].text) for c in z[3].split('.')}
            why = {suspects[z] for z in ws if z in suspects} - {i, -i - 1}
            if level[i] < 3 and not bad[i].startswith(('changed', 'missing')):
                if any(j >= 0 and j < i for j in why): level[i] += .5; continue      # follows from another failure
                pm = [-j - 1 for j in why if j < 0 and level[-j - 1] < 3]
                if pm and level[i] >= 1:                # a constant that it uses has its arguments in another order
                    for j in pm: level[j] = 3; st['mode'][j] = 2; freeze(j)
                    level[i] += .5; hitme += 1; continue
            level[i] = int(level[i]) + 1; hitme += 1
            if i not in P.items and level[i] <= 2: level[i] = 3
            if level[i] == 1: st['full'].add(i); continue       # first with all types written
            st['mode'][i] = 2                                   # then as it was
            if level[i] >= 3: freeze(i); st['same'].add(i)      # then with the old variables and no others in scope
            if level[i] >= 4:
                for v in P.bycmd[i].vars:
                    while v is not None: st['frozen'].add(v.uid); v = F.vars[v.old] if v.old else None
    json.dump({'rel': rel, 'ok': best is not None, 'old': a, 'new': best, 'hist': hist, 'soft': soft, 'mode': sorted(st['mode'].items()), 'nohoist': [list(z) for z in st['nohoist']], 'keepsec': sorted(st['keepsec']), 'frozen': sorted(st['frozen'])},
              open(os.path.join(out, 'new', rel.replace('/', '.') + '.json'), 'w'), ensure_ascii=False)
    print(f"{rel} {'OK' if best is not None else 'NOT OK'} saved {a - best if best is not None else 0} of {a} after {len(hist)} rounds {time.time()-t0:.0f}s", flush=True)


if __name__ == '__main__':
    out = sys.argv[1]; os.makedirs(os.path.join(out, 'new'), exist_ok=True); os.makedirs(os.path.join(out, 'work'), exist_ok=True)
    N = named.named(); A = named.with_at()
    for rel in sys.argv[2:]:
        try: run(rel, out, N, A)
        except Exception: print(rel, 'FAILED', traceback.format_exc()[-900:], flush=True)
