"""store.py: results of searches by command text (white space does not count).
  python store.py get KIND DIR BENCHES    fetch DIR/new/*.part.json of the benches into found/KIND.json
  python store.py put IN OUT KIND..       put the results of these kinds into the texts of IN, written to OUT"""
import hashlib, json, os, subprocess, sys
import golf


def key(t): return hashlib.sha1('\x00'.join(x[3] for x in golf.ltoks(t)).encode('utf-8')).hexdigest()[:20]


def git(*a): return subprocess.run(['git', *a], cwd='E:/oss/flt-cmd', capture_output=True).stdout.decode('utf-8', 'replace')


def load(kind):
    p = f'found/{kind}.json'; return json.load(open(p, encoding='utf-8')) if os.path.exists(p) else {}


def get(kind, d, benches):
    git('fetch', '-q', 'fork', '+refs/heads/lab-out*:refs/remotes/fork/lab-out*'); S = load(kind); n0 = len(S)
    for b in benches.split():
        r = 'fork/lab-out' + ('' if b == 'a' else '-' + b)
        for f in git('ls-tree', '-r', '--name-only', r, d + '/new/').split('\n'):
            if not f.endswith('.part.json'): continue
            try: D = json.loads(git('show', r + ':' + f))
            except Exception: print('unreadable', b, f); continue
            for k, v in D.items():
                h = key(k); c = golf.count(v[-1]) if v else golf.count(k)
                if h not in S or S[h]['to'] > c: S[h] = {'file': os.path.basename(f)[:-10], 'from': golf.count(k), 'to': c, 'new': v[-1] if v else None}
    os.makedirs('found', exist_ok=True); json.dump(S, open(f'found/{kind}.json', 'w', encoding='utf-8'), ensure_ascii=False)
    a = sum(x['from'] for x in S.values()); b = sum(x['to'] for x in S.values()); print(kind, 'commands', len(S), 'new', len(S) - n0, a, '->', b, a - b, f'{(a-b)/max(1,a):.2%}')


KW = {'private', 'protected', 'noncomputable', 'theorem', 'lemma', 'def', 'abbrev', 'instance', 'structure', 'class', 'inductive'}


def marks(old, new):
    """the attributes of OLD put back into NEW if the search has dropped them (a lemma compiles without its @[simp], what uses it may not)"""
    def head(t):
        for a, b, c, s in golf.ltoks(t):
            if s in KW: return a
    i = head(old); j = head(new)
    if i is None or j is None or '@[' not in old[:i] or '@[' in new[:j]: return new
    a = old.index('@['); return new[:j] + ' '.join(old[a:i].split()) + ' ' + new[j:]


def put(src, out, kinds):
    import cut, comp, kinds as KD
    rej = 0
    S = {}; X = set(json.load(open('excl.json'))) if os.path.exists('excl.json') else set()
    for k in kinds:
        for h, x in load(k).items():
            if x['new'] and key(x['new']) not in X: S.setdefault(h, []).append(x)
    os.makedirs(out, exist_ok=True); tot = [0, 0]; n = 0
    for f in golf.files():
        q = src + '/' + f.replace('/', '.'); has = os.path.exists(q); t = open(q if has else golf.PROOF + '/' + f, encoding='utf-8').read(); a = golf.count(t); parts = []; e = 0; ch = False
        for x, y, nm in cut.commands(t):
            c = t[x:y]; b = len(c.rstrip())
            for _ in range(6):                          # a result can have a result of its own
                h = key(c)
                if h not in S: h = key(marks(t[x:y], c))
                if h not in S: break
                z = min(S[h], key=lambda z: z['to'])['new']
                if KD.binders(c)[0] not in ('theorem', 'lemma', None) and KD.differs(c, z): rej += 1; break          # a definition with other brackets or arguments
                c = z; ch = True; n += 1
            if c != t[x:y] and c: c = marks(t[x:y], c)
            parts.append(t[e:x]); parts.append(c if c != t[x:y] and c else t[x:y]); 
            if parts[-1] is not t[x:y] and t[x + b:y].strip() == '' and not parts[-1].endswith(t[x + b:y]): parts[-1] = parts[-1].rstrip() + t[x + b:y]
            e = y
        parts.append(t[e:]); u = ''.join(parts)
        if ch: u = comp.wrap(u)
        tot[0] += a; tot[1] += golf.count(u)
        if ch or has: open(out + '/' + f.replace('/', '.'), 'w', encoding='utf-8', newline='\n').write(u)
    print('commands replaced', n, 'refused', rej, 'tokens', tot[0], '->', tot[1], tot[0] - tot[1])


if __name__ == '__main__':
    if sys.argv[1] == 'get': get(*sys.argv[2:5])
    else: put(sys.argv[2], sys.argv[3], sys.argv[4:])
