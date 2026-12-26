"""nosimp.py OUT DIR DEAD FILE..: which of the lemmas in DEAD (json: file -> names) does a file need although no proof names them?
Every file is compiled with these lemmas switched off (attribute [-simp]); if it fails, one by one.  Lines: FILE needs NAME"""
import json, os, re, sys, time
import golf, comp, cut
out, d, dj = sys.argv[1:4]; dead = json.load(open(dj, encoding='utf-8')); os.makedirs(out, exist_ok=True)
plain = lambda s: s.replace('«', '').replace('»', '')
def text(f):
    q = os.path.join(d, f.replace('/', '.')); return open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
IMP = {f: [m.replace('.', '/') + '.lean' for m in re.findall(r'(?m)^import (OAI\S*)', text(f))] for f in golf.files()}
def anc(f, seen):
    for g in IMP.get(f, ()):
        if g not in seen: seen.add(g); anc(g, seen)
    return seen
simp = {}                                    # which of them are simp lemmas
for f, ns in dead.items():
    t = text(f)
    for a, b, nm in cut.commands(t):
        if nm and plain(nm) in {plain(n) for n in ns}: simp[plain(nm)] = (f, re.match(r'@\[[^\]]*simp', t[a:b]) is not None)


def run(f, ns):
    t = text(f); m = re.match(r'((?:\s*import \S+\s*\n|\s*--[^\n]*\n)*)', t); h = m.end()
    esc = [n for n in ns]
    x = t[:h] + (('attribute [-simp] ' + ' '.join('_root_.' + n for n in esc) + '\n') if ns else '') + t[h:]
    msgs, sec = comp.compile(f, x, out + '/work', keep=False)
    return [q for q in msgs if q['op'] in ('error', 'died')], sec


for f in sys.argv[4:]:
    t0 = time.time(); A = anc(f, set()); ns = [n for n, (g, s) in simp.items() if s and g in A]
    if not ns: print(f, 'none apply', flush=True); continue
    bad, sec = run(f, ns)
    if not bad: print(f, 'fine without', len(ns), f'{time.time()-t0:.0f}s', flush=True); continue
    if run(f, [])[0]: print(f, 'FAILS ANYWAY', str(bad[0])[:200], flush=True); continue
    need = []
    def go(xs):
        """the lemmas in xs that must stay on, given that those in need are on"""
        if not xs: return
        off = [n for n in ns if n not in need and n not in rest[0]]
        if len(xs) == 1: need.append(xs[0]); print(f, 'needs', xs[0], flush=True); return
        m = len(xs) // 2; a, b = xs[:m], xs[m:]
        for part, other in ((a, b), (b, a)):
            if run(f, part)[0]: go(part)
    rest = [[]]; go(ns)
    left = [n for n in ns if n not in need]; bad, sec = run(f, left)
    print(f, 'needs', len(need), 'of', len(ns), 'and then', 'OK' if not bad else 'NOT OK ' + str(bad[0])[:160], f'{time.time()-t0:.0f}s', flush=True)
