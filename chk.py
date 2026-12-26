"""chk.py DIR REF OUT [files..]: compile every file of DIR against the library at FLT_BUILD, four at a time, all errors at once;
commands with errors go back to their text in REF (same number of commands), then the file is compiled again.  Good texts go to OUT."""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
import golf, cut
D, REF, OUT = sys.argv[1:4]; only = sys.argv[4:]; os.makedirs(OUT, exist_ok=True)
env = dict(os.environ, LEAN_PATH=golf.lean_path())


def run(path):
    p = subprocess.run(['timeout', '1200', 'lean', '--json', '-DautoImplicit=false', path], capture_output=True, text=True, encoding='utf-8', env=env); r = []
    for l in p.stdout.split('\n'):
        try: m = json.loads(l)
        except Exception: continue
        if m.get('severity') == 'error': r.append((m['pos']['line'], ' '.join(m['data'].split())[:300]))
    if p.returncode and not r: r.append((0, 'exit %s %s' % (p.returncode, p.stderr[-200:])))
    return r


def one(f):
    n = f.replace('/', '.'); q = D + '/' + n
    if not os.path.exists(q): return f, 0, 0
    t = open(q, encoding='utf-8').read()
    if not t.strip(): return f, 0, 0
    ref = open(REF + '/' + n if os.path.exists(REF + '/' + n) else golf.PROOF + '/' + f, encoding='utf-8').read()
    C = [t[a:b] for a, b, _ in cut.commands(t)]; pos = [(a, b, nm) for a, b, nm in cut.commands(t)]; R = [ref[a:b] for a, b, _ in cut.commands(ref)]; back = 0
    if len(C) != len(R): print('!!', f, 'commands', len(C), len(R), flush=True)
    for rnd in range(6):
        w = OUT + '/' + n; open(w, 'w', encoding='utf-8', newline='\n').write(t); t0 = time.time(); e = run(w)
        print(f"{f[-60:]} round {rnd} errors {len(e)} {time.time()-t0:.0f}s", flush=True)
        if not e: return f, back, 0
        st = [0]
        for l in t.split('\n'): st.append(st[-1] + len(l) + 1)
        cs = [(a, b, nm) for a, b, nm in cut.commands(t)]; bad = {}
        for line, msg in e:
            p = st[max(0, line - 1)]; k = max((i for i, (a, b, _) in enumerate(cs) if a <= p), default=0); bad.setdefault(k, msg)
        for k, msg in list(bad.items())[:12]: print('   !!', f[-40:], cs[k][2], msg[:260], flush=True)
        if len(cs) != len(R): return f, back, len(e)
        ch = False; parts = []; o = 0
        # the first round takes back only commands that differ from REF
        for k, (a, b, nm) in enumerate(cs):
            parts.append(t[o:a]); c = t[a:b]
            if k in bad and golf.ltoks(c) and [x[3] for x in golf.ltoks(c)] != [x[3] for x in golf.ltoks(R[k])]: c = R[k]; ch = True; back += 1
            parts.append(c); o = b
        parts.append(t[o:])
        if not ch:
            # nothing to take back where the error is: the definitions of this file go back
            parts = []; o = 0
            for k, (a, b, nm) in enumerate(cs):
                parts.append(t[o:a]); c = t[a:b]
                if [x[3] for x in golf.ltoks(c)] != [x[3] for x in golf.ltoks(R[k])]:
                    ts = [x[3] for x in golf.ltoks(c)]
                    if not ({'theorem', 'lemma'} & set(ts[:12])): c = R[k]; ch = True; back += 1
                parts.append(c); o = b
            parts.append(t[o:])
            if not ch: return f, back, len(e)
            print('   ', f[-40:], 'definitions taken back', flush=True)
        t = ''.join(parts)
    return f, back, -1


F = [f for f in golf.files() if (not only or f in only) and f != 'FLT/Terms.lean' and os.path.exists(D + '/' + f.replace('/', '.'))]
F.sort(key=lambda f: -os.path.getsize(D + '/' + f.replace('/', '.')))
t0 = time.time()
with ThreadPoolExecutor(int(os.environ.get('CHK_N', '4'))) as ex: res = list(ex.map(one, F))
print('CHK DONE', f"{time.time()-t0:.0f}s", 'taken back', sum(r[1] for r in res), 'not good', [r[0] for r in res if r[2]], flush=True)
