"""simptrace.py OUT DIR K N: which simp lemmas do the simp calls of each file really use (names in Lean's rewrite trace) -> OUT/st/<file>.json"""
import json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
import golf
out, d, k, n = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]); os.makedirs(out + '/st', exist_ok=True)
env = dict(os.environ, LEAN_PATH=golf.lean_path()); PAT = re.compile(r"\[Meta\.Tactic\.simp\.rewrite\] (\S+?):\d+", re.S)
def text(f):
    q = d + '/' + f.replace('/', '.'); return q if os.path.exists(q) else golf.PROOF + '/' + f
F = [f for f in golf.files() if open(text(f), encoding='utf-8').read().strip()]
F.sort(key=lambda f: -os.path.getsize(text(f))); F = [f for i, f in enumerate(F) if i % n == k]
def go(f):
    q = out + '/st/' + f.replace('/', '.') + '.json'
    if os.path.exists(q): return
    t0 = time.time(); src = text(f)
    if not src.startswith('/'): src = os.path.abspath(src)
    p = subprocess.Popen(['lean', '--json', '-DautoImplicit=false', '-Dtrace.Meta.Tactic.simp.rewrite=true', '-DmaxHeartbeats=0', src], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, env=env, cwd=golf.PROOF)
    used = {}; err = 0
    for l in p.stdout:
        l = l.decode('utf-8', 'replace')
        if '"severity":"error"' in l: err += 1
        try: m = json.loads(l); s = m['data']; ln = m['pos']['line']
        except Exception: continue
        for x in set(PAT.findall(s)): used.setdefault(x, []).append(ln)
    json.dump({'err': err, 'used': used}, open(q, 'w', encoding='utf-8'), ensure_ascii=False); print(f, 'errors', err, 'names', len(used), round(time.time() - t0), 's', flush=True)
with ThreadPoolExecutor(4) as ex: list(ex.map(go, F))
print('TRACE DONE')
