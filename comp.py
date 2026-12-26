"""comp.py: compile a text as one of the project's files and compare it with the old compiled file."""
import json, os, subprocess, sys, time
import golf


def olean(rel):
    return os.path.join(os.environ.get("FLT_BUILD", os.path.join(golf.PROOF, ".lake", "build", "lib", "lean")), rel[:-5] + ".olean")


def compile(rel, text, work, timeout=1500, keep=True):
    """[messages], seconds"""
    os.makedirs(work, exist_ok=True)
    m = rel[:-5].replace('/', '.'); p = os.path.join(work, m + '.lean')
    open(p, 'w', encoding='utf-8', newline='\n').write(text)
    env = dict(os.environ, LEAN_PATH=golf.lean_path(), LEAN_NUM_THREADS="2"); t = time.time()
    try:
        r = subprocess.run(["lean", "--run", os.path.join(golf.TOOLS, "Cmp.lean"), p, m, olean(rel)] + ([os.path.join(work, m + '.olean')] if keep else []),
                           env=env, cwd=golf.TOOLS, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    except subprocess.TimeoutExpired:
        return [{'op': 'died', 'msg': 'timeout'}], time.time() - t
    out = []
    for l in r.stdout.decode('utf-8', 'replace').splitlines():
        try: out.append(json.loads(l))
        except Exception: pass
    if not out or out[-1].get('op') != 'done': out.append({'op': 'died', 'msg': (r.stderr.decode('utf-8', 'replace') + r.stdout.decode('utf-8', 'replace'))[-400:]})
    return out, time.time() - t


def wrap(text, n=100):
    """break lines that are too long at a space"""
    out = []
    for l in text.split('\n'):
        while len(l) > n:
            ind = len(l) - len(l.lstrip(' ')); ts = golf.ltoks(l); cut = 0; pr = ''
            for a, b, c, s in ts:
                if a <= n and a > ind + 8 and l[a - 1] == ' ' and pr != 'at' and s not in ('by', 'at', 'with', '|', '·', ';'): cut = a
                pr = s
            if not cut: break
            out.append(l[:cut].rstrip()); l = ' ' * (ind + 4) + l[cut:]
        out.append(l)
    return '\n'.join(out)
