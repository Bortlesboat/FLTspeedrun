"""exp.py DIR: run lean on every file of DIR (3 at once) and print the messages"""
import golf, glob, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
env = dict(os.environ, LEAN_PATH=golf.lean_path(), LEAN_NUM_THREADS="1")
def go(f):
    t = time.time(); r = subprocess.run(["lean", "-DautoImplicit=false", f], env=env, capture_output=True, text=True)
    return f, r.stdout + r.stderr, time.time() - t
with ThreadPoolExecutor(3) as ex:
    for f, o, s in ex.map(go, sorted(glob.glob(sys.argv[1] + '/*.lean'))): print('###', os.path.basename(f), f'{s:.0f}s', (o or 'fine')[:1500], flush=True)
