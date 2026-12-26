"""full.py DIR: lay the files of DIR (names with dots) over the project, build it, print what fails.
The compiled files of the current record are kept in /mnt/w/old for comparing statements."""
import os, re, shutil, subprocess, sys, time
import golf
P = golf.PROOF; OLD = '/mnt/w/old'
b = P + '/.lake/build'
if not os.path.isdir(OLD):
    t = time.time(); shutil.copytree(b, OLD); print('kept a copy', round(time.time() - t), 's', flush=True)
subprocess.run(['git', 'checkout', '-q', '--', '.'], cwd=P)
names = {f.replace('/', '.'): f for f in golf.files()}; A = B = 0
for n in sorted(os.listdir(sys.argv[1])):
    if n in names:
        q = P + '/' + names[n]; t = open(sys.argv[1] + '/' + n, encoding='utf-8').read()
        A += golf.count(open(q, encoding='utf-8').read()); B += golf.count(t)
        if t.strip(): open(q, 'w', encoding='utf-8', newline='\n').write(t)
        else: os.remove(q)
print('files changed', subprocess.run(['git', 'diff', '--stat'], cwd=P, capture_output=True, text=True).stdout.split('\n')[-2], 'tokens', A, '->', B, A - B, flush=True)
t = time.time(); L = open(os.environ['OUT'] + '/build.log', 'w')
p = subprocess.Popen(['lake', 'build', '+FLT'], cwd=P, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
show = 0
for l in p.stdout:
    L.write(l); L.flush()
    if 'error' in l: show = 14
    if show or re.search(r'Built (OAI|FLT)|✖', l): print(f'{time.time()-t:.0f}s', l.rstrip()[:300], flush=True); show = max(0, show - 1)
p.wait(); print('BUILD', 'OK' if p.returncode == 0 else 'NOT OK', round(time.time() - t), 's', flush=True)
