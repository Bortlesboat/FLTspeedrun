"""fetchdir.py "benches" DIR DEST [suffix]: fetch the files of DIR from the outputs of the benches (later benches win)"""
import os, subprocess, sys
g = lambda *a: subprocess.run(['git', *a], cwd='E:/oss/flt-cmd', capture_output=True).stdout
bs, d, dest = sys.argv[1].split(), sys.argv[2], sys.argv[3]; suf = sys.argv[4] if len(sys.argv) > 4 else ''
g('fetch', '-q', 'fork', *['+refs/heads/lab-out-%s:refs/remotes/fork/lab-out-%s' % (b, b) for b in bs]); os.makedirs(dest, exist_ok=True); n = 0
for b in bs:
    for f in g('ls-tree', '-r', '--name-only', 'fork/lab-out-' + b, d + '/').decode().split('\n'):
        if f.strip() and f.endswith(suf): open(dest + '/' + os.path.basename(f), 'wb').write(g('show', 'fork/lab-out-%s:%s' % (b, f))); n += 1
print('files', n, 'in', dest, len(os.listdir(dest)))
