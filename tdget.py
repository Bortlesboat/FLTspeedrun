import os, subprocess, sys
os.makedirs('td', exist_ok=True); R = 'E:/oss/flt-cmd'; n = 0
subprocess.run(['git', '-C', R, 'fetch', '-q', 'fork', '+refs/heads/lab-out-*:refs/remotes/fork/lab-out-*'])
for b in sys.argv[1].split():
    r = 'fork/lab-out-' + b
    for l in subprocess.run(['git', '-C', R, 'ls-tree', '-r', r, 'td/'], capture_output=True, text=True).stdout.split('\n'):
        if not l.strip(): continue
        f = l.split('\t')[1]; h = l.split()[2]; p = 'td/' + os.path.basename(f); s = 'td/' + os.path.basename(f) + '.sha'
        if os.path.exists(s) and open(s).read() == h: continue
        open(p, 'wb').write(subprocess.run(['git', '-C', R, 'show', r + ':' + f], capture_output=True).stdout); open(s, 'w').write(h); n += 1
print('new', n, 'have', len([x for x in os.listdir('td') if x.endswith('.gz')]))
