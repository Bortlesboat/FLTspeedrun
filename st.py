# st.py "benches" : one line per file and bench, newest state
import subprocess, sys, re, time
B = sys.argv[1].split()
R = 'E:/oss/flt-cmd'
def git(*a, t=60):
    return subprocess.run(['git', '-C', R, *a], capture_output=True, text=True, encoding='utf8', errors='replace', timeout=t)
git('fetch', '-q', 'fork', *['+refs/heads/lab-out-%s:refs/remotes/fork/lab-out-%s' % (b, b) for b in B])
for b in B:
    s = git('show', 'fork/lab-out-%s:state' % b).stdout.strip().replace('\n', ' ')
    log = git('show', 'fork/lab-out-%s:log' % b).stdout.split('\n')
    print('== %s %s' % (b, s[:90]))
    last = {}
    for l in log:
        m = re.match(r'(\S+\.lean)[: ]+(.*)', l)
        if m:
            f, r = m.groups()
            if r.startswith('GD NOT'):
                names = re.findall(r"'name': '([^']+)'", r)
                r = 'GD NOT OK ' + ' '.join(names)
            d = last.setdefault(f, {'cmd': '', 'end': ''})
            if 'commands' in r and '->' in r: d['cmd'] = re.sub(r'\{.*', '', r)
            elif r.startswith('GD'): d['end'] = r[:200]
            elif 'merge' in r: d['mg'] = r[:120]
            elif 'loaded' in r: d['cmd'] = r[:60]
    for f, d in last.items():
        print('   %-34s %s%s' % (f.replace('OAI/', '').replace('NumberTheory/', '')[-34:], d['end'] or d['cmd'], '' if d['end'] or not d.get('mg') else ' | ' + d['mg']))
    if not last: print('   ' + ' / '.join(x[:150] for x in log[-4:]))
