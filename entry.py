"""entry.py DIR: put the files of DIR (names with dots) into the entry's working copy and run the contest's text checks"""
import os, re, subprocess, sys
import golf
E = 'E:/oss/flt-entry'; names = {f.replace('/', '.'): f for f in golf.files()}; n = 0
subprocess.run(['git', 'checkout', '-q', '--', 'proof-tokens'], cwd=E, check=True)
for x in sorted(os.listdir(sys.argv[1])):
    if x not in names: print('??', x); continue
    b = open(sys.argv[1] + '/' + x, 'rb').read(); assert b'\r' not in b, x
    if not b.endswith(b'\n'): b += b'\n'
    q = E + '/proof-tokens/' + names[x]
    if open(q, 'rb').read() != b: open(q, 'wb').write(b); n += 1
print('files changed', n)
bad = [(x, i + 1, len(l)) for x in golf.files() for i, l in enumerate(open(E + '/proof-tokens/' + x, encoding='utf-8').read().split('\n')) if len(l) > 100 and x not in golf.frozen()]
print('lines over 100', len(bad), bad[:5])
for c in ('check', 'count'): print(subprocess.run([sys.executable, '-I', 'judge/flttokens.py', c, '--dir', 'proof-tokens'], cwd=E, capture_output=True, text=True, encoding='utf-8').stdout[-1500:])
