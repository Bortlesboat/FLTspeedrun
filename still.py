"""still.py < states output: the files whose repair loop has not ended OK, with their last line"""
import re, sys
sys.stdin.reconfigure(encoding='utf-8', errors='replace'); sys.stdout.reconfigure(encoding='utf-8')
last = {}; bench = None; ok = 0; sv = 0
for l in sys.stdin:
    if l.startswith('=='): bench = l.split()[1]; print(l.strip()[:3] + l.strip()[13:], end=' '); continue
    m = re.match(r'(\S+\.lean) (.*)', l)
    if m: last[m.group(1)] = (bench, m.group(2).strip())
print()
for f, (b, s) in sorted(last.items(), key=lambda x: x[1][1]):
    if s.startswith('OK'): ok += 1; sv += int(re.search(r'saved (-?\d+)', s).group(1)); continue
    print(b, f.replace('OAI/NumberTheory/', ''), s[:110])
print('ok', ok, 'saved', sv)
