import sys, re
on = True
for l in sys.stdin:
    m = re.match(r'(\S+\.lean):(\d+):(\d+): (error|warning|info)', l)
    if m: on = m.group(4) == 'error'
    if l.startswith('real'): on = True
    if on: sys.stdout.write(l)
