# keep of the output of lean: position, the goal (from ⊢ on) and errors
import sys, re
on = False; err = False
for l in sys.stdin:
    m = re.match(r'(\S+\.lean):(\d+):(\d+): (error|warning|info)', l)
    if m:
        on = False; err = m.group(4) == 'error'
        if m.group(4) == 'info': print('@', m.group(2), flush=True)
        if m.group(4) == 'warning': err = False
    if '⊢' in l: on = True
    if on or err or l.startswith('real'): sys.stdout.write(l)
