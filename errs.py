"""errs.py "benches": errors of a lean log, short: line, first line of the message, goals"""
import subprocess, sys, re
for b in sys.argv[1].split():
    t = subprocess.run(['git', '-C', 'E:/oss/flt-cmd', 'show', 'fork/lab-out-%s:log' % b], capture_output=True).stdout.decode('utf8', 'replace').split('\n')
    print('#####', b); on = False
    W = int(sys.argv[2]) if len(sys.argv) > 2 else 260
    for i, l in enumerate(t):
        m = re.match(r'(\S+\.lean):(\d+):(\d+): (error|warning|info)', l)
        if m: on = m.group(4) == 'error'; k = 0
        if l.startswith('==') or l.startswith('real'): on = False; print(l)
        if on:
            if m: print('*', l[:W])
            elif l.startswith('⊢'):
                j = i
                while j < len(t) and (j == i or t[j].startswith('  ')): print('      ' + t[j][:W]); j += 1
            elif k < 4 and not re.match(r'^(case|[\wΑ-ω✝₀-₉\'«» ]+ :|inst)', l) and l.strip() and not l.startswith('    ') : print('     .' + l[:W])
            k += 1
