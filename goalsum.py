"""goalsum.py FILES [-h]: goals of the bound tactic with long powers of ten shortened; -h with the hypotheses"""
import re, sys
H = '-h' in sys.argv
for f in sys.argv[1:]:
    if f == '-h': continue
    print('=====', f)
    for l in open('E:/oss/flt-tools/loc/goals/' + f + '.txt', encoding='utf8'):
        l = re.sub(r'\d{12,}', lambda m: (m.group(0).rstrip('0') if m.group(0).rstrip('0') != '1' else '') + f'e{len(m.group(0)) - len(m.group(0).rstrip("0"))}', l.rstrip())
        if l.startswith('@') or H: print(l[:700])
