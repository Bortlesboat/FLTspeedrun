# lean --json -> position, inequalities among the hypotheses, first goal
import sys, json, re
for l in sys.stdin:
    try: m = json.loads(l)
    except Exception: print(l.rstrip()); continue
    if m['severity'] == 'warning': continue
    p = m['pos']['line']; d = m['data']
    if m['severity'] == 'error': print('!!', p, d[:600]); continue
    if '⊢' not in d: continue
    h, g = d.split('⊢', 1); g = re.split(r'\n(?=\S)', g)[0]; print('@', p, ' '.join(g.split()), flush=True)
    H = re.split(r'\n(?=\S)', h)
    for x in H:
        x = ' '.join(x.split())
        if re.search(r' [≤<] ', x) and '∀' not in x and '⋯' not in x and len(x) < 260: print('    ', x)
