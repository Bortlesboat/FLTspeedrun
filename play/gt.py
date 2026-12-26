import sys, json, re
for l in sys.stdin:
    try: m = json.loads(l)
    except Exception: print(l.rstrip()); continue
    if m['severity'] == 'warning': continue
    d = m['data']; h = d.split('\n')[0]
    g = [' '.join(x.split()) for x in re.findall(r'\u22a2 (?:.|\n)*?(?=\n\n|\ncase |$)', d)]; g = [x for x in g if x != '\u22a2 \u2115']
    if g: d = h + ' || ' + ' || '.join(x[:400] for x in g[:6])
    elif 'maxHeartbeats' in d or 'recursion' in d: d = h
    if "for parameter 'h''" in d: continue
    print(('!! ' if m['severity'] == 'error' else '') + str(m['pos']['line']), d[:1800], flush=True)
