import sys, json, re
for l in sys.stdin:
    try: m = json.loads(l)
    except Exception: print(l.rstrip()); continue
    if m['severity'] == 'warning': continue
    d = m['data']
    if m['severity'] == 'information' and '\u22a2' in d: d = ' || '.join(re.findall(r'\u22a2 (?:.|\n)*?(?=\n\n|$)', d))
    print(('!! ' if m['severity'] == 'error' else '') + str(m['pos']['line']), d[:900], flush=True)
