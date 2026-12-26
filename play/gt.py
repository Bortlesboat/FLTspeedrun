import sys, json
for l in sys.stdin:
    try: m = json.loads(l)
    except Exception: print(l.rstrip()); continue
    if m['severity'] == 'warning': continue
    print(('!! ' if m['severity'] == 'error' else '') + str(m['pos']['line']), m['data'][:500], flush=True)
