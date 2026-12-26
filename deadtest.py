"""deadtest.py OUT DIR DEAD.json REL: take out the declarations that the final theorem never uses, as many as the file allows"""
import json, os, sys, time
import golf, comp, cut
out, d, dj, rel = sys.argv[1:5]; dot = rel.replace('/', '.'); os.makedirs(out + '/new', exist_ok=True); os.makedirs(out + '/work', exist_ok=True)
src = os.path.join(d, dot); src = src if os.path.exists(src) else golf.PROOF + '/' + rel
text = open(src, encoding='utf-8').read(); names = json.load(open(dj, encoding='utf-8')).get(rel, []); t0 = time.time()


def ok(ns):
    t, hit = cut.without(text, ns)
    if len(hit) != len(set(ns)): print(rel, 'not found', set(ns) - set(hit), flush=True)
    msgs, sec = comp.compile(rel, comp.wrap(t), out + '/work', keep=False)
    bad = [m for m in msgs if m['op'] in ('error', 'changed', 'died') or m['op'] == 'missing' and not any(m['name'] == n or m['name'].startswith(n + '.') for n in ns)]
    if bad: print('   ', len(ns), 'out:', str(bad[0].get('name') or bad[0].get('msg'))[:140].replace('\n', ' '), flush=True)
    return not bad, t


good = []
def go(ns):
    if not ns: return
    r, t = ok(good + ns)
    if r: good.extend(ns); return
    if len(ns) == 1: return
    m = len(ns) // 2; go(ns[:m]); go(ns[m:])


go([n.replace('«', '').replace('»', '') for n in names])
t, hit = cut.without(text, good); a, b = golf.count(text), golf.count(t)
if good: open(out + '/new/' + dot, 'w', encoding='utf-8', newline='\n').write(comp.wrap(t)); json.dump(good, open(out + '/new/' + dot + '.dead.json', 'w'))
print(f"{rel} DEAD {len(good)} of {len(names)} out, saved {a-b} in {time.time()-t0:.0f}s", flush=True)
