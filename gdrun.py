"""gdrun.py OUT DIR SECS FILE: proof-step search over the text of FILE in DIR (or the project's own), then put the
accepted commands together, compile the whole file against the old one, take back what fails.  Result in OUT/new."""
import collections, json, os, re, sys, threading, time, traceback
from concurrent.futures import ThreadPoolExecutor
import golf, gd, comp

out, d, secs, rel = sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4]
dot = rel.replace('/', '.'); new = os.path.join(out, 'new'); work = os.path.join(out, 'work')
os.makedirs(new, exist_ok=True); os.makedirs(work, exist_ok=True)
src = os.path.join(d, dot) if os.path.exists(os.path.join(d, dot)) else os.path.join(golf.PROOF, rel)
t0 = time.time(); raw = open(src, 'rb').read(); a0 = golf.count(raw.decode('utf-8'))
w = golf.Worker(rel, threads=int(os.environ.get('GOLF_THREADS', '2')), path=os.path.abspath(src))
print(f"{rel}: loaded in {time.time()-t0:.0f}s, {len(w.cmds)} commands, errors {sum(1 for c in w.cmds if c['errs'])}", flush=True)
todo = [c for c in w.cmds if c['consts'] and not c['errs']]; todo.sort(key=lambda c: -len(c['text']))
got = {}; lk = threading.Lock(); tot = [0, 0, 0]
part = os.path.join(new, dot + '.part.json'); DONE = {}          # text of a command -> the texts found for it (kept for a restart)
if os.path.exists(part): DONE = json.load(open(part, encoding='utf-8')); print(rel, 'known commands', len(DONE), flush=True)
SAVED = [time.time()]


def keep(force=False):
    if force or time.time() - SAVED[0] > 60:
        SAVED[0] = time.time(); json.dump(DONE, open(part + '.tmp', 'w', encoding='utf-8'), ensure_ascii=False); os.replace(part + '.tmp', part)


def one(c):
    a = golf.count(c['text']); text = c['text']; t = time.time(); steps = []
    if text in DONE:
        with lk:
            tot[0] += a; tot[2] += 1; b = golf.count(DONE[text][-1]) if DONE[text] else a; tot[1] += b
            if b < a: got[c['i']] = list(DONE[text])
        return
    if time.time() - t0 > secs or w.p.poll() is not None: return
    lim = min(t + max(90, 2.5 * a), t0 + secs + 60)
    for rnd in range(2):
        try:
            cmd = gd.Command(w, c, text, lim); r = cmd.run() if cmd.ok else None
        except Exception:
            print('problem', c['i'], c['consts'][:1], traceback.format_exc()[-500:], flush=True); r = None
        if not r: break
        before, text = text, r[0]; steps.append(text)
        if golf.count(before) - golf.count(text) < 3: break
    w.send({'op': 'forget', 'i': c['i']}); b = golf.count(text)
    with lk:
        tot[0] += a; tot[1] += b; tot[2] += 1
        if b < a: got[c['i']] = steps
        if time.time() - t0 < secs: DONE[c['text']] = steps if b < a else []
        keep()
        if tot[2] % 10 == 0: print(f"{rel} {tot[2]}/{len(todo)} commands {tot[0]} -> {tot[1]} ({tot[0]-tot[1]}) {time.time()-t0:.0f}s {dict(gd.GAIN)}", flush=True)


with ThreadPoolExecutor(int(os.environ.get('GOLF_CMDS', '2'))) as ex: list(ex.map(one, todo))
print(f"{rel} searched {tot[2]} of {len(todo)} commands: {tot[0]} -> {tot[1]} ({tot[0]-tot[1]}) in {time.time()-t0:.0f}s gain {dict(gd.GAIN)} undone {dict(gd.BAD)}", flush=True)
print('   ', {k: round(v) for k, v in gd.STAT.items()}, flush=True)
keep(True); cmds = {c['i']: c for c in w.cmds}; w.close(); time.sleep(1)
json.dump({str(i): {'names': cmds[i]['consts'][:3], 'old': cmds[i]['text'], 'new': v[-1]} for i, v in got.items()}, open(os.path.join(new, dot + '.gd.json'), 'w'), ensure_ascii=False)
owner = {n: c['i'] for c in w.cmds for n in c['consts']}
for r in range(10):
    if not got: break
    parts = []; e = 0; pos = []; o = 0
    for i in sorted(cmds):
        c = cmds[i]
        if i not in got: continue
        x = raw[e:c['start']].decode('utf-8'); parts.append(x); o += len(x)
        y = got[i][-1]; pos.append((o, o + len(y), i)); parts.append(y); o += len(y); e = c['stop']
    parts.append(raw[e:].decode('utf-8')); t = ''.join(parts); wr = comp.wrap(t)
    for again in range(4):
        msgs, sec = comp.compile(rel, wr, work, keep=False)
        if msgs[-1]['op'] == 'done': break
        time.sleep(30 + 40 * again)
    done = msgs[-1]; lines = wr.split('\n'); st = [0]
    for l in lines: st.append(st[-1] + len(l) + 1)
    ns = []; k = 0
    for ch in wr: ns.append(k); k += not ch.isspace()
    ns.append(k); nt = []; k = 0
    for ch in t: nt.append(k); k += not ch.isspace()
    nt.append(k); bad = set(); other = 0
    for m in msgs:
        if m['op'] == 'error':
            q = ns[min(st[m['line'] - 1] + m['col'], len(wr))]; h = [i for a, b, i in pos if nt[a] <= q <= nt[b]]
            if h: bad.add(h[-1])
            else: other += 1
        elif m['op'] in ('missing', 'changed') and owner.get(m['name']) in got: bad.add(owner[m['name']])
    b = golf.count(wr)
    print(f"{rel} merge {r} tokens {a0} -> {b} ({a0-b}) errors {done.get('errors')} changed {done.get('changed')} bad {len(bad)} other {other} {sec:.0f}s", flush=True)
    for m in msgs[:4]:
        if m['op'] == 'error': print('    ', m['line'], m['msg'][:200].replace('\n', ' '), flush=True)
    if done['op'] == 'done' and not done['errors'] and not done['changed']:
        open(os.path.join(new, dot), 'w', encoding='utf-8', newline='\n').write(wr); print(f"{rel} GD OK saved {a0-b} of {a0} in {time.time()-t0:.0f}s", flush=True); break
    if not bad: print(f"{rel} GD NOT OK", msgs[:3], flush=True); break
    for i in bad:
        got[i].pop()
        if not got[i]: del got[i]
