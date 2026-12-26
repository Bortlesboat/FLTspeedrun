"""mvt.py FILE SECONDS [NAME..]: try the moves of mv.py on some commands of a file and show what happens"""
import json, os, sys, time, collections
import golf, gd, mv, difflib
rel, secs = sys.argv[1], float(sys.argv[2]); only = sys.argv[3:]
t0 = time.time(); q = os.path.join('best', rel.replace('/', '.')); w = golf.Worker(rel, threads=4, path=os.path.abspath(q if os.path.exists(q) else golf.PROOF + '/' + rel))
print('loaded', round(time.time() - t0), 's', len(w.cmds), flush=True)
todo = [c for c in w.cmds if c['consts'] and not c['errs'] and c['proofs']]
if only: todo = [c for c in todo if any(o in c['consts'][0] for o in only)]
else: todo = todo[::max(1, len(todo) // 40)]
bad = 0; T = [0, 0]
for c in todo:
    if time.time() - t0 > secs: break
    cmd = mv.Mv(w, c, c['text'], time.time() + 300)
    if not cmd.ok: print('no base', c['consts'][:1]); continue
    r0 = cmd.render(); same = [x[3] for x in golf.ltoks(r0) if x[3] != ';'] == [x[3] for x in golf.ltoks(c['text']) if x[3] != ';']; f = cmd.full(r0, 0)
    if not same or not f['ok']:
        bad += 1; print('LAYOUT', c['consts'][0], same, str(f.get('err'))[:300]); print(r0[:1500] if bad < 4 else ''); continue
    t = time.time(); n = c['text']
    try: r = cmd.run()
    except Exception as e:
        import traceback; print('problem', c['consts'][0], traceback.format_exc()[-700:]); continue
    a = golf.count(c['text']); b = golf.count(r[0]) if r else a; T[0] += a; T[1] += b
    print(f"{c['consts'][0][-60:]} {a} -> {b} edits {len(cmd.edits)} {time.time()-t:.0f}s", flush=True)
    if r and len(sys.argv) > 3 or (r and a - b >= 12):
        for l in list(difflib.unified_diff(c['text'].split('\n'), r[0].split('\n'), lineterm='', n=0))[2:60]: print('      ', l[:200])
    w.send({'op': 'forget', 'i': c['i']})
print('total', T, T[0] - T[1], 'layout bad', bad, dict(gd.GAIN), 'undone', dict(gd.BAD)); print({k: round(v) for k, v in gd.STAT.items()})
w.close()
