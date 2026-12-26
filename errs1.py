"""errs1.py DIR FILE [N]: the first errors of a file of DIR on this machine's library"""
import os, sys, golf
d, rel = sys.argv[1], sys.argv[2]; n = int(sys.argv[3]) if len(sys.argv) > 3 else 6
src = os.path.join(d, rel.replace('/', '.'))
w = golf.Worker(rel, threads=4, path=os.path.abspath(src if os.path.exists(src) else os.path.join(golf.PROOF, rel)))
b = [c for c in w.cmds if c['errs']]; print(rel, len(w.cmds), 'commands', len(b), 'with errors')
for c in b[:n]: print('--', c['i'], c['consts'][:1], ' '.join(c['text'].split())[:200], '\n     ', str(c['errs'])[:500], flush=True)
w.close()
