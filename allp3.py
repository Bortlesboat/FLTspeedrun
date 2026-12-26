"""allp3.py: p3 on every file with phase-one data, in 3 processes"""
import os, sys, time, traceback
from concurrent.futures import ProcessPoolExecutor
import golf, p2, p3, named
def one(rel):
    try:
        t0 = time.time(); F, p1 = p2.load(rel); P = p3.Plan3(F, p1, dict(named=named.named(rel), at=named.with_at())); g = P.run3(); t = P.text3()
        a = golf.count(F.raw.decode('utf-8')); b = golf.count(t)
        open('out3/' + rel.replace('/', '.'), 'w', encoding='utf-8', newline='\n').write(t)
        return rel, a, b, g, dict(P.log), time.time() - t0
    except Exception as e:
        return rel, 0, 0, 0, {'ERR': traceback.format_exc()[-700:]}, 0
if __name__ == '__main__':
    os.makedirs('out3', exist_ok=True)
    L = [l.strip() for l in open('files.txt') if l.strip()] if len(sys.argv) < 2 else sys.argv[1:]
    L = [r for r in L if os.path.exists('p1/' + r[:-5].replace('/', '.') + '.p1.json')]
    A = B = 0
    with ProcessPoolExecutor(int(os.environ.get("NP", "3"))) as ex:
        for rel, a, b, g, lg, s in ex.map(one, L):
            A += a; B += b
            print(f'{rel:75s} {a:6d} {b:6d} {a-b:5d} {100*(a-b)/max(a,1):5.1f}% plan {g:5d} {s:4.0f}s', {k: v for k, v in lg.items() if k in ('ERR', 'bad at start', 'name lost', 'unclear argument', 'swapped local names')} or '', flush=True)
    print('total', A, B, A - B)
