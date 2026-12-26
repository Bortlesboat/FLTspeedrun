"""allstart.py: how much longer is every file when the planner writes it unchanged"""
import os, sys, named, p2, p3, golf
from concurrent.futures import ProcessPoolExecutor
def one(rel):
    F, p1 = p2.load(rel); P = p3.Plan3(F, p1, dict(named=named.named(rel), at=named.with_at())); P.steps = False; P.run3(); t = P.text3()
    return rel, golf.count(F.raw.decode('utf-8')), golf.count(t), dict(P.log)
if __name__ == '__main__':
    L = [l.strip() for l in open('files.txt') if l.strip()]; L = [r for r in L if os.path.exists('p1/' + r[:-5].replace('/', '.') + '.p1.json')]
    s = 0
    with ProcessPoolExecutor(int(os.environ.get("NP", "3"))) as ex:
        for rel, a, b, lg in ex.map(one, L): s += b - a; print(f'{rel[-60:]:60s} {a:6d} {b-a:5d}', lg.get('bad at start', ''), flush=True)
    print('sum', s)
