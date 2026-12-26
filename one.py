"""one.py FILES..: plan files and print what is saved"""
import sys, time, named, p2, p3, golf
for rel in sys.argv[1:]:
    t0 = time.time(); F, p1 = p2.load(rel); P = p3.Plan3(F, p1, dict(named=named.named(rel), at=named.with_at())); g = P.run3(); t = P.text3()
    print(rel, golf.count(F.raw.decode('utf-8')) - golf.count(t), g, dict(P.log), len(P.free0), f'{time.time()-t0:.0f}s', flush=True)
