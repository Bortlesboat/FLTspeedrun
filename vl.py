"""vl.py REL A B: variable lines, section commands and headers of the new text between commands A and B"""
import sys, named, p2, p3
rel, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
F, p1 = p2.load(rel); P = p3.Plan3(F, p1, dict(named=named.named(rel), at=named.with_at())); P.run3(); t = P.text3()
w = [(o, i) for o, i in P.where if i is not None]
for k, (o, i) in enumerate(w):
    c = i if i >= 0 else -i - 1
    if a <= c <= b:
        e = w[k + 1][0] if k + 1 < len(w) else len(t); s = t[o:e].strip()
        print(c, '+' if i < 0 else ' ', s[:int(sys.argv[4]) if len(sys.argv) > 4 else 200].replace('\n', ' '))
