"""start.py REL: the unchanged file written by the planner, compared with the old text"""
import sys, difflib, named, p2, p3, golf
rel = sys.argv[1]; F, p1 = p2.load(rel); P = p3.Plan3(F, p1, dict(named=named.named(rel), at=named.with_at())); P.steps = False; P.run3(); t = P.text3(); old = F.raw.decode('utf-8')
print(rel, 'old', golf.count(old), 'start', golf.count(t), 'total', P.total())
for l in difflib.unified_diff(old.split('\n'), t.split('\n'), lineterm='', n=0):
    if l[:2] not in ('--', '++', '@@') : print(l[:190])
