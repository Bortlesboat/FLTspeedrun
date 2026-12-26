"""glued.py DIR: places where the counter reads one symbol that Lean reads as two (compared with the record's own text)"""
import collections, os, sys, re
import golf
P = {'}(', ']:', '≤c', '≤r', '≤m', '|_', '→r', '≤s', '<r', '→g', '<m', '<i', '|*', '≤i', '=Q', ',*'}
def places(t): return collections.Counter(s[3] for s in golf.toks(t) if s[3] in P)
if __name__ == '__main__':
    A = collections.Counter(); B = collections.Counter()
    for f in golf.files():
        if f in golf.frozen(): continue
        o = open(golf.PROOF + '/' + f, encoding='utf-8').read(); q = sys.argv[1] + '/' + f.replace('/', '.')
        n = open(q, encoding='utf-8').read() if os.path.exists(q) else o
        a, b = places(o), places(n); A += a; B += b
        if a != b: print(f, dict(a), dict(b))
    print('record', dict(A)); print('mine', dict(B))
