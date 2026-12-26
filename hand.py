"""hand.py DIR: the corrections made by hand after the full builds (every one must apply)"""
import os, sys
import golf
d = sys.argv[1]; names = {f.replace('/', '.'): f for f in golf.files()}
EDITS = [
    ('OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close.lean', 'variable (c)\nlemma _root_.Schanuel.Cube.Challenge.wins [Nonempty «S»] :\n    c.Won',
     'lemma _root_.Schanuel.Cube.Challenge.wins [Nonempty «S»] (c : Schanuel.Cube.Challenge «K» «S») :\n    c.Won'),
    ('OAI.M205.lean', '→+* ι[ε]', '→+* ι [ε]'),
]
for f, a, b in EDITS:
    q = d + '/' + f; s = open(q, encoding='utf-8').read()
    if s.count(a) == 1: open(q, 'w', encoding='utf-8', newline='\n').write(s.replace(a, b))
    elif s.count(b) != 1: print('does not apply', f, a[:50])
