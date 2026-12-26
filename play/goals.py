"""goals.py: copies of the files that use diag_bound (from ../best3) that print every goal before it"""
import re, os
FILES = ['OAI.M31.lean', 'OAI.M38.lean', 'OAI.M40.lean', 'OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast.lean']
for f in FILES:
    t = open('../best2/' + f, encoding='utf8').read()
    n = len(re.findall(r'\bdiag_bound\b', t))
    t = re.sub(r'(<;>|all_goals)(\s+)diag_bound\b', r'\1\2trace_state <;> DIAGB', t)
    t = re.sub(r'\bdiag_bound\b', 'trace_state; diag_bound', t).replace('DIAGB', 'diag_bound')
    open(f, 'w', encoding='utf8', newline='\n').write(t); print(f, n)
open('files.txt', 'w', newline='\n').write('\n'.join(FILES[:]) + '\n')
