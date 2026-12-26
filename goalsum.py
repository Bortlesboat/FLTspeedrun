"""goalsum.py: the first goal after every '@' (one per diag_bound call), short, with hypotheses that are inequalities"""
import re, sys
first = False
for f in sys.argv[1:]:
    L = open('loc/goals/' + f + '.txt', encoding='utf8').read().split('\n'); i = 0; print('=====', f)
    seen = set(); at = '?'
    while i < len(L):
        if L[i].startswith('@'): at = L[i][2:].strip(); first = True
        if L[i].startswith('⊢') and first:
            g = L[i][2:]; i += 1
            while i < len(L) and L[i].startswith((' ', '\t')): g += ' ' + L[i].strip(); i += 1
            first = False; print(at, g[:420]); continue
        i += 1
