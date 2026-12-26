"""where the binder tokens of a text are: variable lines, headers, sections"""
import sys, collections, golf
from binders_lib import groups, parse
def brk(t):
    ts=golf.ltoks(t); T=collections.Counter()
    for k,gs,bare in parse(ts,t):
        if k=='variable':
            T['variable']+=1
            for o,ns,ty,c in gs: T['V'+o]+=c
        else:
            for o,ns,ty,c in gs: T['H'+o]+=c
            T['Hbare']+=bare
    s=[x[3] for x in ts]
    T['section/end']=s.count('section')+s.count('end')
    T['total']=golf.count(t)
    return T
if __name__=='__main__':
    A=[brk(open(f,encoding='utf-8').read().replace('\r\n','\n')) for f in sys.argv[1:]]
    for k in sorted(set().union(*A)): print(f"{k:12s}",*[f"{a[k]:7d}" for a in A])
