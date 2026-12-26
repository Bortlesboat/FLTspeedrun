"""dbg.py FILE OUT line..: FILE with a traced version of By.bound at the given lines"""
import re, sys
S="OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale."
tac=open('bound_tac.txt.new',encoding='utf8').read()
def rules(s): return [x.strip() for x in s.split('\n    | ')[1:]]
a,b=tac.split('theorem _root_.By.bounds'); a=a[:a.index(" (h' : n ≤ m")]; b=b[:b.index(" (h' : i ≤ j")]
R1=rules(a); R2=rules(b); R1[-1]=R1[-1].rstrip(')'); R2[-1]=R2[-1].rstrip(')')
def tr(R): return ' | '.join('(trace "%d"; %s)'%(i, r) for i,r in enumerate(R))
T1='(apply By.bound; on_goal 1 => (constructor <;> repeat\' first | '+tr(R1)+'); all_goals decide)'
T2='(apply By.bounds; on_goal 1 => (repeat\' (first | '+tr(R2)+')); trace "BOUNDS OK"; all_goals '+T1.replace("repeat' first","repeat' first")+')'
L=open(sys.argv[1],encoding='utf8').read().split('\n')
for x in map(int,sys.argv[3:]):
    l=L[x-1]
    if re.search(r'^\s*exact By\.bounds\b',l): L[x-1]=l.replace('exact By.bounds',T2)
    elif re.search(r'^\s*exact By\.bound\b',l): L[x-1]=l.replace('exact By.bound',T1)
    else: print('??',x,l); L[x-1]=l.replace('By.bounds','(by '+T2+')') if 'By.bounds' in l else l.replace('By.bound','(by '+T1+')')
open(sys.argv[2],'w',encoding='utf8',newline='\n').write('\n'.join(L))
