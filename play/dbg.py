"""dbg.py OUT line..: SoupFast with a traced version of By.bound at the given lines"""
import re, sys
F='OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast.lean'
S="OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale."
R1=["exact %seB.le","exact %seT","apply %slit; decide","exact %seN.le","exact %stw.le","apply %sadd","apply %smul","apply %spow","apply %smax","exact %seB.ge","exact %seN.ge","exact %stw.ge","apply %slmul","apply le_max_of_le_right","rw [Nat.succ_eq_add_one]","apply le_trans; assumption"]
R2=["apply %seadd","apply %semul","apply %sepow","exact %sB_eq _ _ |>.le","rw [Nat.succ_eq_add_one]","apply le_trans; assumption","exact Nat.lt_two_pow_self.le"]
def rules(R): return ' | '.join('(trace "%d"; %s)'%(i, r.replace('%s',S)) for i,r in enumerate(R))
T1='(apply By.bound; on_goal 1 => (constructor <;> repeat\' first | '+rules(R1)+'); all_goals decide)'
T2='(apply By.bounds; on_goal 1 => (repeat\' first | '+rules(R2)+'); all_goals exact By.bound)'
L=open(F,encoding='utf8').read().split('\n')
for x in map(int,sys.argv[2:]):
    l=L[x-1]
    if re.search(r'^\s*exact By\.bounds\b',l): L[x-1]=l.replace('exact By.bounds',T2)
    elif re.search(r'^\s*exact By\.bound\b',l): L[x-1]=l.replace('exact By.bound',T1)
    else: print('??',x,l); L[x-1]=l.replace('By.bounds','(by '+T2+')') if 'By.bounds' in l else l.replace('By.bound','(by '+T1+')')
open(sys.argv[1],'w',encoding='utf8',newline='\n').write('\n'.join(L))
