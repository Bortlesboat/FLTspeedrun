import re
S5=open('scale5.lean',encoding='utf8').read()
N='OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.'
V={'a':S5}
# b: add in the direct form
old="theorem add (h : 2 * Max.max x y ≤ z) : x + y ≤ z := By.omega\n"; assert old in S5
b=S5.replace(old,"")
b=b.replace("theorem mul : x * y ≤","theorem add : x + y ≤ s.g B 0 G Max.max n m B 1 G Max.max i j := by\n  have := max h h'\n  have := lit (s := s) (x := 2) By.decide\n  rw [g_add]\n  nlinarith\ntheorem mul : x * y ≤",1)
V['b']=b
# d: max first
m="    | apply %smax\n"%N; assert m in S5
V['d']=S5.replace(m,"").replace("constructor <;> repeat' first\n","constructor <;> repeat' first\n"+m,1)
V['e']=b.replace(m,"").replace("constructor <;> repeat' first\n","constructor <;> repeat' first\n"+m,1)
# c: b with B and T as fields
c=b.replace("  c : ℕ\n  h : 5000 ≤ c\n","  c : ℕ\n  h : 5000 ≤ c\n  «T» : ℕ\n  «B» : ℕ → ℕ\n  eqT : «T» = 1024 * c\n  B_eq i : «B» i = 2 ^ (i * «T»)\n")
c=c.replace("def «T» := M 1024 s.c\ndef «B» i := 2 ^ M i s.T\n","")
c=c.replace("  unfold «T»\n  linarith [s.h]","  linarith [s.h, s.eqT]").replace("theorem B_pos i : OVal s.B i := Nat.two_pow_pos _","theorem B_pos i : OVal s.B i := s.B_eq i ▸ Nat.two_pow_pos _").replace("  unfold «B»\n  ring","  simp only [s.B_eq]\n  ring").replace("  simp [«B»]\n  gcongr","  simp [s.B_eq]\n  gcongr").replace("  unfold g «B» «T»\n  ring","  simp only [g, s.B_eq, s.eqT]\n  ring")
c=c.replace("theorem eT : s.c ≤ s.g 0 1 := by simpa [g] using Nat.lt_two_pow_self.le","theorem eT : s.T ≤ s.g 0 2 := by\n  rw [s.eqT]\n  have := Nat.lt_two_pow_self (n := s.c)\n  simp [g, two_mul, pow_add]\n  nlinarith [s.h]")
V['c']=c
G={'g1':'s.fc 14 + s.fc 14 ≤ s.fc 18','g2':'aP (s.fc 14) ≤ s.fc 18','g3':'aP (aP (s.fc 14)) ≤ s.fc 18',
 'g4':'(s.fc 14 + (s.fc 24 + 7 + 1 + 2) * (s.fc 24 + 5 + 2) + 2) * (s.fc 14 + (s.fc 24 + 8 + 1 + 2) * (s.fc 24 + 9 + 2) + 2) + 1 + (s.fc 14 + (s.fc 14 + s.fc 14 + 2) * (s.fc 14 + s.fc 14 + 2) + 1 + 4 * (s.fc 14 * (s.fc 14 + s.fc 14 + 2) + 1) + 1) < s.fc 28',
 'g5':'s.T * (s.N + 3) ^ 5 ≤ s.D ^ 3 * s.B 10'}
for k,t in V.items():
    o='import FLT.Terms\n'+t+'''namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
abbrev fc (s : Scale) (n : ℕ) := s.B (10 ^ (24 + n))
abbrev aP (x : ℕ) := (x + x + 2) * (x + x + 2) + 1
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
'''
    for g,x in G.items(): o+='#print "%s %s"\n#count_heartbeats in\nexample (s : Scale) : %s := By.bound\n'%(g,k,x)
    o+='end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale\n'
    open('PerfV%s.lean'%k,'w',encoding='utf8',newline='\n').write(o)
print(sorted(V))
