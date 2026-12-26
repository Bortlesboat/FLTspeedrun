"""PerfB.lean: the slow goal of SoupFast with several rule orders"""
S="OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale."
r=dict(eB="exact %seB.le",eT="exact %seT",lit="apply %slit; decide",eN="exact %seN.le",tw="exact %stw.le",add="apply %sadd",mul="apply %smul",pow="apply %spow",max="apply %smax",eB2="exact %seB.ge",eN2="exact %seN.ge",tw2="exact %stw.ge",lmul="apply %slmul",le="apply le_max_of_le_right",suc="rw [Nat.succ_eq_add_one]",ass="apply le_trans; assumption")
r={k:v.replace('%s',S) for k,v in r.items()}
V={ 'v0':'eB eT lit eN tw add mul pow max eB2 eN2 tw2 lmul le suc ass',
    'v1':'lit eB eN eT tw pow mul add max suc ass eB2 eN2 tw2 lmul le',
    'v2':'eB lit add eN tw pow mul max eT suc ass eB2 eN2 tw2 lmul le',
    'v3':'eB2 eN2 eB lit add mul eN tw pow max eT suc ass tw2 lmul le'}
o='''import BoundOld
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
variable {s : Scale} {x y n m i j : ℕ}
abbrev fc (s : Scale) (n : ℕ) := s.B (10 ^ (24 + n))
abbrev aP (x : ℕ) := (x + x + 2) * (x + x + 2) + 1
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
'''
for k,v in V.items():
    o+='theorem bd_%s (h : x ≤ s.g n i ∧ s.g m j ≤ y := by\n    constructor <;> repeat\' first\n%s) (h\' : n ≤ m ∧ i ≤ j := by decide) : x ≤ y :=\n  h.1.trans <| (g_mono h\').trans h.2\n'%(k,'\n'.join('    | '+r[a] for a in v.split()))
G={'g1':'s.fc 14 + s.fc 14 ≤ s.fc 18',
 'g2':'aP (s.fc 14) ≤ s.fc 18',
 'g3':'aP (aP (s.fc 14)) ≤ s.fc 18',
 'g4':'(s.fc 14 + (s.fc 24 + 7 + 1 + 2) * (s.fc 24 + 5 + 2) + 2) * (s.fc 14 + (s.fc 24 + 8 + 1 + 2) * (s.fc 24 + 9 + 2) + 2) + 1 + (s.fc 14 + (s.fc 14 + s.fc 14 + 2) * (s.fc 14 + s.fc 14 + 2) + 1 + 4 * (s.fc 14 * (s.fc 14 + s.fc 14 + 2) + 1) + 1) < s.fc 28'}
for g,t in G.items():
    for k in V: o+='#print "%s %s"\n#count_heartbeats in\nexample (s : Scale) : %s := bd_%s\n'%(g,k,t,k)
o+='end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale\n'
open('PerfB.lean','w',encoding='utf8',newline='\n').write(o)
