import BoundOld
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
variable {s : Scale} {x y n m i j : ℕ}
abbrev fc (s : Scale) (n : ℕ) := s.B (10 ^ (24 + n))
abbrev aP (x : ℕ) := (x + x + 2) * (x + x + 2) + 1
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
theorem bd_v0 (h : x ≤ s.g n i ∧ s.g m j ≤ y := by
    constructor <;> repeat' first
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB.le
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eT
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lit; decide
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.le
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.tw.le
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.add
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mul
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pow
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.max
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.tw.ge
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lmul
    | apply le_max_of_le_right
    | rw [Nat.succ_eq_add_one]
    | apply le_trans; assumption) (h' : n ≤ m ∧ i ≤ j := by decide) : x ≤ y :=
  h.1.trans <| (g_mono h').trans h.2
theorem bd_v1 (h : x ≤ s.g n i ∧ s.g m j ≤ y := by
    constructor <;> repeat' first
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lit; decide
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB.le
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.le
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eT
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.tw.le
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pow
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mul
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.add
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.max
    | rw [Nat.succ_eq_add_one]
    | apply le_trans; assumption
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.tw.ge
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lmul
    | apply le_max_of_le_right) (h' : n ≤ m ∧ i ≤ j := by decide) : x ≤ y :=
  h.1.trans <| (g_mono h').trans h.2
theorem bd_v2 (h : x ≤ s.g n i ∧ s.g m j ≤ y := by
    constructor <;> repeat' first
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB.le
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lit; decide
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.add
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.le
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.tw.le
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pow
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mul
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.max
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eT
    | rw [Nat.succ_eq_add_one]
    | apply le_trans; assumption
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.tw.ge
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lmul
    | apply le_max_of_le_right) (h' : n ≤ m ∧ i ≤ j := by decide) : x ≤ y :=
  h.1.trans <| (g_mono h').trans h.2
theorem bd_v3 (h : x ≤ s.g n i ∧ s.g m j ≤ y := by
    constructor <;> repeat' first
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB.le
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lit; decide
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.add
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mul
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.le
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.tw.le
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pow
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.max
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eT
    | rw [Nat.succ_eq_add_one]
    | apply le_trans; assumption
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.tw.ge
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lmul
    | apply le_max_of_le_right) (h' : n ≤ m ∧ i ≤ j := by decide) : x ≤ y :=
  h.1.trans <| (g_mono h').trans h.2
#print "g1 v0"
#count_heartbeats in
example (s : Scale) : s.fc 14 + s.fc 14 ≤ s.fc 18 := bd_v0
#print "g1 v1"
#count_heartbeats in
example (s : Scale) : s.fc 14 + s.fc 14 ≤ s.fc 18 := bd_v1
#print "g1 v2"
#count_heartbeats in
example (s : Scale) : s.fc 14 + s.fc 14 ≤ s.fc 18 := bd_v2
#print "g1 v3"
#count_heartbeats in
example (s : Scale) : s.fc 14 + s.fc 14 ≤ s.fc 18 := bd_v3
#print "g2 v0"
#count_heartbeats in
example (s : Scale) : aP (s.fc 14) ≤ s.fc 18 := bd_v0
#print "g2 v1"
#count_heartbeats in
example (s : Scale) : aP (s.fc 14) ≤ s.fc 18 := bd_v1
#print "g2 v2"
#count_heartbeats in
example (s : Scale) : aP (s.fc 14) ≤ s.fc 18 := bd_v2
#print "g2 v3"
#count_heartbeats in
example (s : Scale) : aP (s.fc 14) ≤ s.fc 18 := bd_v3
#print "g3 v0"
#count_heartbeats in
example (s : Scale) : aP (aP (s.fc 14)) ≤ s.fc 18 := bd_v0
#print "g3 v1"
#count_heartbeats in
example (s : Scale) : aP (aP (s.fc 14)) ≤ s.fc 18 := bd_v1
#print "g3 v2"
#count_heartbeats in
example (s : Scale) : aP (aP (s.fc 14)) ≤ s.fc 18 := bd_v2
#print "g3 v3"
#count_heartbeats in
example (s : Scale) : aP (aP (s.fc 14)) ≤ s.fc 18 := bd_v3
#print "g4 v0"
#count_heartbeats in
example (s : Scale) : (s.fc 14 + (s.fc 24 + 7 + 1 + 2) * (s.fc 24 + 5 + 2) + 2) * (s.fc 14 + (s.fc 24 + 8 + 1 + 2) * (s.fc 24 + 9 + 2) + 2) + 1 + (s.fc 14 + (s.fc 14 + s.fc 14 + 2) * (s.fc 14 + s.fc 14 + 2) + 1 + 4 * (s.fc 14 * (s.fc 14 + s.fc 14 + 2) + 1) + 1) < s.fc 28 := bd_v0
#print "g4 v1"
#count_heartbeats in
example (s : Scale) : (s.fc 14 + (s.fc 24 + 7 + 1 + 2) * (s.fc 24 + 5 + 2) + 2) * (s.fc 14 + (s.fc 24 + 8 + 1 + 2) * (s.fc 24 + 9 + 2) + 2) + 1 + (s.fc 14 + (s.fc 14 + s.fc 14 + 2) * (s.fc 14 + s.fc 14 + 2) + 1 + 4 * (s.fc 14 * (s.fc 14 + s.fc 14 + 2) + 1) + 1) < s.fc 28 := bd_v1
#print "g4 v2"
#count_heartbeats in
example (s : Scale) : (s.fc 14 + (s.fc 24 + 7 + 1 + 2) * (s.fc 24 + 5 + 2) + 2) * (s.fc 14 + (s.fc 24 + 8 + 1 + 2) * (s.fc 24 + 9 + 2) + 2) + 1 + (s.fc 14 + (s.fc 14 + s.fc 14 + 2) * (s.fc 14 + s.fc 14 + 2) + 1 + 4 * (s.fc 14 * (s.fc 14 + s.fc 14 + 2) + 1) + 1) < s.fc 28 := bd_v2
#print "g4 v3"
#count_heartbeats in
example (s : Scale) : (s.fc 14 + (s.fc 24 + 7 + 1 + 2) * (s.fc 24 + 5 + 2) + 2) * (s.fc 14 + (s.fc 24 + 8 + 1 + 2) * (s.fc 24 + 9 + 2) + 2) + 1 + (s.fc 14 + (s.fc 14 + s.fc 14 + 2) * (s.fc 14 + s.fc 14 + 2) + 1 + 4 * (s.fc 14 * (s.fc 14 + s.fc 14 + 2) + 1) + 1) < s.fc 28 := bd_v3
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
