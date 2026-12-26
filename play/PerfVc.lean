import FLT.Terms
section
set_option exponentiation.threshold 6000
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
abbrev peak := 10 ^ 1000
abbrev gap := 10 ^ 900
structure Scale where
  c : ℕ
  h : 5000 ≤ c
  «T» : ℕ
  «B» : ℕ → ℕ
  eqT : «T» = 1024 * c
  B_eq i : «B» i = 2 ^ (i * «T»)
namespace Scale
variable (s : Scale)
abbrev n := s.B peak
abbrev «L» := s.B 1000000
def N := 2 ^ s.L
abbrev pid := FnB s.L.Fin
abbrev Input := FnB s.pid
abbrev D := s.N ^ 2
theorem T_pos : OVal s.T := by
  linarith [s.h, s.eqT]
theorem N_pos : OVal s.N := Nat.two_pow_pos _
theorem B_pos i : OVal s.B i := s.B_eq i ▸ Nat.two_pow_pos _
theorem B_add i j : s.B B i j = s.B i * s.B j := by
  simp only [s.B_eq]
  ring
theorem B_mono : Monotone s.B := names _ _ h by
  simp [s.B_eq]
  gcongr
def g n i := s.N ^ n * 2 ^ M i s.c
variable {s} {x y z n m i j : ℕ}
theorem g_add : s.g B n m B i j = s.g n i * s.g m j := by
  unfold g
  ring
theorem g_mono (h : n ≤ m ∧ i ≤ j) : s.g n i ≤ s.g m j :=
  Nat.mul_le_mul G Nat.pow_le_pow_right s.N_pos h.1 <|
    Nat.pow_le_pow_right By.decide <| Nat.mul_le_mul_right _ h.2
theorem eB : s.B i = s.g 0 M 1024 i := by
  simp only [g, s.B_eq, s.eqT]
  ring
theorem eN : s.N = s.g 1 0 := by simp [g]
theorem eT : s.T ≤ s.g 0 2 := by
  rw [s.eqT]
  have := Nat.lt_two_pow_self (n := s.c)
  simp [g, two_mul, pow_add]
  nlinarith [s.h]
theorem lit (h : x ≤ 2 ^ 5000) : x ≤ s.g 0 1 := by
  simpa [g] using h.trans <| Nat.pow_le_pow_right By.decide s.h
theorem lmul (h : s.g n i ≤ x) (h' : s.g m j ≤ y) : s.g B n m B i j ≤ x * y :=
  g_add.trans_le <| Nat.mul_le_mul h h'
theorem _root_.By.bound (h : x ≤ s.g n i ∧ s.g m j ≤ y := by
    constructor <;> repeat' first
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lit; decide
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB.le
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.le
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eT
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pow
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mul
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.add
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.max
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.ge
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lmul
    | apply le_max_of_le_right
    | rw [Nat.succ_eq_add_one]
    | apply le_trans; assumption) (h' : n ≤ m ∧ i ≤ j := by decide) : x ≤ y :=
  h.1.trans <| V g_mono h' trans h.2
theorem _root_.By.bounds (h : x ≤ 2 ^ i := by
    repeat' first
    | show _ ≤ 2 ^ 5000; decide
    | exact le_rfl
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.epow
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.emul
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eadd
    | rw [Nat.succ_eq_add_one]
    | apply le_trans; assumption
    | exact Nat.lt_two_pow_self.le) (h' : i ≤ j := by exact By.bound) : x ≤ 2 ^ j :=
  h.trans <| Nat.pow_le_pow_right By.decide h'
section
variable (h : x ≤ s.g n i)
include h
theorem pow : x ^ m ≤ s.g M n m M i m :=
  Nat.pow_le_pow_left h m |>.trans_eq <| by
    unfold g
    ring
variable (h' : y ≤ s.g m j)
include h'
theorem max : Max.max x y ≤ s.g G Max.max n m G Max.max i j :=
  max_le w h.trans g_mono By.simp w h'.trans g_mono By.simp
theorem add : x + y ≤ s.g B 0 G Max.max n m B 1 G Max.max i j := by
  have := max h h'
  have := lit (s := s) (x := 2) By.decide
  rw [g_add]
  nlinarith
theorem mul : x * y ≤ s.g B n m B i j := Nat.mul_le_mul h h' |>.trans_eq g_add.symm
end
variable (h : x ≤ 2 ^ i)
include h
theorem epow : x ^ y ≤ 2 ^ M i y := pow_mul 2 i y ▸ Nat.pow_le_pow_left h y
variable (h' : y ≤ 2 ^ j)
include h'
theorem eadd : x + y ≤ 2 ^ u B i j := by
  rw [pow_succ, pow_add]
  nlinarith [i.two_pow_pos, j.two_pow_pos]
theorem emul : x * y ≤ 2 ^ B i j := pow_add 2 i j ▸ Nat.mul_le_mul h h'
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
abbrev fc (s : Scale) (n : ℕ) := s.B (10 ^ (24 + n))
abbrev aP (x : ℕ) := (x + x + 2) * (x + x + 2) + 1
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
#print "g1 c"
#count_heartbeats in
example (s : Scale) : s.fc 14 + s.fc 14 ≤ s.fc 18 := By.bound
#print "g2 c"
#count_heartbeats in
example (s : Scale) : aP (s.fc 14) ≤ s.fc 18 := By.bound
#print "g3 c"
#count_heartbeats in
example (s : Scale) : aP (aP (s.fc 14)) ≤ s.fc 18 := By.bound
#print "g4 c"
#count_heartbeats in
example (s : Scale) : (s.fc 14 + (s.fc 24 + 7 + 1 + 2) * (s.fc 24 + 5 + 2) + 2) * (s.fc 14 + (s.fc 24 + 8 + 1 + 2) * (s.fc 24 + 9 + 2) + 2) + 1 + (s.fc 14 + (s.fc 14 + s.fc 14 + 2) * (s.fc 14 + s.fc 14 + 2) + 1 + 4 * (s.fc 14 * (s.fc 14 + s.fc 14 + 2) + 1) + 1) < s.fc 28 := By.bound
#print "g5 c"
#count_heartbeats in
example (s : Scale) : s.T * (s.N + 3) ^ 5 ≤ s.D ^ 3 * s.B 10 := By.bound
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
