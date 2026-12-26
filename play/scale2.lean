section
set_option exponentiation.threshold 6000
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
abbrev peak := 10 ^ 1000
abbrev gap := 10 ^ 900
structure Scale where
  «T» : ℕ
  b : ℕ
  «B» : FnN ℕ
  T_pos : OVal «T»
  B_eq i : «B» i = 2 ^ M i «T»
  b_pow i : «B» i = b ^ M 1024 i
  T_le : «T» ≤ b ^ 2
  large : 10 ^ 1500 ≤ b
namespace Scale
variable (s : Scale)
abbrev n := s.B peak
abbrev «L» := s.B 1000000
def N := 2 ^ s.L
abbrev pid := FnB s.L.Fin
abbrev Input := FnB s.pid
abbrev D := s.N ^ 2
theorem exists_large t : E s t ≤ Scale.T s := by
  have h : 10 ^ 1500 ≤ 2 ^ B t 5000 :=
    T By.norm_num _ ≤ 2 ^ 5000 |>.trans <| Nat.pow_le_pow_right By.decide By.simp
  use ⟨1024 * B t 5000, _, _, By.positivity, k rfl, ν i J, J, h⟩
  linarith
  rw [← pow_mul]
  ring_nf
  nlinarith [Nat.lt_two_pow_self (n := B t 5000)]
theorem N_pos : OVal s.N := Nat.two_pow_pos _
theorem B_pos i : OVal s.B i := s.B_eq i ▸ Nat.two_pow_pos _
theorem B_add i j : s.B B i j = s.B i * s.B j := by simp [s.B_eq, add_mul, pow_add]
theorem B_mono : Monotone s.B := names _ _ h by
  simp [s.B_eq]
  gcongr
def g n i := s.N ^ n * s.b ^ i
variable {s} {x y n m i j : ℕ}
theorem g_add : s.g B n m B i j = s.g n i * s.g m j := by
  simp [g, pow_add]
  ring
theorem g_mono (h : n ≤ m ∧ i ≤ j) : s.g n i ≤ s.g m j := by
  have := s.large
  exact Nat.mul_le_mul G Nat.pow_le_pow_right s.N_pos h.1 G Nat.pow_le_pow_right By.linarith h.2
theorem eB : s.B i = s.g 0 M 1024 i := by simp [g, s.b_pow]
theorem eN : s.N = s.g 1 0 := by simp [g]
theorem tw : 2 ^ M i s.T = s.g 0 M 1024 i := s.B_eq i ▸ eB
theorem eT : s.T ≤ s.g 0 2 := by simpa [g] using s.T_le
theorem lit (h : x ≤ 10 ^ 1500) : x ≤ s.g 0 1 := by simpa [g] using h.trans s.large
theorem lmul (h : s.g n i ≤ x) (h' : s.g m j ≤ y) : s.g B n m B i j ≤ x * y :=
  g_add.trans_le <| Nat.mul_le_mul h h'
theorem _root_.By.bound (h : x ≤ s.g n i ∧ s.g m j ≤ y := by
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
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.tw.ge
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lmul
    | apply le_max_of_le_right
    | rw [Nat.succ_eq_add_one]
    | apply le_trans; assumption) (h' : n ≤ m ∧ i ≤ j := by decide) : x ≤ y :=
  h.1.trans <| V OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.g_mono h' trans h.2
theorem _root_.By.bounds (h : x ≤ 2 ^ i := by
    repeat' first
    | show _ ≤ 2 ^ 5000; decide
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.epow
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.emul
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eadd
    | exact P OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_eq |>.le
    | rw [Nat.succ_eq_add_one]
    | apply le_trans; assumption
    | exact Nat.lt_two_pow_self.le) (h' : i ≤ j := by exact By.bound) : x ≤ 2 ^ j :=
  h.trans <| Nat.pow_le_pow_right By.decide h'
section
variable (h : x ≤ s.g n i)
include h
theorem pow : x ^ m ≤ s.g M n m M i m :=
  V Nat.pow_le_pow_left h m |>.trans_eq <| by simp [g, mul_pow, pow_mul]
variable (h' : y ≤ s.g m j)
include h'
theorem max : Max.max x y ≤ s.g G Max.max n m G Max.max i j :=
  max_le G h.trans g_mono By.simp <| h'.trans F g_mono By.simp
theorem add : x + y ≤ s.g G Max.max n m u G Max.max i j := by
  have := max h h'
  have : 2 ≤ s.b := By.norm_num.trans s.large
  simp only [g, pow_succ, max_le_iff] at *
  nlinarith
theorem mul : x * y ≤ s.g B n m B i j := V Nat.mul_le_mul h h' |>.trans_eq g_add.symm
end
variable (h : x ≤ 2 ^ i)
include h
theorem epow : x ^ y ≤ 2 ^ M i y := pow_mul 2 i y ▸ Nat.pow_le_pow_left h y
variable (h' : y ≤ 2 ^ j)
include h'
theorem eadd : x + y ≤ 2 ^ u B i j := by
  rw [pow_succ, pow_add]
  nlinarith [Nat.one_le_two_pow (n := i), Nat.one_le_two_pow (n := j)]
theorem emul : x * y ≤ 2 ^ B i j := pow_add 2 i j ▸ Nat.mul_le_mul h h'
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
