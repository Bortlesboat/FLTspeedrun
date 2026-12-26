section
set_option exponentiation.threshold 6000
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
abbrev peak := 10 ^ 1000
abbrev gap := 10 ^ 900
structure Scale where
  «T» : ℕ
  b : ℕ
  «B» : ℕ → ℕ
  T_pos : 0 < «T»
  B_eq i : «B» i = 2 ^ (i * «T»)
  b_pow i : «B» i = b ^ (1024 * i)
  T_le : «T» ≤ b
  large : 10 ^ 1500 ≤ b
namespace Scale
variable (s : Scale)
abbrev n := s.B peak
abbrev «L» := s.B 1000000
def N := 2 ^ s.L
abbrev pid := Fin s.L → Bool
abbrev Input := s.pid → Bool
abbrev D := s.N ^ 2
theorem exists_large t : ∃ s : Scale, t ≤ s.T := by
  use ⟨1024 * (2 * (t + 5000)), 2 ^ (2 * (t + 5000)), _, By.positivity, fun _ => rfl, fun i => ?_, ?_, ?_⟩
  · grind
  · rw [← pow_mul]
    ring_nf
  · have := Nat.lt_two_pow_self (n := t + 5000)
    have : 2 ^ 11 ≤ 2 ^ (t + 5000) := Nat.pow_le_pow_right By.decide By.linarith
    rw [two_mul, pow_add]
    nlinarith
  · exact le_trans (by norm_num : _ ≤ 2 ^ 5000) (Nat.pow_le_pow_right By.decide By.linarith)
theorem N_pos : 0 < s.N := by unfold N; positivity
theorem B_pos i : 0 < s.B i := by rw [s.B_eq]; positivity
theorem B_add i j : s.B (i + j) = s.B i * s.B j := by simp [s.B_eq, add_mul, pow_add]
theorem B_mono : Monotone s.B := fun _ _ h => by simp [s.B_eq]; gcongr
def g n i := s.N ^ n * s.b ^ i
variable {s} {x y n m i j : ℕ}
theorem g_add : s.g (n + m) (i + j) = s.g n i * s.g m j := by simp [g, pow_add]; ring
theorem g_mono (h : n ≤ m ∧ i ≤ j) : s.g n i ≤ s.g m j := by
  have := s.large
  exact Nat.mul_le_mul (Nat.pow_le_pow_right s.N_pos h.1) (Nat.pow_le_pow_right (by linarith) h.2)
theorem eB : s.B i = s.g 0 (1024 * i) := by simp [g, s.b_pow]
theorem eN : s.N = s.g 1 0 := by simp [g]
theorem tw : 2 ^ (i * s.T) = s.g 0 (1024 * i) := s.B_eq i ▸ eB
theorem eT : s.T ≤ s.g 0 1 := by simpa [g] using s.T_le
theorem lit (h : x ≤ 10 ^ 1500) : x ≤ s.g 0 1 := by simpa [g] using h.trans s.large
theorem add (h : x ≤ s.g n i) (h' : y ≤ s.g m j) : x + y ≤ s.g (max n m) (max i j + 1) := by
  have := h.trans (g_mono (m := max n m) (j := max i j) By.simp)
  have := h'.trans (g_mono (m := max n m) (j := max i j) By.simp)
  have : 2 ≤ s.b := le_trans By.norm_num s.large
  simp only [g, pow_succ] at *
  nlinarith
theorem mul (h : x ≤ s.g n i) (h' : y ≤ s.g m j) : x * y ≤ s.g (n + m) (i + j) :=
  (Nat.mul_le_mul h h').trans_eq g_add.symm
theorem lmul (h : s.g n i ≤ x) (h' : s.g m j ≤ y) : s.g (n + m) (i + j) ≤ x * y :=
  g_add.trans_le (Nat.mul_le_mul h h')
theorem pow (h : x ≤ s.g n i) : x ^ m ≤ s.g (n * m) (i * m) :=
  (Nat.pow_le_pow_left h m).trans_eq (by simp [g, mul_pow, pow_mul])
theorem max (h : x ≤ s.g n i) (h' : y ≤ s.g m j) : Max.max x y ≤ s.g (Max.max n m) (Max.max i j) :=
  max_le (h.trans (g_mono By.simp)) (h'.trans (g_mono By.simp))
theorem eadd (h : x ≤ 2 ^ i) (h' : y ≤ 2 ^ j) : x + y ≤ 2 ^ (i + j + 1) := by
  rw [pow_succ, pow_add]
  nlinarith [Nat.one_le_two_pow (n := i), Nat.one_le_two_pow (n := j)]
theorem emul (h : x ≤ 2 ^ i) (h' : y ≤ 2 ^ j) : x * y ≤ 2 ^ (i + j) :=
  pow_add 2 i j ▸ Nat.mul_le_mul h h'
theorem epow (h : x ≤ 2 ^ i) : x ^ y ≤ 2 ^ (i * y) := pow_mul 2 i y ▸ Nat.pow_le_pow_left h y
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
