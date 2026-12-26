import Mathlib
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
set_option exponentiation.threshold 6000
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
opaque b (s : Scale) : ℕ
def g (s : Scale) (n i : ℕ) := s.N ^ n * s.b ^ i
variable {s : Scale} {x y n m i j : ℕ}
theorem g_add : s.g (n + m) (i + j) = s.g n i * s.g m j := sorry
theorem g_mono (h : n ≤ m ∧ i ≤ j) : s.g n i ≤ s.g m j := sorry
theorem eB : s.B i = s.g 0 (1024 * i) := sorry
theorem tw : 2 ^ (i * s.T) = s.g 0 (1024 * i) := sorry
theorem eN : s.N = s.g 1 0 := sorry
theorem eT : s.T ≤ s.g 0 1 := sorry
theorem lit (h : x ≤ 10 ^ 1500) : x ≤ s.g 0 1 := sorry
theorem add (h : x ≤ s.g n i) (h' : y ≤ s.g m j) : x + y ≤ s.g (max n m) (max i j + 1) := sorry
theorem mul (h : x ≤ s.g n i) (h' : y ≤ s.g m j) : x * y ≤ s.g (n + m) (i + j) := sorry
theorem lmul (h : s.g n i ≤ x) (h' : s.g m j ≤ y) : s.g (n + m) (i + j) ≤ x * y := sorry
theorem pow (h : x ≤ s.g n i) : x ^ m ≤ s.g (n * m) (i * m) := sorry
theorem max (h : x ≤ s.g n i) (h' : y ≤ s.g m j) : Max.max x y ≤ s.g (Max.max n m) (Max.max i j) := sorry
theorem eadd (h : x ≤ 2 ^ i) (h' : y ≤ 2 ^ j) : x + y ≤ 2 ^ (i + j + 1) := sorry
theorem emul (h : x ≤ 2 ^ i) (h' : y ≤ 2 ^ j) : x * y ≤ 2 ^ (i + j) := sorry
theorem epow (h : x ≤ 2 ^ i) : x ^ y ≤ 2 ^ (i * y) := sorry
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
  h.1.trans <| (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.g_mono h').trans h.2
theorem _root_.By.bounds (h : x ≤ 2 ^ i := by
    repeat' first
    | show _ ≤ 2 ^ 5000; decide
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.epow
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.emul
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eadd
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_eq _ _ |>.le
    | rw [Nat.succ_eq_add_one]
    | apply le_trans; assumption
    | exact Nat.lt_two_pow_self.le) (h' : i ≤ j := by exact By.bound) : x ≤ 2 ^ j :=
  h.trans <| Nat.pow_le_pow_right (by decide) h'
example (s : Scale) : 3 * (1 + s.B (10 ^ 610) + 1 + s.L) + 5 ≤ s.B (10 ^ 612) := By.bound
example (s : Scale) : 3 * (1 + s.B (10 ^ 610) + 1 + s.L) + 5 < s.B (10 ^ 612) := By.bound
example (s : Scale) : s.B 5 + s.B 5 + 3 ≤ s.B 5 * s.B 1 := By.bound
example (s : Scale) : s.N * s.B 5 + 2 ≤ s.N * s.B 5 * s.B 1 := By.bound
example (s : Scale) : s.D + 1 ≤ 2 ^ s.B (10 ^ 9) := By.bounds
example (s : Scale) : s.D + 1 < 2 ^ s.B (10 ^ 9) := By.bounds
example (s : Scale) (h : x ≤ s.T) : x * 5 + 1 ≤ s.B 1 := By.bound
example (s : Scale) : s.B (10 ^ 960) * 2 ^ s.B 10100 ≤ 2 ^ s.B 19999 := By.bounds
example (s : Scale) (h : n ≤ s.T) (h' : m ≤ s.T) : (n + 2) ^ s.T * 2 ^ ((m + 50) * s.T) ≤ 2 ^ s.B 1 := By.bounds
example (s : Scale) (h : x ≤ s.N * s.B 7) : (x + 1) * (1 + 7) + (s.N * 2 + x * 2) ≤ s.N * s.B (10 ^ 900) := By.bound
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
