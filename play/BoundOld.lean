import Mathlib
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
set_option exponentiation.threshold 6000
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
variable {s : Scale} {x y n m i j : ℕ}
opaque b (s : Scale) : ℕ
theorem eB i : s.B i = s.N ^ 0 * s.b ^ (1024 * i) := sorry
theorem eN : s.N = s.N ^ 1 * s.b ^ 0 := by simp
theorem T_le : s.T ≤ s.N ^ 0 * s.b ^ 1 := sorry
theorem lit (h : x ≤ 10 ^ 1500) : x ≤ s.N ^ 0 * s.b ^ 1 := sorry
theorem add (h : x ≤ s.N ^ n * s.b ^ i) (h' : y ≤ s.N ^ m * s.b ^ j) :
    x + y ≤ s.N ^ max n m * s.b ^ (max i j + 1) := sorry
theorem mul (h : x ≤ s.N ^ n * s.b ^ i) (h' : y ≤ s.N ^ m * s.b ^ j) :
    x * y ≤ s.N ^ (n + m) * s.b ^ (i + j) := sorry
theorem lmul (h : s.N ^ n * s.b ^ i ≤ x) (h' : s.N ^ m * s.b ^ j ≤ y) :
    s.N ^ (n + m) * s.b ^ (i + j) ≤ x * y := sorry
theorem pow (h : x ≤ s.N ^ n * s.b ^ i) : x ^ m ≤ s.N ^ (n * m) * s.b ^ (i * m) := sorry
theorem max (h : x ≤ s.N ^ n * s.b ^ i) (h' : y ≤ s.N ^ m * s.b ^ j) :
    Max.max x y ≤ s.N ^ Max.max n m * s.b ^ Max.max i j := sorry
theorem eadd (h : x ≤ 2 ^ i) (h' : y ≤ 2 ^ j) : x + y ≤ 2 ^ (i + j + 1) := sorry
theorem emul (h : x ≤ 2 ^ i) (h' : y ≤ 2 ^ j) : x * y ≤ 2 ^ (i + j) := sorry
theorem epow (h : x ≤ 2 ^ i) : x ^ y ≤ 2 ^ (i * y) := sorry
theorem _root_.By.bound (h : x ≤ s.N ^ n * s.b ^ i ∧ s.N ^ m * s.b ^ j ≤ y := by
    constructor <;> repeat' first
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB _ |>.le
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eB _ |>.ge
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T_le
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lit; decide
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.le
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eN.ge
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.add
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mul
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.lmul
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pow
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.max
    | apply le_max_of_le_right
    | rw [Nat.succ_eq_add_one]
    | apply le_trans; assumption) (h' : n ≤ m ∧ i ≤ j := by decide) : x ≤ y := sorry
theorem _root_.By.bounds (h : x ≤ 2 ^ i := by
    repeat' first
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.eadd
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.emul
    | apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.epow
    | exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_eq _ _ |>.le
    | rw [Nat.succ_eq_add_one]
    | apply le_trans; assumption
    | exact Nat.lt_two_pow_self.le) (h' : i ≤ j := by exact By.bound) : x ≤ 2 ^ j := sorry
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
