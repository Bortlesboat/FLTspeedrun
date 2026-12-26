import OAI.NumberTheory.Beal.Rate.Tactic
import FLT.Terms
noncomputable section
open Real
namespace OAI.NumberTheory.Beal.Rate
variable {g : OAI.NumberTheory.Beal.Rate} {x y : ℝ} {a b : ℤ}
theorem lit (h : x ≤ 10 ^ 30) : x ≤ g.r 1 := h.trans g.big.le
theorem add (hx : x ≤ g.r a) (hy : y ≤ g.r b) : x + y ≤ g.r (max a b + 1) := by
  have h1 := g.r_strictMono.monotone (le_max_left a b)
  have h2 := g.r_strictMono.monotone (le_max_right a b)
  have h3 : 2 ≤ g.r 1 := lit (by norm_num)
  rw [r_add]
  nlinarith [g.r_pos (max a b)]
theorem mul (h : 0 ≤ x) (hx : x ≤ g.r a) (hy : y ≤ g.r b) : x * y ≤ g.r (a + b) :=
  ((mul_le_mul_of_nonneg_left hy h).trans (mul_le_mul_of_nonneg_right hx (g.r_pos b).le)).trans_eq (g.r_add a b).symm
theorem lmul (hx : g.r a ≤ x) (hy : g.r b ≤ y) : g.r (a + b) ≤ x * y :=
  (g.r_add a b).trans_le (mul_le_mul hx hy (g.r_pos b).le ((g.r_pos a).le.trans hx))
theorem div (hx : x ≤ g.r a) (hy : g.r b ≤ y) : x / y ≤ g.r (a - b) :=
  (div_le_div₀ (g.r_pos a).le hx (g.r_pos b) hy).trans_eq (g.r_sub a b).symm
theorem ldiv (hx : g.r a ≤ x) (hy : y ≤ g.r b) (h : 0 < y) : g.r (a - b) ≤ x / y :=
  (g.r_sub a b).trans_le (div_le_div₀ ((g.r_pos a).le.trans hx) hx h hy)
theorem sub (hx : x ≤ g.r a) (hy : 0 ≤ y) : x - y ≤ g.r a := by linarith
theorem ladd (hx : g.r a ≤ x) (hy : 0 ≤ y) : g.r a ≤ y + x := by linarith
theorem nat {m i : ℕ} (h : m ≤ g.n i) : (m : ℝ) ≤ g.r i := (Nat.cast_le.2 h).trans_eq (g.cast_n i)
theorem lnat {m i : ℕ} (h : g.n i ≤ m) : g.r i ≤ (m : ℝ) := (g.cast_n i).ge.trans (Nat.cast_le.2 h)
theorem of_abs (h : |x| ≤ g.r a) : x ≤ g.r a := (le_abs_self x).trans h
theorem lone (h : 1 ≤ x) : g.r 0 ≤ x := by simpa
theorem _root_.By.rates (h : x ≤ g.r a ∧ g.r b ≤ y := by
    constructor <;> repeat' first
    | exact le_rfl
    | assumption
    | positivity
    | apply OAI.NumberTheory.Beal.Rate.nat; assumption
    | apply OAI.NumberTheory.Beal.Rate.lnat; assumption
    | exact OAI.NumberTheory.Beal.Rate.lnat le_rfl
    | apply Eq.le; assumption
    | apply Eq.ge; assumption
    | apply And.right; assumption
    | apply And.left; assumption
    | apply OAI.NumberTheory.Beal.Rate.of_abs; assumption
    | rw [pow_two]
    | apply OAI.NumberTheory.Beal.Rate.div
    | apply OAI.NumberTheory.Beal.Rate.ldiv
    | apply OAI.NumberTheory.Beal.Rate.sub
    | apply OAI.NumberTheory.Beal.Rate.add
    | apply OAI.NumberTheory.Beal.Rate.ladd
    | apply OAI.NumberTheory.Beal.Rate.mul
    | apply OAI.NumberTheory.Beal.Rate.lmul
    | apply max_le
    | apply OAI.NumberTheory.Beal.Rate.lit; linarith
    | apply OAI.NumberTheory.Beal.Rate.lone; linarith
    | apply le_trans; assumption) (h' : a ≤ b := by decide) : x ≤ y :=
  h.1.trans ((g.r_strictMono.monotone h').trans h.2)
end OAI.NumberTheory.Beal.Rate
