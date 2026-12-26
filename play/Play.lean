import FLT.Terms
noncomputable section
open Filter Real
abbrev _root_.OAI.NumberTheory.Beal.Rate := Set.Ici ⌈exp (10 ^ 30)⌉₊
namespace OAI.NumberTheory.Beal.Rate
variable (g : OAI.NumberTheory.Beal.Rate) {x y : ℝ} {a b : ℤ}
def L (a : ℤ) := exp (a * (log g.1 / 1000000))
def r (k : ℤ) := g.L (k * 1000000)
def n (k : ℕ) := ⌊g.r k⌋₊
theorem step : 10 ^ 24 ≤ log g.1 / 1000000 := by
  have := (le_log_iff_exp_le (by have := (exp_pos (10^30)).trans_le (Nat.ceil_le.1 g.2); exact this)).2 (Nat.ceil_le.1 g.2)
  linarith
theorem r_pos k : 0 < g.r k := exp_pos _
theorem L_mono : StrictMono g.L := fun a b h => exp_lt_exp.2 (mul_lt_mul_of_pos_right (Int.cast_lt.2 h) (by linarith [g.step]))
theorem L_add : g.L (a + b) = g.L a * g.L b := by simp [L, add_mul, exp_add]
theorem lit (h : x ≤ 10 ^ 24) : x ≤ g.L 1 := by simp [L]; linarith [g.step, add_one_le_exp (log g.1 / 1000000)]
variable {g}
theorem add (hx : x ≤ g.L a) (hy : y ≤ g.L b) : x + y ≤ g.L (max a b + 1) := by
  have h1 := g.L_mono.monotone (le_max_left a b)
  have h2 := g.L_mono.monotone (le_max_right a b)
  have h3 := g.lit (x := 2) (by norm_num)
  rw [L_add]
  nlinarith [show 0 < g.L (max a b) from exp_pos _]
theorem mul (hx : x ≤ g.L a) (hy : y ≤ g.L b) (h : 0 ≤ x) : x * y ≤ g.L (a + b) := by
  rw [L_add]
  exact (mul_le_mul_of_nonneg_left hy h).trans (mul_le_mul_of_nonneg_right hx (exp_pos _).le)
theorem div (hx : x ≤ g.L a) (hy : g.L b ≤ y) : x / y ≤ g.L (a - b) := by
  have : 0 < g.L b := exp_pos _
  rw [div_le_iff₀ (this.trans_le hy)]
  have h : g.L a = g.L (a - b) * g.L b := by rw [← L_add]; simp
  exact hx.trans (h.le.trans (mul_le_mul_of_nonneg_left hy (exp_pos _).le))
theorem lmul (hx : g.L a ≤ x) (hy : g.L b ≤ y) : g.L (a + b) ≤ x * y := by
  rw [L_add]
  exact mul_le_mul hx hy (exp_pos _).le ((exp_pos _).le.trans hx)
theorem le (hx : x ≤ g.L a) (hy : g.L b ≤ y) (h : a ≤ b := by decide) : x ≤ y :=
  hx.trans ((g.L_mono.monotone h).trans hy)
theorem r_strictMono : StrictMono g.r := fun a b h => g.L_mono (by omega)
theorem r_add (i j) : g.r (i + j) = g.r i * g.r j := by simp [r, add_mul, L_add]
theorem r_zero : g.r 0 = 1 := by simp [r, L]
theorem base_pos : 0 < (g.1 : ℝ) := (exp_pos _).trans_le (Nat.ceil_le.1 g.2)
theorem r_eq (k : ℕ) : g.r k = (g.1 ^ k : ℕ) := by
  rw [r, L]; push_cast; rw [mul_assoc, mul_div_cancel₀ _ (by norm_num), exp_nat_mul, exp_log g.base_pos]
theorem cast_n (k) : (g.n k : ℝ) = g.r k := by rw [n, r_eq, Nat.floor_natCast]
theorem r_pow (i) (k : ℕ) : g.r i ^ k = g.r (i * k) := by simp [r, L, ← exp_nat_mul]; ring_nf
theorem tendsto_atTop {k : ℤ} (h : 0 < k) : Tendsto (fun g : OAI.NumberTheory.Beal.Rate => g.r k) atTop atTop := by
  refine tendsto_atTop_mono (fun g => (?_ : (g.1 : ℝ) ≤ _)) (tendsto_natCast_atTop_atTop.comp (tendsto_comp_val_Ici_atTop.2 tendsto_id))
  have := g.r_eq 1
  simp at this
  exact this ▸ r_strictMono.monotone h
example : g.r (-10000000000) ≤ g.r (-1000000) := le le_rfl le_rfl
example {c x} (h : g.r (-1) ≤ c) (h' : g.r 24000 ≤ x) : g.r 2 ≤ c * x := le le_rfl (lmul h h')
example {d U t} (h : d ≤ g.r 12000) (h' : U ≤ g.r 1) (h'' : g.r 200000 ≤ t) : 4 * (d + U) ≤ t := le (mul (g.lit (by norm_num)) (add h h') (by norm_num)) h''
end OAI.NumberTheory.Beal.Rate
