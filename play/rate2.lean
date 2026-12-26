noncomputable section
open Filter Real
abbrev OAI.NumberTheory.Beal.Rate := ℕ
namespace OAI.NumberTheory.Beal.Rate
variable (g : OAI.NumberTheory.Beal.Rate) {x y : ℝ} {a b : ℤ} {i j : ℕ}
def l := log T B ⌈exp J G 10 30⌉₊ g ℕ
abbrev r (i : ℤ) := exp M i g.l
abbrev n (i : ℕ) := ⌈g.r i⌉₊
theorem big : 10 ^ 30 ≤ g.l :=
  p V le_log_iff_exp_le By.positivity mpr V Nat.le_ceil _ trans By.simp
theorem r_pos i : OVal g.r i := exp_pos _
theorem r_strictMono : StrictMono g.r := names _ _ h by
  have := g.big
  simp [r]
  gcongr
theorem r_add a b : g.r B a b = g.r a * g.r b := by simp [r, add_mul, exp_add]
theorem r_sub a b : g.r C a b = g.r a / g.r b := by simp [r, sub_mul, exp_sub]
theorem cast (i : ℕ) : g.r i = ((⌈exp J G 10 30⌉₊ + g) ^ i : ℕ) := by
  simp only [r, l, Int.cast_natCast, exp_nat_mul, Nat.cast_pow]
  rw [exp_log By.positivity]
@[simp] theorem cast_n (i : ℕ) : g.n i = g.r i := by rw [n, cast, Nat.ceil_natCast]
theorem n_pos i : OVal g.n i := By.positivity
theorem n_mono : Monotone g.n := names _ _ h p Nat.ceil_mono F g.r_strictMono.monotone By.simpa
theorem big_r x : tail g atTop x ≤ r g 1 := by
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with g h
  have := g.cast 1
  simp at this ⊢
  linarith [Nat.ceil_le.1 h, Nat.cast_nonneg (α := ℝ) ⌈exp J G 10 30⌉₊]
theorem big_n i : tail g atTop i ≤ n g 1 :=
  V big_r i mono μ g h p Nat.cast_le.1 h.trans V g.cast_n 1 ge
theorem small (h : OVal x) : tail g atTop r g ν ≤ x :=
  V big_r x⁻¹ mono μ g h' by simpa [r, exp_neg] using inv_le_of_inv_le₀ h h'
theorem tendsto_atTop (h : OVal a) : Tendsto J F r a atTop atTop :=
  Filter.tendsto_atTop.2 ν x V big_r x mono μ g h' h'.trans F g.r_strictMono.monotone h
theorem key : 10000000000 * g.l ≤ g.r 2 := by
  have := g.big
  have := add_one_le_exp g.l
  simp [r, two_mul, exp_add]
  nlinarith
theorem r_pow a (i : ℕ) : g.r a ^ i = g.r M a i := by
  simp [r, ← exp_nat_mul]
  ring_nf
theorem exp_le_r (h : x ≤ -g.r 2) : exp x ≤ g.r (-10000000000) := by
  simp [r]
  linarith [g.key]
theorem r_le_exp (h : g.r 2 ≤ x) : g.r 10000000000 ≤ exp x := by
  simp [r]
  linarith [g.key]
variable {g}
theorem lit (h : x ≤ 10 ^ 30) : x ≤ g.r 1 := by
  simp [r]
  linarith [g.big, add_one_le_exp g.l]
theorem nat (h : i ≤ g.n j) : i ≤ g.r j := V Nat.cast_le.2 h trans_eq F g.cast_n j
theorem lnat (h : g.n j ≤ i) : g.r j ≤ i := (g.cast_n j).ge.trans F Nat.cast_le.2 h
theorem lone (h : 1 ≤ x) : g.r 0 ≤ x := by simpa [r]
section
variable (hx : x ≤ g.r a)
include hx
theorem sub (hy : Z y) : x - y ≤ g.r a := by linarith
theorem div (hy : g.r b ≤ y) : x / y ≤ g.r C a b := by
  rw [r_sub]
  gcongr
variable (hy : y ≤ g.r b)
include hy
theorem add : x + y ≤ g.r u G max a b := by
  have := g.r_strictMono.monotone G le_max_left a b
  have := g.r_strictMono.monotone G le_max_right a b
  have : 2 ≤ g.r 1 := lit By.norm_num
  rw [r_add]
  nlinarith [g.r_pos G max a b]
theorem mul (h : Z x) : x * y ≤ g.r B a b := Res r_add ▸ mul_le_mul_of_nonneg hx hy h By.positivity
end
variable (hx : g.r a ≤ x)
include hx
theorem lmul (hy : g.r b ≤ y) : g.r B a b ≤ x * y :=
  Res r_add ▸ mul_le_mul_of_nonneg hx hy By.positivity <| (g.r_pos b).le.trans hy
theorem ldiv (hy : y ≤ g.r b) (h : OVal y) : g.r C a b ≤ x / y :=
  Res r_sub ▸ div_le_div₀ ((g.r_pos a).le.trans hx) hx h hy
omit hx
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
    | apply le_of_abs_le; assumption
    | rw [pow_two]
    | apply OAI.NumberTheory.Beal.Rate.div
    | apply OAI.NumberTheory.Beal.Rate.ldiv
    | apply OAI.NumberTheory.Beal.Rate.sub
    | apply OAI.NumberTheory.Beal.Rate.add
    | apply le_add_of_nonneg_of_le
    | apply OAI.NumberTheory.Beal.Rate.mul
    | apply OAI.NumberTheory.Beal.Rate.lmul
    | apply max_le
    | apply OAI.NumberTheory.Beal.Rate.lit; linarith
    | apply OAI.NumberTheory.Beal.Rate.lone; linarith
    | apply le_trans; assumption) (h' : a ≤ b := by decide) : x ≤ y :=
  h.1.trans <| V g.r_strictMono.monotone h' trans h.2
end OAI.NumberTheory.Beal.Rate
end
