section
open Filter Real
abbrev OAI.NumberTheory.Beal.Rate := ℕ
namespace OAI.NumberTheory.Beal.Rate
variable (g : OAI.NumberTheory.Beal.Rate) {x y : ℝ} {a b : ℤ} {i j : ℕ}
noncomputable def l := log (⌈exp (10 ^ 30)⌉₊ + g : ℕ)
noncomputable abbrev r (i : ℤ) := exp (i * g.l)
noncomputable def n (i : ℕ) := ⌊g.r i⌋₊
theorem big : 10 ^ 30 ≤ g.l :=
  (le_log_iff_exp_le By.positivity).2 <| (Nat.le_ceil _).trans By.simp
theorem r_pos i : 0 < g.r i := exp_pos _
theorem r_strictMono : StrictMono g.r := fun _ _ h => by
  have := g.big
  simp [r]
  gcongr
theorem r_add a b : g.r (a + b) = g.r a * g.r b := by simp [r, add_mul, exp_add]
theorem r_sub a b : g.r (a - b) = g.r a / g.r b := by simp [r, sub_mul, exp_sub]
@[simp] theorem cast_n i : g.n i = g.r i := by
  have : g.r i = ((⌈exp (10 ^ 30)⌉₊ + g) ^ i : ℕ) := by
    simp only [r, l, Int.cast_natCast, exp_nat_mul, Nat.cast_pow]
    rw [exp_log By.positivity]
  rw [n, this, Nat.floor_natCast]
theorem n_pos i : 0 < g.n i := by
  have := g.cast_n i ▸ g.r_pos i
  exact_mod_cast this
theorem n_mono : Monotone g.n := fun _ _ h => Nat.floor_mono (g.r_strictMono.monotone (by simpa))
theorem big_r x : ∀ᶠ g : OAI.NumberTheory.Beal.Rate in atTop, x ≤ g.r 1 := by
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with g h
  simp [r, l, exp_log (by positivity : (0 : ℝ) < ⌈exp (10 ^ 30)⌉₊ + g)]
  linarith [Nat.ceil_le.1 h, Nat.cast_nonneg (α := ℝ) ⌈exp (10 ^ 30)⌉₊]
theorem big_n i : ∀ᶠ g : OAI.NumberTheory.Beal.Rate in atTop, i ≤ g.n 1 :=
  (big_r i).mono fun g h => Nat.cast_le.1 (h.trans (g.cast_n 1).ge)
theorem small (h : 0 < x) : ∀ᶠ g : OAI.NumberTheory.Beal.Rate in atTop, g.r (-1) ≤ x :=
  (big_r x⁻¹).mono fun g h' => by simpa [r, exp_neg] using inv_le_of_inv_le₀ h h'
theorem tendsto_atTop (h : 0 < a) : Tendsto (fun g : OAI.NumberTheory.Beal.Rate => g.r a) atTop atTop :=
  Filter.tendsto_atTop.2 fun x => (big_r x).mono fun g h' => h'.trans (g.r_strictMono.monotone h)
theorem key : 10000000000 * g.l ≤ g.r 2 := by
  have := g.big
  have := add_one_le_exp g.l
  simp [r, two_mul, exp_add]
  nlinarith
theorem r_pow a (i : ℕ) : g.r a ^ i = g.r (a * i) := by
  simp [r, ← exp_nat_mul]
  ring_nf
theorem exp_le_r (h : x ≤ -g.r 2) : exp x ≤ g.r (-10000000000) := by simp [r]; linarith [g.key]
theorem r_le_exp (h : g.r 2 ≤ x) : g.r 10000000000 ≤ exp x := by simp [r]; linarith [g.key]
variable {g}
theorem lit (h : x ≤ 10 ^ 30) : x ≤ g.r 1 := by simp [r]; linarith [g.big, add_one_le_exp g.l]
theorem add (hx : x ≤ g.r a) (hy : y ≤ g.r b) : x + y ≤ g.r (max a b + 1) := by
  have := g.r_strictMono.monotone (le_max_left a b)
  have := g.r_strictMono.monotone (le_max_right a b)
  have : 2 ≤ g.r 1 := lit By.norm_num
  rw [r_add]
  nlinarith [g.r_pos (max a b)]
theorem mul (h : 0 ≤ x) (hx : x ≤ g.r a) (hy : y ≤ g.r b) : x * y ≤ g.r (a + b) := by
  rw [r_add]
  exact mul_le_mul_of_nonneg hx hy h By.positivity
theorem lmul (hx : g.r a ≤ x) (hy : g.r b ≤ y) : g.r (a + b) ≤ x * y := by
  rw [r_add]
  exact mul_le_mul_of_nonneg hx hy By.positivity <| (g.r_pos b).le.trans hy
theorem div (hx : x ≤ g.r a) (hy : g.r b ≤ y) : x / y ≤ g.r (a - b) := by
  rw [r_sub]
  gcongr
theorem ldiv (hx : g.r a ≤ x) (hy : y ≤ g.r b) (h : 0 < y) : g.r (a - b) ≤ x / y := by
  rw [r_sub]
  exact div_le_div₀ ((g.r_pos a).le.trans hx) hx h hy
theorem sub (hx : x ≤ g.r a) (hy : 0 ≤ y) : x - y ≤ g.r a := by linarith
theorem ladd (hx : g.r a ≤ x) (hy : 0 ≤ y) : g.r a ≤ y + x := by linarith
theorem nat (h : i ≤ g.n j) : i ≤ g.r j := (Nat.cast_le.2 h).trans_eq (g.cast_n j)
theorem lnat (h : g.n j ≤ i) : g.r j ≤ i := (g.cast_n j).ge.trans (Nat.cast_le.2 h)
theorem of_abs (h : |x| ≤ g.r a) : x ≤ g.r a := (le_abs_self x).trans h
theorem lone (h : 1 ≤ x) : g.r 0 ≤ x := by simpa [r]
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
  h.1.trans <| (g.r_strictMono.monotone h').trans h.2
end OAI.NumberTheory.Beal.Rate
end
