import FLT.Terms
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
theorem r_add a b : g.r (a + b) = g.r a * g.r b := by simp [add_mul, exp_add]
theorem r_sub a b : g.r (a - b) = g.r a / g.r b := by simp [sub_mul, exp_sub]
theorem cast_n i : g.n i = g.r i := by
  have : g.r i = ((⌈exp (10 ^ 30)⌉₊ + g) ^ i : ℕ) := by
    simp only [l, Int.cast_natCast, exp_nat_mul, Nat.cast_pow]
    rw [exp_log By.positivity]
  rw [n, this, Nat.floor_natCast]
theorem n_pos i : 0 < g.n i := by
  have := g.cast_n i ▸ g.r_pos i
  exact_mod_cast this
theorem n_mono : Monotone g.n := fun _ _ h => Nat.floor_mono (g.r_strictMono.monotone (by simpa))
theorem big_r x : ∀ᶠ g : OAI.NumberTheory.Beal.Rate in atTop, x ≤ g.r 1 := by
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with g h
  simp [l, exp_log (by positivity : (0 : ℝ) < ⌈exp (10 ^ 30)⌉₊ + g)]
  linarith [Nat.ceil_le.1 h, Nat.cast_nonneg (α := ℝ) ⌈exp (10 ^ 30)⌉₊]
theorem big_n i : ∀ᶠ g : OAI.NumberTheory.Beal.Rate in atTop, i ≤ g.n 1 :=
  (big_r i).mono fun g h => Nat.cast_le.1 (h.trans (g.cast_n 1).ge)
theorem small (h : 0 < x) : ∀ᶠ g : OAI.NumberTheory.Beal.Rate in atTop, g.r (-1) ≤ x :=
  (big_r x⁻¹).mono fun g h' => by simpa [exp_neg] using inv_le_of_inv_le₀ h h'
theorem tendsto_atTop (h : 0 < a) : Tendsto (fun g : OAI.NumberTheory.Beal.Rate => g.r a) atTop atTop :=
  Filter.tendsto_atTop.2 fun x => (big_r x).mono fun g h' => h'.trans (g.r_strictMono.monotone h)
theorem key : 10000000000 * g.l ≤ g.r 2 := by
  have := g.big
  have := add_one_le_exp g.l
  simp [two_mul, exp_add]
  nlinarith
variable {g}
theorem exp_le_r (h : x ≤ -g.r 2) : exp x ≤ g.r (-10000000000) := by simp; linarith [g.key]
theorem r_le_exp (h : g.r 2 ≤ x) : g.r 10000000000 ≤ exp x := by simp; linarith [g.key]
theorem lit (h : x ≤ 10 ^ 30) : x ≤ g.r 1 := by simp; linarith [g.big, add_one_le_exp g.l]
theorem add (hx : x ≤ g.r a) (hy : y ≤ g.r b) : x + y ≤ g.r (max a b + 1) := by
  have := g.r_strictMono.monotone (le_max_left a b)
  have := g.r_strictMono.monotone (le_max_right a b)
  have : 2 ≤ g.r 1 := lit By.norm_num
  rw [r_add]
  nlinarith [g.r_pos (max a b)]
theorem mul (h : 0 ≤ x) (hx : x ≤ g.r a) (hy : y ≤ g.r b) : x * y ≤ g.r (a + b) := by
  rw [r_add]
  gcongr
theorem lmul (hx : g.r a ≤ x) (hy : g.r b ≤ y) : g.r (a + b) ≤ x * y := by
  rw [r_add]
  gcongr
theorem div (hx : x ≤ g.r a) (hy : g.r b ≤ y) : x / y ≤ g.r (a - b) := by
  rw [r_sub]
  gcongr
theorem ldiv (hx : g.r a ≤ x) (hy : y ≤ g.r b) (h : 0 < y) : g.r (a - b) ≤ x / y := by
  rw [r_sub]
  gcongr
theorem sub (hx : x ≤ g.r a) (hy : 0 ≤ y) : x - y ≤ g.r a := by linarith
theorem ladd (hx : g.r a ≤ x) (hy : 0 ≤ y) : g.r a ≤ y + x := by linarith
theorem nat (h : i ≤ g.n j) : i ≤ g.r j := (Nat.cast_le.2 h).trans_eq (g.cast_n j)
theorem lnat (h : g.n j ≤ i) : g.r j ≤ i := (g.cast_n j).ge.trans (Nat.cast_le.2 h)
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
  h.1.trans <| (g.r_strictMono.monotone h').trans h.2
end OAI.NumberTheory.Beal.Rate
end
namespace OAI.NumberTheory.Beal.Rate
variable {g : OAI.NumberTheory.Beal.Rate}
open Real Filter
example : g.r (-10000000000) ≤ g.r (-1000000) := By.rates
example {c x} (h : g.r (-1) ≤ c) (h' : g.r 24000 ≤ √x) : g.r 2 ≤ c * √x := By.rates
example {d U t} (h : d ≤ g.r 12000) (h' : U ≤ g.r 1) (h0 : 0 ≤ d + U) (h'' : g.r 200000 ≤ t) : 4 * (d + U) ≤ t := By.rates
example {d U} (h : d ≤ g.r 12000) (h' : U ≤ g.r 1) : d + U ≤ g.r 500000 := By.rates
example {z t} (h : z ≤ g.r 1) (h'' : g.r 200000 ≤ t) : z ≤ t := By.rates
example : g.r (-500) ≤ 1 := By.rates
example {f : ℕ} {ww WW t} (h : f ≤ g.n 1) (h' : ww ≤ g.r (-900000000)) (h0 : 0 ≤ ww) (h1 : WW ≤ g.r 510000) (h2 : t ≤ g.r 3) (h3 : 0 ≤ WW + t) :
  g.r (-10000000) + f * 2 * ww * (WW + t) ≤ g.r (-1) := By.rates
example : g.r 70000 + g.r 1 + g.r 1 ≤ g.r 71000 := By.rates
example {h EE : ℝ} {c : ℕ} {t} (h1 : h ≤ g.r 12000) (hc : c ≤ g.n 1) (hE : g.r 10000000000 ≤ EE) (ht : t ≤ g.r 1) :
  h * (c * (2 * (3 / EE) * max 0 (g.r 510000 + (t / 2 + t + t)))) ≤ g.r (-10000000) := By.rates
example : g.r (-1000000000) ≤ 1 / 10 := By.rates
example {f ww : ℝ} (h : 2 * f * ww ≤ g.r 600000) : 2 * f * ww * g.r (-2000000) ≤ g.r (-10000) := By.rates
example {f n m : ℕ} {ww : ℝ} (h : f ≤ g.n 1) (h1 : ww ≤ g.r 10) (h2 : n ≤ g.n 510000) (h3 : log m ≤ g.r 1) (h4 : 0 ≤ ww) : 2 * f * (ww + n * log m) ≤ g.r 600000 := By.rates
example {H η n : ℝ} (h : H ≤ g.r 500000) (h1 : η ≤ g.r (-1000000000)) (h2 : 2 * n ≤ g.r 200000000) (h3 : g.r 4500000 ≤ √(2 * n)) (h4 : 0 ≤ η) (h5 : 0 ≤ n) :
  H * (22 * η + 4 * η * (2 * n) + 2 / √(2 * n)) ≤ g.r (-2000000) := By.rates
example {m q : ℕ} (h : 1 ≤ (m : ℝ)) (h1 : g.n 10000000 ≤ q) : g.r 9000000 ≤ 2 * (m * q) := By.rates
example : 3 * (2 * g.r 70000) ≤ g.r 490000 := By.rates
example : g.r 10 + 1 ≤ g.r 11 := By.rates
example : 2 * g.r 510000 ≤ g.r 510001 := By.rates
example {KK JJ : ℕ} {η t s e : ℝ} (h : KK ≤ g.n 1) (h1 : JJ ≤ g.n 12000) (h2 : η ≤ g.r (-1000000000)) (h3 : g.r (-1000000000) ≤ η) (h4 : t ≤ g.r 200000) (h5 : 0 ≤ s) (h6 : 0 ≤ t - s) (h7 : 0 < e)
  (h8 : e ≤ g.r (-10000000000)) (h9 : 0 < η) : g.r (-9000000) * (KK * g.r 600000) + (g.r 6000 + g.r (-9000000)) * g.r 11 ^ 2 + JJ * (6 * η * (t - s)) + g.r 11 * g.r 12000 * g.r 510001 * e / (η ^ 2 / 100) ≤ g.r 7500 := By.rates
example {l x y : ℝ} (h : 0 ≤ l) (h1 : |x| ≤ g.r 1) : (g.r 10000 - l) * g.r 50000 + x ≤ g.r 70000 := By.rates
example {ww LL : ℝ} {n : ℕ} (h : 0 ≤ ww) (h1 : g.n 500000 ≤ n) (h2 : 1 ≤ LL) : g.r 490000 ≤ ww + n * LL := By.rates
example {c f : ℕ} {l h : ℝ} (hc : c ≤ g.n 1) (hf : f ≤ g.n 1) (hl : l ≤ g.r 1) (hh : h ≤ g.r 12000) (h0 : 0 ≤ l) (h1 : 0 ≤ h) :
  c * g.r (-2000) + 2 * l * g.r 12000 * (c * h + f) ≤ g.r 30000 := By.rates
example {f q : ℕ} {l t η v kk : ℝ} (hf : f ≤ g.n 1) (hl : l ≤ g.r 1) (h0 : 0 ≤ l) (hq : g.n 10000000 ≤ q) (ht : t ≤ g.r 200000) (h1 : 0 ≤ t) (h2 : 0 ≤ η) (h3 : η ≤ g.r (-1000000000)) (h4 : g.r (-1) ≤ v) (hk : kk ≤ g.r (-10000000)) (h5 : 0 ≤ kk) :
  f * (l * (g.r 1000000 / q / 2 + t ^ 2 / g.r 1000000 + 2 * η * g.r 1000000) + 6 * η * g.r 1000000) + g.r 1000000 / v * kk ≤ g.r (-10000) := By.rates
end OAI.NumberTheory.Beal.Rate
