import FLT.Terms
noncomputable section
open Filter Real
abbrev _root_.OAI.NumberTheory.Beal.Rate := ℕ
namespace OAI.NumberTheory.Beal.Rate
variable (g : OAI.NumberTheory.Beal.Rate) {x y : ℝ} {a b : ℤ}
def l := log (⌈exp (10 ^ 30)⌉₊ + g : ℕ)
abbrev r (i : ℤ) := exp (i * g.l)
def n (i : ℕ) := Nat.floor (g.r i)
theorem big : 10 ^ 30 ≤ g.l := (le_log_iff_exp_le (by positivity)).2 ((Nat.le_ceil _).trans (by simp))
theorem r_pos i : 0 < g.r i := exp_pos _
theorem r_strictMono : StrictMono g.r := fun a b h => exp_lt_exp.2 (mul_lt_mul_of_pos_right (Int.cast_lt.2 h) (by linarith [g.big]))
theorem r_add a b : g.r (a + b) = g.r a * g.r b := by simp [r, add_mul, exp_add]
theorem r_sub a b : g.r (a - b) = g.r a / g.r b := by simp [r, sub_mul, exp_sub]
theorem r_pow (i) (j : ℕ) : g.r i ^ j = g.r (i * j) := by simp [r, ← exp_nat_mul]; ring_nf
theorem r_nat (i : ℕ) : g.r i = ((⌈exp (10 ^ 30)⌉₊ + g) ^ i : ℕ) := by
  simp only [r, l, Int.cast_natCast, exp_nat_mul, Nat.cast_pow]; rw [exp_log (by positivity)]
@[simp] theorem cast_n i : (g.n i : ℝ) = g.r i := by rw [n, r_nat, Nat.floor_natCast]
theorem big_r x : ∀ᶠ g : OAI.NumberTheory.Beal.Rate in atTop, x ≤ g.r 1 := by
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with g h
  have := g.r_nat 1
  simp at this h
  simp [this]; linarith [Nat.cast_nonneg (α := ℝ) ⌈exp (10 ^ 30)⌉₊]
theorem big_n (x : ℕ) : ∀ᶠ g : OAI.NumberTheory.Beal.Rate in atTop, x ≤ g.n 1 := (big_r x).mono fun g h => by
  exact Nat.cast_le.1 (h.trans (g.cast_n 1).ge)
theorem small (h : 0 < x) : ∀ᶠ g : OAI.NumberTheory.Beal.Rate in atTop, g.r (-1) ≤ x := (big_r x⁻¹).mono fun g h' => by
  simpa [r, exp_neg] using inv_le_of_inv_le₀ h h'
theorem tendsto_atTop {i : ℤ} (h : 0 < i) : Tendsto (fun g : OAI.NumberTheory.Beal.Rate => g.r i) atTop atTop :=
  Filter.tendsto_atTop.2 fun x => (big_r x).mono fun g h' => h'.trans (g.r_strictMono.monotone h)
theorem key : 10000000000 * g.l ≤ g.r 2 := by
  have := add_one_le_exp g.l
  simp [r, two_mul, exp_add]; nlinarith [g.big]
variable {g}
theorem exp_le_r (h : x ≤ -g.r 2) : exp x ≤ g.r (-10000000000) := exp_le_exp.2 (by push_cast; linarith [g.key])
theorem r_le_exp (h : g.r 2 ≤ x) : g.r 10000000000 ≤ exp x := exp_le_exp.2 (by push_cast; linarith [g.key])
theorem lit (h : x ≤ 10 ^ 30) : x ≤ g.r 1 := by simp [r]; linarith [g.big, add_one_le_exp g.l]
theorem add (hx : x ≤ g.r a) (hy : y ≤ g.r b) : x + y ≤ g.r (max a b + 1) := by
  have h1 := g.r_strictMono.monotone (le_max_left a b)
  have h2 := g.r_strictMono.monotone (le_max_right a b)
  have h3 : 2 ≤ g.r 1 := lit (by norm_num)
  rw [r_add]
  nlinarith [g.r_pos (max a b)]
theorem mul (hx : x ≤ g.r a) (hy : y ≤ g.r b) (h : 0 ≤ y) : x * y ≤ g.r (a + b) :=
  (mul_le_mul hx hy h (g.r_pos a).le).trans_eq (g.r_add a b).symm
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
theorem lone (h : 1 ≤ x) : g.r 0 ≤ x := by simpa [r]
theorem le (h : x ≤ g.r a ∧ g.r b ≤ y := by
    constructor <;> repeat' first
    | assumption
    | exact le_rfl
    | positivity
    | apply nat; assumption
    | apply lnat; assumption
    | apply of_abs; assumption
    | exact lit (by norm_num)
    | exact lone (by norm_num)
    | apply lone; assumption
    | apply add
    | apply mul
    | apply div
    | apply sub
    | apply lmul
    | apply ladd
    | apply ldiv
    | rw [pow_two]
    | apply max_le) (h' : a ≤ b := by decide) : x ≤ y :=
  h.1.trans ((g.r_strictMono.monotone h').trans h.2)
example : g.r (-10000000000) ≤ g.r (-1000000) := le
example {c x} (h : g.r (-1) ≤ c) (h' : g.r 24000 ≤ √x) : g.r 2 ≤ c * √x := le
example {d U t} (h : d ≤ g.r 12000) (h' : U ≤ g.r 1) (h0 : 0 ≤ d + U) (h'' : g.r 200000 ≤ t) : 4 * (d + U) ≤ t := le
example {d U} (h : d ≤ g.r 12000) (h' : U ≤ g.r 1) : d + U ≤ g.r 500000 := le
example {z t} (h : z ≤ g.r 1) (h'' : g.r 200000 ≤ t) : z ≤ t := le
example : g.r (-500) ≤ 1 := le
example {f : ℕ} {w W t} (h : f ≤ g.n 1) (h' : w ≤ g.r (-900000000)) (h0 : 0 ≤ w) (h1 : W ≤ g.r 510000) (h2 : t ≤ g.r 3) (h3 : 0 ≤ W + t) :
  g.r (-10000000) + f * 2 * w * (W + t) ≤ g.r (-1) := le
example : g.r 70000 + g.r 1 + g.r 1 ≤ g.r 71000 := le
example {h E : ℝ} {c : ℕ} {t} (h1 : h ≤ g.r 12000) (hc : c ≤ g.n 1) (hE : g.r 10000000000 ≤ E) (ht : t ≤ g.r 1) :
  h * (c * (2 * (3 / E) * max 0 (g.r 510000 + (t / 2 + t + t)))) ≤ g.r (-10000000) := le
example : g.r (-1000000000) ≤ 1 / 10 := le
example {f w : ℝ} (h : 2 * f * w ≤ g.r 600000) : 2 * f * w * g.r (-2000000) ≤ g.r (-10000) := le
example {f n m : ℕ} {w : ℝ} (h : f ≤ g.n 1) (h1 : w ≤ g.r 10) (h2 : n ≤ g.n 510000) (h3 : log m ≤ g.r 1) (h4 : 0 ≤ w) : 2 * f * (w + n * log m) ≤ g.r 600000 := le
example {H η n : ℝ} (h : H ≤ g.r 500000) (h1 : η ≤ g.r (-1000000000)) (h2 : 2 * n ≤ g.r 200000000) (h3 : g.r 4500000 ≤ √(2 * n)) (h4 : 0 ≤ η) (h5 : 0 ≤ n) :
  H * (22 * η + 4 * η * (2 * n) + 2 / √(2 * n)) ≤ g.r (-2000000) := le
example {m q : ℕ} (h : 1 ≤ (m : ℝ)) (h1 : g.n 10000000 ≤ q) : g.r 9000000 ≤ 2 * (m * q) := le
example : 3 * (2 * g.r 70000) ≤ g.r 490000 := le
example : g.r 10 + 1 ≤ g.r 11 := le
example : 2 * g.r 510000 ≤ g.r 510001 := le
example {K J : ℕ} {η t s e : ℝ} (h : K ≤ g.n 1) (h1 : J ≤ g.n 12000) (h2 : η ≤ g.r (-1000000000)) (h3 : g.r (-1000000000) ≤ η) (h4 : t ≤ g.r 200000) (h5 : 0 ≤ s) (h6 : 0 ≤ t - s) (h7 : 0 < e)
  (h8 : e ≤ g.r (-10000000000)) (h9 : 0 < η) : g.r (-9000000) * (K * g.r 600000) + (g.r 6000 + g.r (-9000000)) * g.r 11 ^ 2 + J * (6 * η * (t - s)) + g.r 11 * g.r 12000 * g.r 510001 * e / (η ^ 2 / 100) ≤ g.r 7500 := le
example {l x y : ℝ} (h : 0 ≤ l) (h1 : |x| ≤ g.r 1) : (g.r 10000 - l) * g.r 50000 + x ≤ g.r 70000 := le
example {w L : ℝ} {n : ℕ} (h : 0 ≤ w) (h1 : g.n 500000 ≤ n) (h2 : 1 ≤ L) : g.r 490000 ≤ w + n * L := le
example {c f : ℕ} {l h : ℝ} (hc : c ≤ g.n 1) (hf : f ≤ g.n 1) (hl : l ≤ g.r 1) (hh : h ≤ g.r 12000) (h0 : 0 ≤ l) (h1 : 0 ≤ h) :
  c * g.r (-2000) + 2 * l * g.r 12000 * (c * h + f) ≤ g.r 30000 := le
example {f q : ℕ} {l t η v k : ℝ} (hf : f ≤ g.n 1) (hl : l ≤ g.r 1) (h0 : 0 ≤ l) (hq : g.n 10000000 ≤ q) (ht : t ≤ g.r 200000) (h1 : 0 ≤ t) (h2 : 0 ≤ η) (h3 : η ≤ g.r (-1000000000)) (h4 : g.r (-1) ≤ v) (hk : k ≤ g.r (-10000000)) (h5 : 0 ≤ k) :
  f * (l * (g.r 1000000 / q / 2 + t ^ 2 / g.r 1000000 + 2 * η * g.r 1000000) + 6 * η * g.r 1000000) + g.r 1000000 / v * k ≤ g.r (-10000) := le
end OAI.NumberTheory.Beal.Rate
