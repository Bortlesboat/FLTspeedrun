E['OAI.M147.lean'] = [
("have : g.r _ ≤ exp F g.r 49000 := g.r_le_exp <| by rates rates [ hr.h_le]",
 "have : g.r _ ≤ exp F g.r 49000 := g.r_le_exp By.rates\n  have := hr.h_le\n  have := S.h_nonneg\n  exact By.rates"),
("apply not_lt.mpr <| (Echo.mem_primes.mp hv).1.trans h rates : tail g",
 "apply not_lt.mpr <| (Echo.mem_primes.mp hv).1.trans h\n        exact g.r_strictMono By.decide : tail g"),
("have : g.r 24000 ≤ √ F g.r 48000 apply Real.le_sqrt_of_sq_le rates",
 "have : g.r 24000 ≤ √ F g.r 48000 := Real.le_sqrt_of_sq_le By.rates"),
("exact (g.exp_le_r <| by rates [this.trans hx.sqrt_le_sqrt]).trans <| by rates : ∀ᶠ g",
 "exact (g.exp_le_r <| by\n          have := this.trans hx.sqrt_le_sqrt\n          linarith [(By.rates : g.r 2 ≤ c * √x)]).trans By.rates : ∀ᶠ g"),
("· refine ⟨J, hm, hM, J T hr.d_bounds, E x, E x, hr.len, J, J⟩ rates [hr.q_lo] all_goals try rates [hr.d_bounds x,hr.top] all_goals rates [hr.top]",
 "· have := hr.top\n    refine ⟨hr.q_pos, hm, hM, J T hr.d_bounds, E x, E x, hr.len, J, J⟩\n    all_goals try have := hr.d_bounds x\n    all_goals exact By.rates"),
("have : F ε := by rates", "have : F ε := By.rates"),
("constructor <;> rates [hr.top, hr.eta, S.h_nonneg, hr.h_le]",
 "rw [hr.top, hr.eta]\n  have := S.h_nonneg\n  have := hr.h_le\n  use By.positivity, By.rates"),
("refine ⟨hold.trans <| by rates, J, μ v hv by rates [this, hr.top, hchange v hv], _, hdis, J⟩",
 """refine ⟨hold.trans By.rates, J, μ v hv by
    have := z.low_pos
    have := abs_le'.mp <| hchange v hv
    rw [hr.top]
    linarith [(By.rates : S.margin g * z.low + z.low / g.r 200000 * (-z.change v - ε) ≤ ε)], _, hdis, J⟩"""),
("linear_combination (by rates [S.P.angle.leaf_width_sub s₁.band, hr.eta, hr.avg_width_le] : g.r L",
 """linear_combination (by
      let mk _ h := S.P.angle.leaf_width_sub s₁.band
      have := hr.eta
      have := h.trans (By.rates : _ ≤ g.r L 900000000)
      have := hr.avg_width_le
      exact By.rates : g.r L"""),
("le_of_abs_le hc _ F g.r 71000 le_rfl <| by rates", "le_of_abs_le hc _ F g.r 71000 le_rfl By.rates"),
("apply le_trans _ eK ha.sub_le_sub_right rates", "apply (le_sub_iff_add_le.mpr By.rates).trans eK ha.sub_le_sub_right"),
("apply X add_le_add F hb.add_le_add hlog hlen trans rates", "apply X add_le_add F hb.add_le_add hlog hlen trans\n    exact By.rates"),
("linear_combination (by rates [hr.h_le] : 4 *", "linear_combination (by\n    have := hr.h_le\n    have := S.h_nonneg\n    have := s₁.band.width_pos\n    have := s₁.band.pos\n    exact By.rates : 4 *"),
]
E['OAI.M147.lean'] += [("OAI.NumberTheory.Beal.Rate.big_r s₁.band.hi.log, OAI.NumberTheory.Beal.Rate.big_r _,", "OAI.NumberTheory.Beal.Rate.big_r s₁.band.hi.log, OAI.NumberTheory.Beal.Rate.big_r (-s₁.band.lo.log),")]
E['OAI.M264.lean'] = [
("have : g.r 1 ≤ g.r 100000000 rates", "have : g.r 1 ≤ g.r 100000000 := By.rates"),
("hw.trans <| by rates let", "hw.trans (By.rates : _ ≤ g.r 10)\n    let"),
("have hR : 1 ≤ «R» := by rates", "have hR' : «C» + «B» ≤ «R» := hc.trans this\n    have hR : 1 ≤ «R» := By.rates"),
("have hd σ := hE.choose_spec σ R he.trans this have hR' : «C» + «B» ≤ «R» := hc.trans this", "have hd σ := hE.choose_spec σ R he.trans this"),
("(by rates [hq] : T P.q ℝ", "(By.rates : T P.q ℝ"),
("R g.r_le_exp <| by rates", "R g.r_le_exp By.rates"),
("unfold OAI.NumberTheory.Beal.Rate.ρ rates have gain", "unfold OAI.NumberTheory.Beal.Rate.ρ\n  rw [mul_comm]\n  exact By.rates\n  have gain"),
("apply le_sqrt_of_sq_le rates rates have total", "apply le_sqrt_of_sq_le\n  rw [g.r_pow]\n  exact By.rates\n  have := P.angle.pos\n  exact By.rates\n  have total"),
("rates [hs.q_lo, show 1 ≤ P.L.m i from P.L.pos i] simp rates [hs.q_hi, hs.m_le i]",
 "have := Nat.one_le_cast (α := ℝ) |>.mpr <| P.L.pos i\n  cases hs\n  exact By.rates\n  simp\n  have := hs.m_le i\n  cases hs\n  exact By.rates"),
("rates [hs.width_zero, hs.log_le, hs.degree]", "cases hs\n        exact By.rates"),
("have : t ≤ g.r 500000 := by rates", "have : t ≤ g.r 500000 := By.rates"),
("apply le_trans _ eK p W gain ht this (by rates [hs.q_lo]) by rates [hs.q_hi]", "have lo := hs.q_lo\n        have hi := hs.q_hi\n        apply le_trans _ eK p W gain ht this (hd ▸ By.rates) (hd ▸ By.rates)"),
("(by rates [hs.degree, hs.log_le])", "(by cases hs; exact By.rates)"),
("filter_upwards [hD.exists_setup (K₁ := ι) hε, OAI.NumberTheory.Beal.Rate.small (by norm_num : T 0 ℝ < 1 / 10)] with g this hs",
 "filter_upwards [hD.exists_setup (K₁ := ι) hε] with g this"),
("(Angle.exists_angle tail g.r_pos 1000000000 <| by rates)", "(Angle.exists_angle (g.r_pos (-1000000000)) By.rates)"),
]
E['OAI.M274.lean'] = [
("(by rates [hs.top] : 4 * g.r 12000 ≤ s.top)", "(hs.top ▸ By.rates : 4 * g.r 12000 ≤ s.top)"),
("norm_num rates intro q A", "norm_num\n      exact By.rates\n  intro q A"),
("(by rates) (by rates) (by rates) hent", "By.rates By.rates By.rates hent"),
("g.exp_le_r <| by rates rates [hs.angle, hs.top, hs.count, hs.base, localVal.exp_pos]",
 "g.exp_le_r <| by\n    unfold localVal\n    linarith [(By.rates : 4 * g.r 2 ≤ g.r 11)]\n  rw [hs.angle, hs.top]\n  cases hs\n  exact By.rates"),
]
E['OAI.M278.lean'] = [
("apply (abs_le.mp p Real.abs_exp_sub_one_sub_id_le by rates).2.trans rates",
 """have : |g₁.r (-5200) * (x₁ - y)| ≤ g₁.r (-5198)
    rw [abs_mul, abs_of_pos eK g₁.r_pos]
    exact abs_sub .. |>.mul_le_mul_of_nonneg_left V g₁.r_pos _ le |>.trans By.rates
    exact (abs_le.mp p Real.abs_exp_sub_one_sub_id_le this.trans By.rates).2.trans <|
      (sq_abs _).symm.trans_le By.rates"""),
("have : a.h i ∈ Set.Icc 0 _ := Set.Icc_subset_Icc le_rfl hU W ht.pure_h_mem s htU i constructor <;> rates [hr.d_bounds x]",
 "have h : a.h i ∈ Set.Icc 0 _ := Set.Icc_subset_Icc le_rfl hU W ht.pure_h_mem s htU i\n  have := hr.d_bounds x\n  use add_nonneg this.1 h.1, By.rates"),
("unfold Angle.waste rates [hr.top, hr.q_lo, hr.eta, hold «S» hr hε] :",
 "unfold Angle.waste\n    have := hold «S» hr hε\n    have := s.band.len_pos\n    have := v.place.weight_pos\n    rw [hr.eta, hr.top]\n    cases hr\n    exact By.rates :"),
("have herr : g.r J M 1500 ≤ ε / 7 rates", "have herr : g.r J M 1500 ≤ ε / 7 := By.rates"),
("dvd_rfl «S» (by rates) h.toRegular", "dvd_rfl «S» By.rates h.toRegular"),
("hdvd trans ht htu.le <| by rates", "hdvd trans ht htu.le By.rates"),
("(by rates : g.r 12000 + U ≤ g.r 500000)", "(By.rates : g.r 12000 + U ≤ g.r 500000)"),
("(by rates : g.r J M 10000 ≤ g.r J M 1500)", "(By.rates : g.r J M 10000 ≤ g.r J M 1500)"),
("[show g.r 30000 + 5 * J C ε 7 ≤ g.r 40000 by rates]", "[(By.rates : g.r 30000 + 5 * J C ε 7 ≤ g.r 40000)]"),
("rates [m this] : g.r 30000", "have := m this\n          exact By.rates : g.r 30000"),
("intros rw [show ε = ε - g₁.r _ + g₁.r 11000 by ring] constructor <;> rates",
 "intro\n  have : g₁.r 6000 + l * g₁.r 1 ≤ g₁.r 11000 := By.rates\n  have : g₁.r 11000 + l * g₁.r 1 ≤ g₁.r 12000 := By.rates\n  grind [abs_le]"),
("constructor <;> rates [(by unfold Nat.Leaf.width; positivity : Z V r.fam.leaf 0 width), r.good.width_zero, r.bounds.step, r.log_one]",
 "have : Z V r.fam.leaf 0 width := by unfold Nat.Leaf.width; positivity\n  have := r.good.width_zero\n  have := r.bounds.step\n  have := r.log_one\n  have := hn.1\n  constructor <;> exact By.rates"),
("rates [r.bounds.band_hi] variable", "have := r.bounds.band_hi\n  rw [sub_mul]\n  exact By.rates\nvariable"),
("r.bounds.degree By.positivity By.positivity).trans rates", "r.bounds.degree By.positivity By.positivity).trans By.rates"),
("rates [r.bounds.band_lo], by",
 "linarith [neg_le_of_abs_le r.bounds.band_lo, (By.rates : g₁.r 1 ≤ g₁.r 70000),\n      mul_nonneg (sub_nonneg (a := g₁.r 10000) |>.mpr this.level_r) V g₁.r_pos 50000 le], by"),
("have : s.band.len ≤ g₁.r 50000 rates [r.bounds.band_len]", "have : s.band.len ≤ g₁.r 50000 := r.bounds.band_len.trans By.rates"),
("rw [show x.f.len σ i = x.f.len σ i - 2 * V r.fam.leaf F g₁.n 500000 width + 2 * V r.fam.leaf F g₁.n 500000 width by ring] constructor <;> rates, by",
 "have : l * g₁.r 1 ≤ g₁.r 490000 := By.rates\n    have : g₁.r 490000 + 2 * g₁.r 510000 ≤ g₁.r 600000 := By.rates\n    grind [abs_le], by"),
("apply (g₁.exp_le_r <| by rates).trans rates⟩",
 "exact (g₁.exp_le_r <| by linarith [(By.rates : l * g₁.r L 10100 + g₁.r 2 ≤ g₁.r 800)]).trans By.rates⟩"),
("(by rates : g₁.r 49000 + g₁.r 1 ≤ g₁.r 50000)", "(By.rates : g₁.r 49000 + g₁.r 1 ≤ g₁.r 50000)"),
("have auxLemma z : (z / X r.snap l x denom", "have := r.bounds\n  cases this\n  have auxLemma z :\n    (z / X r.snap l x denom"),
("rates [r.bounds.letters] have hh i : x.f.h i ≤ g₁.r 500000 := by rates [w hx.level.runDepth hx.h i]",
 "exact By.rates\n      have hh i : x.f.h i ≤ g₁.r 500000 := (w hx.level.runDepth hx.h i).2.trans By.rates"),
("rates [r.bounds.letters] bare a ha hm", "exact By.rates\n    bare a ha hm"),
("rates [r.bounds.letters, r.bounds.band_len, s.band.len_pos, r.bounds.degree]}", "have := s.band.len_pos\n      exact By.rates}"),
("rates : J Local y eK this.heights y <", "linarith [(By.rates : g.r 7500 + (g.r L 10000 + 1) ≤ g.n 10000 * g.r L 2000)] : J Local y eK this.heights y <"),
]
