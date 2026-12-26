
def add(f, L): E.setdefault(f, []); E[f] += L
R = 'OAI.NumberTheory.Beal.Rate.'
add('OAI.M147.lean', [
("apply ge_of_tendsto <| by simpa using tendsto_const_nhds.add F (OAI.NumberTheory.Beal.Rate.tendsto_zero («k» := -500) By.decide).const_mul z.penalty",
 "apply ge_of_tendsto (f := ν r _ + z.penalty * OAI.NumberTheory.Beal.Rate.r r (-500)) <| by\n    simpa [OAI.NumberTheory.Beal.Rate.r, Real.exp_neg] using tendsto_const_nhds.add <|\n      (OAI.NumberTheory.Beal.Rate.tendsto_atTop (a := 500) By.decide).inv_tendsto_atTop.const_mul z.penalty"),
("OAI.NumberTheory.Beal.Rate.tendsto_atTop («k» := 48000)", "OAI.NumberTheory.Beal.Rate.tendsto_atTop (a := 48000)"),
("unfold Spectral.Input.State.margin Spectral.Input.State.capAt Spectral.Input.State.budget grind : Spectral",
 "unfold Spectral.Input.State.margin Spectral.Input.State.capAt Spectral.Input.State.budget\n    have := hn.antisymm\n    grind : Spectral"),
("OAI.NumberTheory.Beal.Rate.both z.low_pos", "OAI.NumberTheory.Beal.Rate.small z.low_pos"),
("OAI.NumberTheory.Beal.Rate.both s₁.band.pos", "OAI.NumberTheory.Beal.Rate.small s₁.band.pos"),
("OAI.NumberTheory.Beal.Rate.both s₁.band.width_pos", "OAI.NumberTheory.Beal.Rate.big_r s₁.band.width"),
])
add('OAI.M151.lean', [
("Nat.cast_le.mpr F hr.count x R g.cast_n _", "OAI.NumberTheory.Beal.Rate.nat <| hr.count x"),
])
add('OAI.M264.lean', [
("rw [← g.n_add] exact g.n_strictMono.monotone By.decide", "exact Nat.cast_le (α := ℝ) |>.mp <| by simp; exact By.rates"),
])
add('OAI.M278.lean', [
("Nat.cast_le.mpr hl K trans_eq g₁.cast_n _", "OAI.NumberTheory.Beal.Rate.nat hl"),
("(g₁.r_strictMono.monotone <| by decide : g₁.r 200000 ≤ g₁.r 500000)", "(By.rates : g₁.r 200000 ≤ g₁.r 500000)"),
("p g.n_strictMono.monotone by decide", "(g.n_mono By.decide)"),
("p g.r_strictMono.monotone by decide", "By.rates"),
("Nat.cast_le.mpr F hx.regular.count i R g₁.cast_n _", "OAI.NumberTheory.Beal.Rate.nat <| hx.regular.count i"),
])
add('OAI.NumberTheory.Beal.Jets.WittScale.lean', [
("import OAI.NumberTheory.Beal.Rate.Tactic", ""),
("simpa [hs.top] using hs.base.2.trans p g.r_strictMono.monotone by decide", "exact hs.top ▸ hs.base.2.trans By.rates"),
])
add('OAI.NumberTheory.Beal.Profile.RasterDensity.lean', [
("import OAI.NumberTheory.Beal.Rate", ""),
])

add('OAI.M274.lean', [("grind [OAI.NumberTheory.Beal.Rate.r_pos]", "grind [Real.exp_pos]")])
