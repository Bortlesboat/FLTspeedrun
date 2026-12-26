S = 'OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.'
edit(D + 'SoupFast.lean', [
  ('rw [s.B_add 12, s.B_eq 12, pow_mul]', f'rw [s.B_add 12, {S}B, pow_mul]'),
  ('rw [s.B_eq m, ← pow_add, s.B_add]', f'rw [{S}B, ← pow_add, s.B_add]'),
  ('mul_left_comm _ s.N, s.B_eq _, s.B_eq z]', f'mul_left_comm _ s.N, {S}B, {S}B]'),
  ('rw [Grammar.Params.cap, Nat.paramsArea, s.B_eq m, s.B_eq _]', f'rw [Grammar.Params.cap, Nat.paramsArea, {S}B, {S}B]'),
  ('rw [Grammar.Params.cap, s.B_eq _]', f'rw [Grammar.Params.cap, {S}B]'),
  ('← pow_mul, ← s.B_eq, mul_left_comm] apply Nat.mul_le_mul_left rw [← s.B_add] apply s.B_mono omega', '← pow_mul, mul_left_comm]\n  apply Nat.mul_le_mul_left\n  exact P s.B_add |>.ge.trans <| s.B_mono By.omega'),
  ('omega) |>.trans_eq (s₁.B_eq _).symm : 1025 ^ t *', 'omega) : 1025 ^ t *'),
])
edit('OAI.M31.lean', [
  (f'theorem _root_.{S}Host.pow_qh : Q s.qh = s.B C OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak X OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap 10 := s.B_eq _ |>.symm\n', ''),
  (f'simp [ {S}Host.pow_qh]', 'simp\n      rfl'),
  (f'rw [{S}Host.seat_card, {S}Host.pow_qh, show p Q s.ch from V s.B_eq _ symm]', f'rw [{S}Host.seat_card]'),
  (f'rw [Fintype.card_fin, pow_add, {S}Host.pow_qh]', 'rw [Fintype.card_fin, pow_add]')])
edit('FLT.lean', [(f'have hs := {S}exists_large G Max.max a.choose b.choose have hb := max_le_iff.mp hs.choose_spec', f'have ⟨s, hs⟩ : E s a.choose + b.choose ≤ {S}T s := by\n        use ⟨a.choose + b.choose + 5000, By.simp⟩\n        simp [{S}T]\n        linarith'),
  (f'{S}Host.assemblyStep hs.choose', f'{S}Host.assemblyStep s'),
  ('a.choose_spec hs.choose hb.1 ', 'a.choose_spec s By.omega '), ('b.choose_spec hs.choose hb.2 ', 'b.choose_spec s By.omega ')])
edit('OAI.M264.lean', [('have gain {H} (hH ) (hh', 'have gain {H} (hH : Z H) (hh')])
edit('FLT.Terms.lean', [('class FiniteNE (α : Sort*) : Prop where', 'class FiniteNE α where')])
