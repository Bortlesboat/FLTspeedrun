SF = 'OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast.lean'
SPECIAL = {
 'OAI.M31.lean': [('diag_bound s [s.requests_le] : Nat.clog', 'have := s.requests_le\n    exact By.bounds : Nat.clog'),
      ('have := s₁.requests_le\n    exact By.bounds\ndef', 'have := s₁.requests_le\n    exact By.bound\ndef')],
 'OAI.M38.lean': [('have := n.isLt\n      exact By.bound', 'have := n.isLt.le\n      exact By.bound'),
      ('all_goals try simp\n        all_goals exact By.bounds,', 'all_goals try simp\n        all_goals first | exact By.bounds | exact By.bound,')],
 'OAI.M40.lean': [('diag_bound s₁ [f.card_tab ▸ this.size] : G.cross', 'have := f.card_tab ▸ this.size\n    exact By.bound : G.cross'),
      ('have := s.arity_bound\n          exact By.bound', 'have := s.header_len\n          exact By.bound'),
      ('(show s.B 1 ≤ s.mesoWidth By.bound)', '(By.bound : s.B 1 ≤ s.mesoWidth)')],
 SF: [('have ht : t+50 ≤ s.T', 'have ht : t ≤ s.T'), ('have := show u t ≤ s.T by omega\n', ''),
      ('have := show z ≤ s.T by omega\n  exact By.bound\n  intro r d hr hd',
       'have := show z ≤ s.T by omega\n  have := Nat.sub_le s.T r\n  exact Nat.mul_le_mul_left _ By.bounds |>.trans_eq (pow_two _).symm\n  intro r d hr hd'),
      ('have room : u M 4 s₁.mesoNames ≤ this\n  exact By.bound', 'have room : u M 4 s₁.mesoNames ≤ this\n  exact By.bounds'),
      ('s₁.mesoNames _ _ By.bound By.bounds\n      (By.bound : 1025 ^ t *', 's₁.mesoNames _ _ By.bound By.bound\n      (By.bounds (h\' := by\n          have := s₁.T_pos\n          omega) |>.trans_eq (s₁.B_eq _).symm : 1025 ^ t *')],
}
