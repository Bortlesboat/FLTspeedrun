SF = 'OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast.lean'
SPECIAL = {
 'OAI.M31.lean': [('diag_bound s [s.requests_le] : Nat.clog', 'have := s.requests_le\n    exact By.bounds : Nat.clog')],
 'OAI.M40.lean': [('diag_bound s₁ [f.card_tab ▸ this.size] : G.cross', 'have := f.card_tab ▸ this.size\n    exact By.bound : G.cross')],
 SF: [('have := show z ≤ s.T by omega\n  exact By.bound\n  intro r d hr hd',
       'have := show z ≤ s.T by omega\n  have := Nat.sub_le s.T r\n  exact Nat.mul_le_mul_left _ By.bounds |>.trans_eq (pow_two _).symm\n  intro r d hr hd'),
      ('have room : u M 4 s₁.mesoNames ≤ this\n  exact By.bound', 'have room : u M 4 s₁.mesoNames ≤ this\n  exact By.bounds')],
}
