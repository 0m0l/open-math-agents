import OMAStatements.S_oeis_a338799

theorem OMA.solution : type_of% @OMA.S_oeis_a338799.main := by
  intro l n h
  refine ⟨?u, dif_neg fun ⟨_, v, p, q, a, b, _, _, _, _, e⟩ => e (?u v a b)⟩
  rintro v ⟨a, b⟩ ⟨⟩ ⟨c, d⟩ ⟨⟩
  have s := (@Nat.pow_lt_pow_iff_left · · n)
  have : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨l n 2 2 ![a, b] ![c, d], s a c, s c a, s b d, s d b⟩
  simp at *
  omega

