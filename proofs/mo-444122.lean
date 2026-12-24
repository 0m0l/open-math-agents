import OMAStatements.S_mo_444122

/-!
Source: https://mathoverflow.net/questions/444122
Credit: @Kay0k1

Spherical Jacobi model for the quotient, truncated at any higher mode space with nonnegative energy. The constant direction is negative and every two-dimensional pencil contains a nonnegative combination, giving index one. The Gauss map reduction and puncture analysis are not proved.
-/

theorem OMA.solution : type_of% @OMA.S_mo_444122.main := by
  intro V _ _ E hz he Q
  constructor
  · intro t ht
    change E 0 - 2 * t ^ 2 < 0
    rw [hz]
    nlinarith [sq_pos_of_ne_zero ht]
  · intro x y
    by_cases h : x.1 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      simpa [Q, h] using he x.2
    · refine ⟨y.1, -x.1, Or.inr (neg_ne_zero.mpr h), ?_⟩
      have e : (y.1 • x + (-x.1) • y).1 = 0 := by simp [mul_comm]
      unfold Q
      rw [e]
      simpa using he (y.1 • x + (-x.1) • y).2
