import OMAStatements.S_mo_203822

theorem OMA.solution : type_of% @OMA.S_mo_203822.main := by
  intro E B R σ hR hσ
  rw [show ((1 : ℕ) - 1) = 0 from rfl]
  simp only [pow_zero, one_mul, integral_id]
  rw [show ((1 : ℝ) ^ 2 - 0 ^ 2) / 2 = 1 / 2 by norm_num]
  have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · intro h
    have h3 : (σ - Real.sqrt 2 / 2) * (σ + Real.sqrt 2 / 2) = 0 := by linear_combination h - h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · left
      linarith
    · right
      linarith
  · rintro (h | h)
    · rw [h, h2]
    · rw [h, neg_div, neg_sq, h2]
