import OMAStatements.S_mo_193974
open Real

-- Credit: @faddat

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193974.main) := by
  intro h
  have h5 : cos (π / 5) = (1 + √5) / 4 := cos_pi_div_five
  have hs5 : (√5 : ℝ) ^ 2 = 5 := sq_sqrt (by norm_num)
  have e1 : sin (π * ((3 / 10 : ℚ) : ℝ)) = (1 + √5) / 4 := by
    rw [← h5, ← cos_pi_div_two_sub]
    congr 1
    push_cast
    ring
  have e2 : sin (π * ((1 / 10 : ℚ) : ℝ)) = (√5 - 1) / 4 := by
    have : sin (π * ((1 / 10 : ℚ) : ℝ)) = cos (2 * (π / 5)) := by
      rw [← cos_pi_div_two_sub]
      congr 1
      push_cast
      ring
    rw [this, cos_two_mul, h5]
    nlinarith [hs5]
  have key := h (1 / 10) (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    ⟨1, -1, 1 / 2, Or.inl one_ne_zero, by
      rw [e1, e2]
      push_cast
      ring⟩
  norm_num at key
