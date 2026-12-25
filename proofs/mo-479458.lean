import OMAStatements.S_mo_479458

/-!
Source: https://mathoverflow.net/questions/479458
Credit: @Kay0k1

Conditional ternary Goldbach circle-method bound on a finite minor-arc quadrature: a sup bound B and weighted second moment X give error at most BX, hence power saving whenever B is sublinear by a power. No prime exponential sum or major-arc estimates.
-/

open OMA.S_mo_479458

theorem OMA.solution : type_of% @OMA.S_mo_479458.main := by
  intro ι _ S phase w B X hB hw hp hs hX
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hX hB)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, norm_mul, hp, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
  calc
    _ = ‖S i‖ * (w i * ‖S i‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hs i) (mul_nonneg (hw i) (sq_nonneg _))
