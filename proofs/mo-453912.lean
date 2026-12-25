import OMAStatements.S_mo_453912

/-!
Source: https://mathoverflow.net/questions/453912
Credit: @Kay0k1

Degree four even Hermite Gaussian: critical line for every zero of its reduced Mellin polynomial 4s² - 4s + 3. No integral evaluation or global zeta claim.
-/

open OMA.S_mo_453912

theorem OMA.solution : type_of% @OMA.S_mo_453912.main := by
  intro s hs
  have hr := congrArg Complex.re hs
  have hi := congrArg Complex.im hs
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  have h : (2*s.re-1)*s.im = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · rw [h] at hr
    nlinarith [sq_nonneg (2*s.re-1)]
