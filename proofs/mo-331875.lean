import OMAStatements.S_mo_331875

/- The same positive common denominator identifies the two pointwise inequalities
in both directions. The original formal solution is credited to @marcusbuffett. -/
open Real in
theorem OMA.solution : type_of% @OMA.S_mo_331875.main := by
  intro f hf
  have normalize (s t : ℝ) :
      exp (-(s+t)) * f (exp (s+t)) ≤ exp (-s) * f (exp s) + exp (-t) * f (exp t) ↔
      f (exp s * exp t) ≤ exp t * f (exp s) + exp s * f (exp t) := by
    simp only [exp_neg, exp_add, inv_mul_eq_div]
    rw [div_add_div _ _ (exp_ne_zero _) (exp_ne_zero _),
      div_le_div_iff_of_pos_right (mul_pos (exp_pos _) (exp_pos _)), mul_comm (f (exp s)) (exp t)]
  constructor
  · intro h s hs t ht
    exact (normalize s t).2 (h _ ⟨(exp_pos s).le, exp_le_one_iff.mpr hs⟩
      _ ⟨(exp_pos t).le, exp_le_one_iff.mpr ht⟩)
  · intro h x hx y hy
    rcases hx.1.eq_or_lt with hzero | hx'
    · subst x; simp [hf]
    rcases hy.1.eq_or_lt with hzero | hy'
    · subst y; simp [hf]
    simpa only [exp_log hx', exp_log hy'] using
      (normalize (log x) (log y)).1 (h _ (log_nonpos hx.1 hx.2) _ (log_nonpos hy.1 hy.2))
