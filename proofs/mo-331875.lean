import OMAStatements.S_mo_331875

open Real

theorem OMA.solution : type_of% @OMA.S_mo_331875.main := by
  intro f h
  have scale (s t : ℝ) :
      exp (-(s + t)) * f (exp (s + t)) ≤ exp (-s) * f (exp s) + exp (-t) * f (exp t) ↔
      f (exp s * exp t) ≤ exp t * f (exp s) + exp s * f (exp t) := by
    simp only [exp_neg, exp_add]
    field_simp
  constructor
  · intro H s hs t ht
    exact (scale s t).2 (H _ ⟨(exp_pos s).le, exp_le_one_iff.mpr hs⟩
      _ ⟨(exp_pos t).le, exp_le_one_iff.mpr ht⟩)
  · rintro H x ⟨hx, X⟩ y ⟨hy, Y⟩
    rcases hx.eq_or_lt with rfl | hx
    · simp [h]
    rcases hy.eq_or_lt with rfl | hy
    · simp [h]
    simpa only [exp_log hx, exp_log hy] using
      (scale _ _).1 (H _ (log_nonpos hx.le X) _ (log_nonpos hy.le Y))
