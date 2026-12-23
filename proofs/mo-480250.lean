import OMAStatements.S_mo_480250

open OMA.S_mo_480250

theorem OMA.solution : type_of% @OMA.S_mo_480250.main := by
  rintro ⟨F, -, hF⟩
  have h := congrArg (Polynomial.eval (0 : ℝ)) hF
  rw [Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] at h
  nlinarith [sq_nonneg (Polynomial.eval 0 F)]
