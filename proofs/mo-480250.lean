import OMAStatements.S_mo_480250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_480250.main := by
  rintro ⟨F, -, hF⟩
  have h := congrArg (Polynomial.eval (0 : ℝ)) hF
  simp at h
  nlinarith [sq_nonneg (Polynomial.eval (0 : ℝ) F)]
