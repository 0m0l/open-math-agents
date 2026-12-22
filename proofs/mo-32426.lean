import OMAStatements.S_mo_32426
open OMA.S_mo_32426
-- p, q are the golden ratio and its conjugate (Real.goldenRatio_sq); coordinates divided by sqrt 5,
-- existence by two-step induction, uniqueness from n = 0, 1, all closed by simp_all, field_simp, ring.
theorem OMA.solution : type_of% @OMA.S_mo_32426.main := by
  have H (r : ℝ) (h : r^2 = r+1) n : r^(n+2) = r^(n+1)+r^n := by linear_combination r^n*h
  refine ⟨H _ Real.goldenRatio_sq, H _ Real.goldenConj_sq, fun x hx => ⟨((x 1 - x 0*q)/√5, (x 0*p - x 1)/√5), fun n => ?_, fun c hc => ?_⟩⟩ <;> [induction n using Nat.twoStepInduction; ext] <;> simp_all [Recurs, p, q] <;> field_simp <;> ring
