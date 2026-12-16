import OMAStatements.S_mo_280467
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_280467.main := by
  intro A _ a
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have h : 0 ≤ star a * a := star_mul_self_nonneg a
  have h1 : IsStrictlyPositive (1 + star a * a) :=
    IsStrictlyPositive.add_nonneg (by simp) h
  exact h1.isUnit
