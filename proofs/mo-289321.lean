import OMAStatements.S_mo_289321
import Mathlib.Tactic.Ring

open OMA.S_mo_289321

theorem OMA.solution : type_of% @OMA.S_mo_289321.main := by
  intro R _ a x y
  refine ⟨?_, ?_, ?_⟩
  · simp only [normFormDisc, coeffMatrix, Matrix.det_fin_two_of, one_mul, mul_one]
    ring
  · simp only [normFormDisc, coeffMatrix, Matrix.det_fin_two_of, one_mul, mul_one]
    ring
  · intro g hg
    rw [Matrix.det_mul, hg, mul_one]
    rfl
