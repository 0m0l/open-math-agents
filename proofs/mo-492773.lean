import OMAStatements.S_mo_492773
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_492773.main := by
  intro R _ n A
  simp only [OMA.S_mo_492773.minor2]
  refine ⟨fun i j => by ring, fun g i j => ?_, fun i j k l => by ring⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring
