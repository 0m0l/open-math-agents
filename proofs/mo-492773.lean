import OMAStatements.S_mo_492773
import Mathlib.Tactic.Ring

open OMA.S_mo_492773

theorem OMA.solution : type_of% @OMA.S_mo_492773.main := by
  intro R _ n A
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold minor2
    ring
  · intro g i j
    simp only [minor2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · intro i j k l
    unfold minor2
    ring
