import OMAStatements.S_mo_267862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267862.main := by
  refine ⟨finRotate 3, !![1, 0, 0; 0, 1, 1; 0, 0, 1], !![1, 1, 0; 0, 1, 0; 0, 0, 1],
    !![1, 1, 0; 0, 1, 0; 0, 0, 1], ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try unfold OMA.S_mo_267862.InBoth)
  all_goals (try unfold OMA.S_mo_267862.Upper)
  all_goals (simp [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_succ, finRotate_apply])
  all_goals decide
