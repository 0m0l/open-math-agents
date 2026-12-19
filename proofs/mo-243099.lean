import OMAStatements.S_mo_243099
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_243099.main := by
  refine ⟨1, -1, !![0, -1; 1, 0], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h; simp [Matrix.one_apply_ne h]
  · simp [Matrix.IsSymm]
  · simp [Matrix.det_fin_two]
  · rw [Matrix.inv_eq_left_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨H, hH⟩
    have := congrFun (congrFun hH 0) 0
    simp at this
    norm_num at this
