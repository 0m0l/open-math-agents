import OMAStatements.S_mo_430534
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  refine ⟨1, 1, by simp, by simp, fun f => ?_⟩
  by_cases hf : f 1 1 = 8
  · refine ⟨-1, 1, 1, -1, ⟨by simp, by simp, fun i j h => ?_, by simp, by simp⟩, ?_⟩
    · simp [Matrix.one_apply_ne h.ne']
    · rw [hf]; simp [OMA.S_mo_430534.objective, Fin.sum_univ_two, Matrix.one_apply]
  · refine ⟨1, 1, 1, 1, ⟨by simp, by simp, fun i j h => ?_, by simp, by simp⟩, ?_⟩
    · simp [Matrix.one_apply_ne h.ne']
    · intro h; apply hf; rw [← h]
      simp [OMA.S_mo_430534.objective, Fin.sum_univ_two, Matrix.one_apply]; norm_num
