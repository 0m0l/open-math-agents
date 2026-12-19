import OMAStatements.S_mo_155958
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155958.main) := by
  intro h
  obtain ⟨m, hm⟩ := h 2 3 (by norm_num) !![2, 1; 3, 2]
    (by simp [Matrix.det_fin_two]) (by simp)
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hm
