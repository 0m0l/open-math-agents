import OMAStatements.S_mo_457634
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  have key := h (![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) (by
    refine ⟨Or.inl ?_, 0, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨-1, by simp⟩
      · exact ⟨1, by simp⟩
      all_goals exact ⟨0, by simp⟩
    · simp [Fin.sum_univ_succ]) (by simp [Fin.sum_univ_succ]; norm_num)
  have : (Finset.univ.filter (fun i : Fin 8 => (![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) i < 0)) = {0} := by
    ext i
    fin_cases i <;> simp
  rw [this] at key
  simp at key
