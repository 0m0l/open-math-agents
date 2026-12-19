import OMAStatements.S_mo_301313
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A h k r c hr hc
  have hk : k ≤ 1 := by simpa using Fintype.card_le_of_injective r hr
  interval_cases k
  · exact ⟨1, by simp⟩
  · rw [Matrix.det_fin_one, Matrix.submatrix_apply, Subsingleton.elim (r 0) 0]
    rcases h (c 0) with e | e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
