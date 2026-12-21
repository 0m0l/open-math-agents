import OMAStatements.S_mo_441379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441379.main := by
  intro r C
  obtain ⟨a, ha, ⟨x, y⟩, c, h⟩ := Combinatorics.exists_mono_homothetic_copy
    ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) C
  have h00 : C (x, y) = c := by simpa using h (0, 0) (by simp)
  have h10 : C (a + x, y) = c := by simpa using h (1, 0) (by simp)
  have h01 : C (x, a + y) = c := by simpa using h (0, 1) (by simp)
  have h11 : C (a + x, a + y) = c := by simpa using h (1, 1) (by simp)
  refine ⟨x, y, a, ha, ?_, ?_, ?_⟩
  · rw [h00, add_comm x a, h10]
  · rw [h00, add_comm y a, h01]
  · rw [h00, add_comm x a, add_comm y a, h11]
