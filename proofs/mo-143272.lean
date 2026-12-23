import OMAStatements.S_mo_143272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143272.main := by
  intro F _ a b
  refine ⟨?_, ?_⟩
  · rw [Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  · unfold discrim
    ring
