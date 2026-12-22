import OMAStatements.S_mo_441390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.one_fin_two]
  · ring
  · linear_combination (-2) * h1
  · grind
