import OMAStatements.S_oeis_a147638
import Mathlib
-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a147638.main) := by
  intro h
  have := (h 6).1.2.2.1
  simp [OMA.S_oeis_a147638.aValues, OMA.S_oeis_a147638.bValues] at this
