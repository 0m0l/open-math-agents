import OMAReductions.R_oeis_a212212_R1
import Mathlib.Tactic.IntervalCases

theorem OMA.solution : OMA.R_oeis_a212212_R1.H1 := by
  intro x y hy hyx hx
  interval_cases x <;> interval_cases y <;> decide
