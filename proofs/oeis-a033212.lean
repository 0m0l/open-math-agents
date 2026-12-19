import OMAStatements.S_oeis_a033212
import Mathlib

/-- The third clause fails: `919` is prime with `919 % 30 = 19`, but it is not of the form
`x² + xy + 19y²` with natural `x, y` (it needs `x, y` of opposite signs). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a033212.main) := by
  intro h
  obtain ⟨x, y, hxy⟩ := ((h 919 (by norm_num)).2.2.1).mp (Or.inr (by norm_num))
  have hy : y ≤ 6 := by nlinarith
  have hx : x ≤ 30 := by nlinarith
  interval_cases y <;> interval_cases x <;> norm_num at hxy
