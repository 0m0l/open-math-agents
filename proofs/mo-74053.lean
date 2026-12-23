import OMAStatements.S_mo_74053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  unfold OMA.S_mo_74053.D
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y; positivity
  · intro x y; simp only [dist_comm]
  · intro x y
    constructor
    · intro h
      have h0 : 0 ≤ dist (x 0) (y 0) := dist_nonneg
      have h1 : 0 ≤ dist (x 1) (y 1) := dist_nonneg
      have h2 : 0 ≤ dist (x 2) (y 2) := dist_nonneg
      have h3 : 0 ≤ dist (x 3) (y 3) := dist_nonneg
      funext i
      fin_cases i
      · exact dist_eq_zero.mp (show dist (x 0) (y 0) = 0 by linarith)
      · exact dist_eq_zero.mp (show dist (x 1) (y 1) = 0 by linarith)
      · exact dist_eq_zero.mp (show dist (x 2) (y 2) = 0 by linarith)
      · exact dist_eq_zero.mp (show dist (x 3) (y 3) = 0 by linarith)
    · intro h; simp [h]
  · intro x y z
    have := dist_triangle (x 0) (y 0) (z 0)
    have := dist_triangle (x 1) (y 1) (z 1)
    have := dist_triangle (x 2) (y 2) (z 2)
    have := dist_triangle (x 3) (y 3) (z 3)
    linarith
