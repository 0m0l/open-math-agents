import OMAStatements.S_mo_74053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold OMA.S_mo_74053.D
    have h0 := dist_nonneg (x := x 0) (y := y 0)
    have h1 := dist_nonneg (x := x 1) (y := y 1)
    have h2 := dist_nonneg (x := x 2) (y := y 2)
    have h3 := dist_nonneg (x := x 3) (y := y 3)
    linarith
  · intro x y
    unfold OMA.S_mo_74053.D
    rw [dist_comm (x 0), dist_comm (x 1), dist_comm (x 2), dist_comm (x 3)]
  · intro x y
    unfold OMA.S_mo_74053.D
    constructor
    · intro h
      have h0 := dist_nonneg (x := x 0) (y := y 0)
      have h1 := dist_nonneg (x := x 1) (y := y 1)
      have h2 := dist_nonneg (x := x 2) (y := y 2)
      have h3 := dist_nonneg (x := x 3) (y := y 3)
      have e0 : dist (x 0) (y 0) = 0 := by linarith
      have e1 : dist (x 1) (y 1) = 0 := by linarith
      have e2 : dist (x 2) (y 2) = 0 := by linarith
      have e3 : dist (x 3) (y 3) = 0 := by linarith
      rw [dist_eq_zero] at e0 e1 e2 e3
      funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
      · exact e3
    · rintro rfl
      simp
  · intro x y z
    unfold OMA.S_mo_74053.D
    have h0 := dist_triangle (x 0) (y 0) (z 0)
    have h1 := dist_triangle (x 1) (y 1) (z 1)
    have h2 := dist_triangle (x 2) (y 2) (z 2)
    have h3 := dist_triangle (x 3) (y 3) (z 3)
    linarith
