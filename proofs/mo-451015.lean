import OMAStatements.S_mo_451015
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451015.main := by
  intro d x y hxy ⟨z, hz⟩
  have hx : ‖(x : EuclideanSpace ℝ (Fin (d+2)))‖ = 1 := by simpa using x.2
  have hy : ‖(y : EuclideanSpace ℝ (Fin (d+2)))‖ = 1 := by simpa using y.2
  have hzn : ‖(z : EuclideanSpace ℝ (Fin (d+2)))‖ = 1 := by simpa using z.2
  have hne : (x : EuclideanSpace ℝ (Fin (d+2))) - y ≠ 0 := sub_ne_zero.2 (fun h => hxy (Subtype.ext h))
  have hpos : 0 < ‖(x : EuclideanSpace ℝ (Fin (d+2))) - y‖ := norm_pos_iff.2 hne
  have par := parallelogram_law_with_norm ℝ (x : EuclideanSpace ℝ (Fin (d+2))) y
  rw [hx, hy] at par
  have h4 : ‖(x : EuclideanSpace ℝ (Fin (d+2))) + y‖ ^ 2 < 4 := by nlinarith
  rw [hz, norm_smul] at hzn
  have : ‖(x : EuclideanSpace ℝ (Fin (d+2))) + y‖ = 2 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hzn
    linarith
  rw [this] at h4
  norm_num at h4
