import OMAStatements.S_mo_344268
import Mathlib

open OMA.S_mo_344268

theorem OMA.solution : type_of% @OMA.S_mo_344268.main := by
  intro z₁ z₂ z hz1 hz2 _ _ _ hz
  set c := max (‖1 - z₁‖ / (1 - ‖z₁‖)) (‖1 - z₂‖ / (1 - ‖z₂‖))
  have hc0 : 0 ≤ c := le_max_of_le_left (div_nonneg (norm_nonneg _) (by linarith))
  have hS : Convex ℝ {w : ℂ | ‖1 - w‖ + c * ‖w‖ ≤ c} := by
    simpa [dist_eq_norm_sub', smul_eq_mul] using
      ((convexOn_dist (1 : ℂ) convex_univ).add ((convexOn_norm convex_univ).smul hc0)).convex_le c
  have k (w : ℂ) (hw : ‖w‖ < 1) (h : ‖1 - w‖ / (1 - ‖w‖) ≤ c) : ‖1 - w‖ + c * ‖w‖ ≤ c := by
    rw [div_le_iff₀ (by linarith)] at h
    nlinarith
  have hz' : ‖1 - z‖ + c * ‖z‖ ≤ c := convexHull_min (by
    rintro w (rfl | rfl | rfl)
    exacts [k _ hz1 (le_max_left _ _), k _ hz2 (le_max_right _ _), by simp]) hS hz
  rcases lt_or_ge ‖z‖ 1 with h | h
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · exact (div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (sub_nonpos.mpr h)).trans hc0
