import OMAReductions.R_mo_155196_R2
import Mathlib

open OMA.S_mo_155196 in
theorem OMA.solution : OMA.R_mo_155196_R2.H3 := by
  intro v hv
  have htop : affineSpan ℝ (Set.range v) = ⊤ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hv
  rw [affineIndependent_iff_le_finrank_vectorSpan ℝ v (n := 2) (by simp)]
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top]
  simp
