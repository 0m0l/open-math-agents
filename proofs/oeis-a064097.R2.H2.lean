import OMAReductions.R_oeis_a064097_R2
import Mathlib

open Real in
theorem OMA.solution : OMA.R_oeis_a064097_R2.H2 := by
  unfold OMA.R_oeis_a064097_R2.H2
  intro a ha u v hu hv h1 h2
  rw [ha u v hu hv]
  have hu0 : (u : ℝ) ≠ 0 := by positivity
  have hv0 : (v : ℝ) ≠ 0 := by positivity
  push_cast
  rw [Real.log_mul hu0 hv0]
  linarith
