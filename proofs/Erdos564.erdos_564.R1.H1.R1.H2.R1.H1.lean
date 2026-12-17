import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1_H2_R1
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨D, K, hD, h⟩
  refine ⟨1 / (D : ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk m hm => ?_⟩
  obtain ⟨r, hr, hg⟩ := h k hk m hm
  refine ⟨r, ?_, hg⟩
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hr' : (k : ℝ) ≤ D * r := by exact_mod_cast hr
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hD']
  linarith
