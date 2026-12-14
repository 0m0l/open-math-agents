import OMAReductions.R_Green40_green_40_R1_H1_R1
import Mathlib

open Filter Topology ENNReal in
theorem OMA.solution : OMA.R_Green40_green_40_R1_H1_R1.H1 := by
  intro h
  rw [ENNReal.tendsto_nhds_top_iff_nat]
  intro M
  obtain ⟨R, hR⟩ := h (M + 1)
  rw [Filter.eventually_atTop]
  refine ⟨R, fun r hr => ?_⟩
  obtain ⟨N, hN⟩ := hR r hr
  have key : ∀ᶠ n in atTop, (((M + 1 : ℕ) : ℝ≥0∞)) ≤ Green40.minDensityFinset n r := by
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    unfold Green40.minDensityFinset
    refine le_iInf₂ (fun V hV => ?_)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ (by norm_num)))
      (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
    exact_mod_cast hN n hn V hV
  unfold Green40.f_tilde
  calc (M : ℝ≥0∞) < ((M + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self M
    _ ≤ liminf (fun n ↦ Green40.minDensityFinset n r) atTop := Filter.le_liminf_of_le (by isBoundedDefault) key
