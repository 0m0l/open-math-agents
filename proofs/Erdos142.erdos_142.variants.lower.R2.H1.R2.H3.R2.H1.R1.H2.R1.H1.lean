import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1.H1 := by
  intro C
  have h1 : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (max C 1), Filter.eventually_ge_atTop 2] with p hp hp2
  have hL1 : 1 ≤ Real.log (p : ℝ) := le_trans (le_max_right _ _) hp
  have hLC : C ≤ Real.log (p : ℝ) := le_trans (le_max_left _ _) hp
  have hL : 0 < Real.log (p : ℝ) := by linarith
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : C * (p : ℝ) ≤ Real.log (p : ℝ) * p := by nlinarith
  have h5 : 0 < Real.log (p : ℝ) ^ 5 := by positivity
  calc C * (p : ℝ) * Real.log (p : ℝ) ^ 5 ≤ Real.log (p : ℝ) * p * Real.log (p : ℝ) ^ 5 := by
        exact mul_le_mul_of_nonneg_right this h5.le
    _ = (p : ℝ) * Real.log (p : ℝ) ^ 6 := by ring
