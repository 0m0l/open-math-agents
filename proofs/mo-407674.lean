import OMAStatements.S_mo_407674
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_407674.main := by
  intro n Ω σ _ x hd
  set d := Metric.infDist x (frontier Ω)
  have hdp : 0 < d ^ (n - 1) := pow_pos hd _
  have hmeas : MeasurableSet (frontier Ω) := isClosed_frontier.measurableSet
  have hle : ∀ z ∈ frontier Ω, (1 : ℝ) / dist x z ^ (n - 1) ≤ 1 / d ^ (n - 1) := by
    intro z hz
    apply one_div_le_one_div_of_le hdp
    exact pow_le_pow_left₀ hd.le (Metric.infDist_le_dist_of_mem hz) _
  have h1 : (∫ z in frontier Ω, (1 : ℝ) / dist x z ^ (n - 1) ∂σ) ≤
      ∫ z in frontier Ω, (1 : ℝ) / d ^ (n - 1) ∂σ := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun z => by positivity
    · exact integrable_const _
    · exact (ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall hle)
  rw [setIntegral_const, smul_eq_mul] at h1
  rw [div_eq_mul_one_div]
  exact h1
