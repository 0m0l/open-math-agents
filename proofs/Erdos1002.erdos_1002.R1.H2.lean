import OMAReductions.R_Erdos1002_erdos_1002_R1

open Filter MeasureTheory Set in
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1.H2 := by
  unfold OMA.R_Erdos1002_erdos_1002_R1.H2
  intro f γ h c
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  have m n : Measurable (f · n) := (Finset.measurable_sum _ fun k _ => measurable_const.sub (measurable_id.mul_const _).fract).const_mul _
  have hw := ProbabilityMeasure.tendsto_iff_tendsto_charFun (μ := fun n => ⟨_, Measure.isProbabilityMeasure_map (m n).aemeasurable⟩) (μ₀ := ⟨ProbabilityTheory.cauchyMeasure 0 γ, inferInstance⟩) |>.2 h
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw ?_)
  rw [frontier_Iic]
  change ProbabilityTheory.cauchyMeasure 0 γ {c} = 0
  have : γ ≠ 0 := fun e => (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹).ne' (congrArg NNReal.toReal e)
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 this]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
