import OMAStatements.S_mo_199886

open MeasureTheory Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_199886.main := by
  intro n m α x v hα h
  obtain ⟨d, hd, hz⟩ := h
  let f : (Fin m → ℝ) → ℝ := fun t => α (x + ∑ i, t i • v i) v
  have hf : Continuous f := hα.comp (show Continuous
      (fun t : Fin m → ℝ => x + ∑ i, t i • v i) by fun_prop)
  have f0 : f 0 = α x v := by simp [f]
  rw [← f0]
  by_contra hn
  let g := fun t => f 0 * f t
  have hg : Continuous g := continuous_const.mul hf
  have hp : 0 < g 0 := mul_self_pos.mpr hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hp)))
  obtain ⟨e, he, hem⟩ := exists_between (lt_min hd hr)
  let b : Fin m → ℝ := fun _ => e
  have hb : (0 : Fin m → ℝ) ≤ b := fun _ => he.le
  have hzero : (∫ t in Icc (0 : Fin m → ℝ) b, f t) = 0 := by
    rw [← pi_univ_Icc]
    exact hz e he (lt_min_iff.mp hem).1
  have hle : (∫ _t in Icc (0 : Fin m → ℝ) b, g 0 / 2) ≤
      ∫ t in Icc (0 : Fin m → ℝ) b, g t := by
    refine setIntegral_mono_on (continuous_const.integrableOn_Icc)
      hg.integrableOn_Icc measurableSet_Icc ?_
    intro t ht
    have ht' : t ∈ Metric.ball (0 : Fin m → ℝ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ t i from ht.1 i)]
      exact lt_of_le_of_lt (ht.2 i) (lt_min_iff.mp hem).2
    exact le_of_lt (hball ht')
  rw [setIntegral_const, Measure.real, Real.volume_Icc_pi_toReal hb,
    smul_eq_mul, show g = fun t => f 0 * f t from rfl, integral_const_mul,
    hzero, mul_zero] at hle
  exact (mul_pos (Finset.prod_pos fun i _ => sub_pos.mpr (show (0 : Fin m → ℝ) i < b i from he))
    (half_pos hp)).not_ge hle
