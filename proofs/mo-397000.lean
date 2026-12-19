import OMAStatements.S_mo_397000

open Filter Set Metric MeasureTheory OMA.S_mo_397000
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_397000.main := by
  intro X _ _ _ _ _ r hr
  have one_le_cover (ε : ℝ) : 1 ≤ openCoveringNumber X ε := by
    refine le_iInf fun n => le_iInf fun hn => le_iInf fun _ => ?_
    exact_mod_cast hn
  have := Measure.nullSingletonClass_hausdorff X hr
  constructor
  · constructor
    · rintro ⟨C, _, hC⟩ x ε hε
      by_contra hfin
      have hlim := tendsto_measure_biInter_gt (μ := (μH[r] : Measure X))
        (s := fun δ : ℝ => ball x δ) (a := 0)
        (fun _ _ => measurableSet_ball.nullMeasurableSet)
        (fun _ _ _ hij => ball_subset_ball hij) ⟨ε, hε, hfin⟩
      have hzero : Tendsto (fun δ => (μH[r] (ball x δ) : ENNReal)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Metric.biInter_gt_ball, Function.comp_def] using hlim
      have hmul := (ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := C))).continuousAt.tendsto.comp hzero
      have hle : (1 : ENNReal) ≤ (C : ENNReal) * 0 := by
        apply le_of_tendsto_of_tendsto tendsto_const_nhds hmul
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact ((one_le_cover δ).trans (hC δ hδ)).trans (mul_le_mul_of_nonneg_left (iInf_le _ x) bot_le)
      simp at hle
    · intro hinf
      refine ⟨1, zero_lt_one, fun ε hε => ?_⟩
      simp [hinf _ _ hε]
  · rintro ⟨κ, ε₀, _, hε₀, h⟩
    have hcont : Continuous (fun ε : ℝ => ENNReal.ofReal (κ * ε ^ r)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hr.le))
    have hle : (1 : ENNReal) ≤ ENNReal.ofReal (κ * (0 : ℝ) ^ r) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (hcont.continuousWithinAt (s := Ioi 0) (x := 0))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₀)] with δ hδ hδ'
      exact (one_le_cover δ).trans (h δ ⟨hδ, hδ'⟩)
    simp [Real.zero_rpow hr.ne'] at hle
