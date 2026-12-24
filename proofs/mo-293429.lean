import OMAStatements.S_mo_293429

open OMA.S_mo_293429

theorem OMA.solution : type_of% @OMA.S_mo_293429.main := by
  intro α t hα ht H
  set f : ℝ → ℝ := fun s : ℝ => ((t - s) ^ α + (max (-s) 0) ^ α) ^ (2 : ℕ) with hf
  have H1 : MeasureTheory.IntegrableOn f (Set.Iio (-1)) :=
    H.mono_set (Set.Iio_subset_Iio (by linarith))
  have H2 : MeasureTheory.IntegrableOn (fun x : ℝ => f (-x)) (Set.Ioi 1) := by
    have e := (MeasureTheory.Measure.measurePreserving_neg (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Set.Iio (-1))
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (-1) = Set.Ioi 1 := by
      ext x; simp [neg_lt]
    have := e.mpr H1
    rw [hpre] at this
    exact this
  have H3 : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (2 * α)) (Set.Ioi 1) := by
    refine H2.mono' ((measurable_id.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hmax : max (-(-x)) 0 = x := by simp [hx0]
    have ha : 0 ≤ (t - -x) ^ α := Real.rpow_nonneg (by linarith) _
    have hb : 0 ≤ x ^ α := Real.rpow_nonneg hx0 _
    have hxa : x ^ (2 * α) = (x ^ α) ^ (2 : ℕ) := by
      rw [mul_comm, Real.rpow_mul hx0]
      norm_cast
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _), hxa]
    simp only [hf, hmax]
    exact pow_le_pow_left₀ hb (by linarith) 2
  rw [integrableOn_Ioi_rpow_iff one_pos] at H3
  linarith
