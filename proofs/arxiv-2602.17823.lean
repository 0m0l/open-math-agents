import OMAStatements.S_arxiv_2602_17823

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D _ _ _ _ hD hh hle x κ r hκ hr
  have hcont : Continuous (fun q : ℝ => D (x + q • κ) κ - c κ) := by
    have : Continuous (fun q : ℝ => D (x + q • κ)) :=
      hD.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact (this.clm_apply continuous_const).sub continuous_const
  have hderiv : ∀ q : ℝ, HasDerivAt (fun q : ℝ => h (x + q • κ) - q * c κ)
      (D (x + q • κ) κ - c κ) q := by
    intro q
    have h1 : HasDerivAt (fun q : ℝ => x + q • κ) κ q := by
      simpa using ((hasDerivAt_id q).smul_const κ).const_add x
    have h2 := (hh (x + q • κ)).comp_hasDerivAt q h1
    have h3 : HasDerivAt (fun q : ℝ => q * c κ) (c κ) q := by
      simpa using (hasDerivAt_id q).mul_const (c κ)
    exact h2.sub h3
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hderiv q)
      (hcont.intervalIntegrable _ _)]
    simp; ring
  · have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hr
      (hcont.intervalIntegrable 0 r) (intervalIntegrable_const (c := (0:ℝ)))
      (fun q _ => by have := hle (x + q • κ) κ hκ; linarith)
    simpa using this
