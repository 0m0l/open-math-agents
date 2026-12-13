import OMAStatements.S_arxiv_1907_11633

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  congr 1
  have hset : Ioi (0 : ℝ) ∩ {y : ℝ | |x| > ε * y} = Ioo (0 : ℝ) (|x| / ε) := by
    ext y
    simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo, gt_iff_lt, lt_div_iff₀' hε]
  have hmeas : MeasurableSet {y : ℝ | |x| > ε * y} :=
    measurableSet_lt (measurable_const.mul measurable_id) measurable_const
  rw [setIntegral_indicator hmeas, hset]
  have hpos : 0 < |x| / ε := div_pos (abs_pos.mpr hx) hε
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hpos)]
  rw [intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun y => -((1 + y ^ 2)⁻¹)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (|x| / ε),
      HasDerivAt F (2 * y / (1 + y ^ 2) ^ 2) y := by
    intro y _
    have hden : 1 + y ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => (1 + t ^ 2)⁻¹) (-(2 * y) / (1 + y ^ 2) ^ 2) y :=
      h1.inv hden
    have h3 : HasDerivAt F (-(-(2 * y) / (1 + y ^ 2) ^ 2)) y := h2.neg
    rwa [neg_div, neg_neg] at h3
  have hint : IntervalIntegrable (fun y : ℝ => 2 * y / (1 + y ^ 2) ^ 2) volume 0 (|x| / ε) := by
    refine ContinuousOn.intervalIntegrable fun y _ => ?_
    exact ((continuous_const.mul continuous_id).div ((continuous_const.add (continuous_pow 2)).pow 2)
      fun t => pow_ne_zero 2 (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, zero_pow (by norm_num : 2 ≠ 0), add_zero, inv_one, div_pow, sq_abs]
  have hden1 : ε ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hden2 : 1 + x ^ 2 / ε ^ 2 ≠ 0 := by positivity
  field_simp
  ring
