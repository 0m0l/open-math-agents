import OMAReductions.R_mo_485585_R1

-- Credit: @bigdegenenergy

open MeasureTheory ProbabilityTheory Set

private lemma gaussian_ball_mass (y r u : ℝ) (hu : 0 < u) :
    (∫ x in Metric.ball y r, gaussianPDFReal y (Real.toNNReal (2 * u)) x) =
      (gaussianReal 0 (Real.toNNReal (2 * u)) (Metric.ball 0 r)).toReal := by
  have hv : Real.toNNReal (2 * u) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hpre : (fun x : ℝ => x + y) ⁻¹' Metric.ball y r = Metric.ball 0 r := by
    ext x
    simp [Metric.mem_ball]
  have hm : Measurable (fun x : ℝ => x + y) := by fun_prop
  rw [← hpre, ← Measure.map_apply hm Metric.isOpen_ball.measurableSet,
    gaussianReal_map_add_const, zero_add, gaussianReal_apply_eq_integral y hv,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg y _))]

theorem OMA.solution : OMA.R_mo_485585_R1.H1 := by
  intro y r _ s hs t ht hst
  change 0 < s at hs
  change 0 < t at ht
  dsimp only
  rw [gaussian_ball_mass y r t ht, gaussian_ball_mass y r s hs]
  let c := Real.sqrt (t / s)
  have hc : 1 ≤ c := by
    have h : 1 ≤ t / s := (le_div_iff₀ hs).2 (by simpa using hst)
    simpa [c] using Real.sqrt_le_sqrt h
  have hvar : c ^ 2 * (Real.toNNReal (2 * s) : ℝ) = (Real.toNNReal (2 * t) : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      show c ^ 2 = t / s from Real.sq_sqrt (by positivity)]
    field_simp
  have hmap : (gaussianReal 0 (Real.toNNReal (2 * s))).map (fun x => c * x) =
      gaussianReal 0 (Real.toNNReal (2 * t)) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    exact Subtype.ext hvar
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  have hm : Measurable (fun x : ℝ => c * x) := by fun_prop
  rw [← hmap, Measure.map_apply hm Metric.isOpen_ball.measurableSet]
  apply measure_mono
  intro x hx
  change c * x ∈ Metric.ball (0 : ℝ) r at hx
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hx ⊢
  rw [abs_mul, abs_of_nonneg (zero_le_one.trans hc)] at hx
  exact (le_mul_of_one_le_left (abs_nonneg x) hc).trans_lt hx
