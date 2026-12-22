import OMAStatements.S_mo_227767

theorem OMA.solution : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨c, hc, h⟩
  have hdiam : Metric.diam (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.diam_Icc zero_le_one, sub_zero]
  have hc0 : 0 < c := by linarith
  set r : ℝ := (1 + c) / (4 * c) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 / 2 := by
    rw [hr, div_lt_iff₀ (by positivity)]
    linarith
  have hcr : c * (2 * r) = (1 + c) / 2 := by
    rw [hr]
    field_simp
    ring
  let x : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hxv : (x : ℝ) = 1 / 2 := rfl
  have hx := h x r hr0 (by rw [hdiam]; linarith)
  have hb : Subtype.val '' (Metric.ball x r) = Set.Ioo (1 / 2 - r) (1 / 2 + r) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hxv] at hz
      have := abs_lt.mp hz
      rw [Set.mem_Ioo]
      constructor <;> linarith [this.1, this.2]
    · intro hy
      rw [Set.mem_Ioo] at hy
      refine ⟨⟨y, ⟨by linarith, by linarith⟩⟩, ?_, rfl⟩
      show dist y (1 / 2 : ℝ) < r
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have h1 : (MeasureTheory.volume (Metric.ball x r)).toReal = 2 * r := by
    rw [unitInterval.volume_apply, hb, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have h2 : (MeasureTheory.volume (Metric.ball x (2 * r))).toReal ≤ 1 := by
    have := MeasureTheory.prob_le_one (μ := (MeasureTheory.volume : MeasureTheory.Measure unitInterval))
      (s := Metric.ball x (2 * r))
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  rw [h1] at hx
  nlinarith
