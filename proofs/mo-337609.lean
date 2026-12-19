import OMAStatements.S_mo_337609

open MeasureTheory Set
open scoped ENNReal

/-- In the disjoint union of uncountably many real lines, the set of origins has zero
measure, while each open neighborhood has infinite measure. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337609.main) := by
  classical
  intro h
  let X := Σ _ : ℝ, ℝ
  let _ : MetricSpace X := @Metric.Sigma.metricSpace ℝ (fun _ => ℝ) _
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let fiber (i : ℝ) : ℝ → X := fun x => ⟨i, x⟩
  have hfiber (i : ℝ) : Isometry (fiber i) :=
    @Metric.Sigma.isometry_mk ℝ (fun _ => ℝ) _ i
  let μ : Measure X := Measure.sum fun i : ℝ => Measure.map (fiber i) volume
  have hμ_apply {s : Set X} (hs : MeasurableSet s) :
      μ s = ∑' i : ℝ, volume (fiber i ⁻¹' s) := by
    change Measure.sum (fun i : ℝ => Measure.map (fiber i) volume) s = _
    rw [Measure.sum_apply _ hs]
    simp_rw [Measure.map_apply (hfiber _).continuous.measurable hs]
  have : IsLocallyFiniteMeasure μ := by
    constructor
    rintro ⟨i, x⟩
    refine ⟨Metric.ball (fiber i x) 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
    rw [hμ_apply Metric.isOpen_ball.measurableSet, tsum_eq_single i]
    · rw [(hfiber i).preimage_ball]
      exact measure_ball_lt_top
    · intro j hji
      have heq : fiber j ⁻¹' Metric.ball (fiber i x) 1 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hji (Metric.Sigma.fst_eq_of_dist_lt_one (fiber j y) (fiber i x) hy)
      simp [heq]
  let F : Set X := {p | p.2 = 0}
  have hf (i : ℝ) : fiber i ⁻¹' F = {0} := rfl
  have hF : IsClosed F := isClosed_sigma_iff.mpr fun i => by
    change IsClosed (fiber i ⁻¹' F)
    rw [hf i]
    exact isClosed_singleton
  have hzero : μ F = 0 := by
    rw [hμ_apply hF.measurableSet]
    simp [hf]
  have : μ.OuterRegular := (h X μ).1
  obtain ⟨U, hFU, hU, hlt⟩ :=
    Measure.OuterRegular.outerRegular (μ := μ) hF.measurableSet 1 (by simp [hzero])
  have hpos (i : ℝ) : 0 < volume (fiber i ⁻¹' U) :=
    ((hfiber i).continuous.isOpen_preimage U hU).measure_pos volume ⟨0, hFU rfl⟩
  rw [hμ_apply hU.measurableSet] at hlt
  have hcount := Summable.countable_support_ennreal hlt.ne_top
  have hsupport : Function.support (fun i : ℝ => volume (fiber i ⁻¹' U)) = univ :=
    eq_univ_of_forall fun i => (hpos i).ne'
  exact not_countable_univ (hsupport ▸ hcount)
