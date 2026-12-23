import OMAStatements.S_mo_261373
import Mathlib

open MeasureTheory OMA.S_mo_261373

theorem OMA.solution : type_of% @OMA.S_mo_261373.main := by
  intro d ν hν
  have h1 : meanSpace ν ⊆ convexSupport ν := by
    rintro μ ⟨P, hP, hac, hint, rfl⟩
    have hsupp : ∀ᵐ x ∂P, x ∈ ν.support := by
      have h0 : ν ν.supportᶜ = 0 := Measure.measure_compl_support
      have h0' : P ν.supportᶜ = 0 := hac h0
      exact ae_iff.2 h0'
    have hK : ∀ᵐ x ∂P, id x ∈ convexSupport ν := by
      filter_upwards [hsupp] with x hx
      exact subset_closure (subset_convexHull ℝ _ hx)
    have hc : Convex ℝ (convexSupport ν) := (convex_convexHull ℝ _).closure
    have hcl : IsClosed (convexSupport ν) := isClosed_closure
    exact hc.integral_mem hcl hK hint
  have hMc : Convex ℝ (meanSpace ν) := by
    rintro x ⟨P, hP, hPac, hPi, rfl⟩ y ⟨Q, hQ, hQac, hQi, rfl⟩ a b ha hb hab
    have hi1 : Integrable id (ENNReal.ofReal a • P) := hPi.smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable id (ENNReal.ofReal b • Q) := hQi.smul_measure ENNReal.ofReal_ne_top
    refine ⟨ENNReal.ofReal a • P + ENNReal.ofReal b • Q, ?_, ?_, ?_, ?_⟩
    · constructor
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab,
        ENNReal.ofReal_one]
    · exact Measure.AbsolutelyContinuous.add_left (hPac.smul_left _) (hQac.smul_left _)
    · exact hi1.add_measure hi2
    · have e := integral_add_measure (f := fun x : EuclideanSpace ℝ (Fin d) => x) hi1 hi2
      rw [e, integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
        ENNReal.toReal_ofReal hb]
  have hsub : ν.support ⊆ closure (meanSpace ν) := by
    intro x0 hx0
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hpos : 0 < ν (Metric.ball x0 (ε/2)) :=
      Measure.mem_support_iff_forall x0 |>.1 hx0 _ (Metric.ball_mem_nhds _ (half_pos hε))
    obtain ⟨t, htm, hts, ht0, httop⟩ :=
      Measure.exists_subset_measure_lt_top (μ := ν) measurableSet_ball hpos
    let P := (ν t)⁻¹ • ν.restrict t
    have hP : IsProbabilityMeasure P := by
      constructor
      show (ν t)⁻¹ * (ν.restrict t) Set.univ = 1
      rw [Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel ht0.ne' httop.ne
    have hac : P ≪ ν :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
    have haet : ∀ᵐ x ∂P, x ∈ t := Measure.ae_smul_measure (ae_restrict_mem htm) _
    have hball : ∀ᵐ x ∂P, id x ∈ Metric.closedBall x0 (ε/2) := by
      filter_upwards [haet] with x hx
      exact Metric.ball_subset_closedBall (hts hx)
    have hint : Integrable id P := by
      refine Integrable.of_bound aestronglyMeasurable_id (‖x0‖ + ε/2) ?_
      filter_upwards [hball] with x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have := norm_le_norm_add_norm_sub' (id x) x0
      linarith
    have hmem : ∫ x, id x ∂P ∈ Metric.closedBall x0 (ε/2) :=
      (convex_closedBall x0 (ε/2)).integral_mem Metric.isClosed_closedBall hball hint
    refine ⟨∫ x, x ∂P, ⟨P, hP, hac, hint, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_comm] at hmem
    exact lt_of_le_of_lt hmem (half_lt_self hε)
  have h2 : convexSupport ν ⊆ closure (meanSpace ν) :=
    closure_minimal (convexHull_min hsub hMc.closure) isClosed_closure
  refine ⟨h1, h2, ?_⟩
  intro z hz
  have hKc : Convex ℝ (convexSupport ν) := (convex_convexHull ℝ _).closure
  have heq : convexSupport ν = closure (meanSpace ν) :=
    Set.Subset.antisymm h2 (closure_minimal h1 isClosed_closure)
  have haff : affineSpan ℝ (meanSpace ν) = ⊤ := by
    have htop : affineSpan ℝ (interior (convexSupport ν)) = ⊤ :=
      isOpen_interior.affineSpan_eq_top ⟨z, hz⟩
    have hle : interior (convexSupport ν) ⊆ (affineSpan ℝ (meanSpace ν) : Set _) := by
      refine interior_subset.trans (h2.trans ?_)
      exact closure_minimal (subset_affineSpan ℝ _)
        (AffineSubspace.closed_of_finiteDimensional _)
    rw [eq_top_iff, ← htop]
    exact affineSpan_le.2 hle
  have hne : (interior (meanSpace ν)).Nonempty :=
    hMc.interior_nonempty_iff_affineSpan_eq_top.2 haff
  rw [heq, hMc.interior_closure_eq_interior_of_nonempty_interior hne] at hz
  exact interior_subset hz
