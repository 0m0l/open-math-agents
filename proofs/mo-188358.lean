import OMAStatements.S_mo_188358

open OMA.S_mo_188358
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_188358.main := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let u : E := EuclideanSpace.single 0 1
  let v : E := EuclideanSpace.single 1 1
  let K : Submodule ℝ E := Submodule.span ℝ {u}
  let R := K.reflection
  have hu : R u = u :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u)
  have hv : R v = -v := by
    apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    change v ∈ (Submodule.span ℝ {u})ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0
    rw [EuclideanSpace.inner_single_left]
    simp [PiLp.single_apply, show (0 : Fin 2) ≠ 1 by decide]
  have hRR (p : E) : R (R p) = p := K.reflection_reflection p
  let g : ContDiffBump v := ⟨1/2, 1, by norm_num, by norm_num⟩
  let f : E → ℝ := fun p => g p - g (R p)
  have hodd (p : E) : f (R p) = -f p := by
    simp only [f, hRR]
    ring
  refine ⟨f, g.contDiff.sub (g.contDiff.comp R.contDiff), ?_, ?_, ?_⟩
  · exact g.hasCompactSupport.sub (g.hasCompactSupport.comp_homeomorph R.toHomeomorph)
  · refine ⟨v, ?_⟩
    have h1 : g v = 1 := g.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_self]
      change (0 : ℝ) ≤ 1/2
      norm_num)
    have hvnorm : ‖v‖ = 1 := by
      change ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1
      rw [EuclideanSpace.norm_single, norm_one]
    have h0 : g (-v) = 0 := by
      apply g.zero_of_le_dist
      rw [dist_eq_norm, show -v - v = -(v + v) by abel, norm_neg, ← two_smul ℝ v,
        norm_smul, hvnorm]
      change (1 : ℝ) ≤ ‖(2 : ℝ)‖ * 1
      norm_num
    simp [f, hv, h1, h0]
  · intro t ht z
    let s : Set E := (fun p : E => ‖p - t • u‖) ⁻¹' {z}
    change (∫ p in s, f p ∂μH[1]) = 0
    have hs : MeasurableSet s := by
      apply MeasurableSet.preimage (measurableSet_singleton z)
      exact (continuous_id.sub continuous_const).norm.measurable
    have hnorm (p : E) : ‖R p - t • u‖ = ‖p - t • u‖ := by
      calc
        ‖R p - t • u‖ = ‖R (p - t • u)‖ := by rw [map_sub, map_smul, hu]
        _ = ‖p - t • u‖ := R.norm_map _
    have hpre : R ⁻¹' s = s := by
      ext p
      change (‖R p - t • u‖ ∈ ({z} : Set ℝ)) ↔ ‖p - t • u‖ ∈ ({z} : Set ℝ)
      rw [hnorm]
    have hm : MeasurePreserving R (μH[1].restrict s) (μH[1].restrict s) := by
      refine ⟨R.continuous.measurable, ?_⟩
      ext A hA
      rw [Measure.map_apply R.continuous.measurable hA,
        Measure.restrict_apply (R.continuous.measurable hA), Measure.restrict_apply hA,
        show R ⁻¹' A ∩ s = R ⁻¹' (A ∩ s) by rw [Set.preimage_inter, hpre]]
      change μH[1] (R.toIsometryEquiv ⁻¹' (A ∩ s)) = μH[1] (A ∩ s)
      exact R.toIsometryEquiv.hausdorffMeasure_preimage 1 (A ∩ s)
    have he := hm.integral_comp R.toHomeomorph.isClosedEmbedding.measurableEmbedding f
    simp_rw [hodd] at he
    rw [integral_neg] at he
    linarith
