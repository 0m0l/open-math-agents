import OMAStatements.S_mo_401707
import Mathlib

namespace Mo401707

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def gam (θ : ℝ) : E := !₂[Real.cos θ, Real.sin θ]

lemma gam_norm (θ : ℝ) : ‖gam θ‖^2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [gam, Fin.sum_univ_two]

lemma gam_contDiff : ContDiff ℝ 1 gam := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [gam] using Real.contDiff_cos
  · simpa [gam] using Real.contDiff_sin

noncomputable def S : Set E := gam '' Icc 0 Real.pi

lemma S_compact : IsCompact S := isCompact_Icc.image gam_contDiff.continuous

lemma S_fin : μH[1] S ≠ ⊤ := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (0:ℝ)) (b := Real.pi))
    (gam_contDiff.locallyLipschitz.locallyLipschitzOn (s := Icc 0 Real.pi))
  have h := hK.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, Real.volume_Icc] at h
  refine ne_top_of_le_ne_top ?_ h
  exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top

lemma S_pos : μH[1] S ≠ 0 := by
  intro h0
  have hl := (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).lipschitz
  have h := hl.hausdorffMeasure_image_le (d := 1) zero_le_one S
  rw [h0, mul_zero] at h
  have himg : (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ) '' S = Icc (-1) 1 := by
    unfold S
    rw [image_image]
    have : (fun θ => (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ) (gam θ)) = Real.cos := by
      funext θ
      simp [gam]
    rw [this]
    exact Real.bijOn_cos.image_eq
  rw [himg, hausdorffMeasure_real, Real.volume_Icc] at h
  norm_num at h

noncomputable def phi (x : E) : ℝ := ‖x‖^2 - 1

noncomputable def W : Set E := Metric.closedBall 0 2 \ Metric.ball 0 (1/2)

lemma phi_fderiv (x : E) (hx : x ≠ 0) : fderiv ℝ phi x ≠ 0 := by
  have h : HasFDerivAt phi (2 • (innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1:ℝ)
  rw [h.fderiv]
  intro h0
  have := congrArg (fun L : E →L[ℝ] ℝ => L x) h0
  simp at this
  exact hx this

lemma S_phi : ∀ x ∈ S, phi x = 0 := by
  rintro x ⟨θ, -, rfl⟩
  simp [phi, gam_norm]

end Mo401707

open Set Filter MeasureTheory MeasureTheory.Measure Mo401707
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_401707.main := by
  intro H
  have hne : (phi ⁻¹' ({0} : Set ℝ)).Nonempty :=
    ⟨gam 0, S_phi _ ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩⟩
  have hcomp : IsCompact W := (isCompact_closedBall (0 : E) 2).diff Metric.isOpen_ball
  have hint : phi ⁻¹' ({0} : Set ℝ) ⊆ interior W := by
    have hU : IsOpen (Metric.ball (0:E) 2 \ Metric.closedBall (0:E) (1/2)) :=
      Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have hsub : Metric.ball (0:E) 2 \ Metric.closedBall (0:E) (1/2) ⊆ W := by
      intro x hx
      exact ⟨Metric.ball_subset_closedBall hx.1, fun h => hx.2 (Metric.ball_subset_closedBall h)⟩
    refine Subset.trans ?_ (interior_maximal hsub hU)
    intro x hx
    have hx1 : ‖x‖^2 - 1 = 0 := hx
    have hn := norm_nonneg x
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      nlinarith
    · rw [Metric.mem_closedBall, dist_zero_right]
      intro hle
      nlinarith
  have hcd : ContDiffOn ℝ 1 phi W := ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn
  have hfd : ∀ x ∈ W, fderiv ℝ phi x ≠ 0 := by
    intro x hx
    apply phi_fderiv
    rintro rfl
    exact hx.2 (Metric.mem_ball_self (by norm_num))
  have ht0 : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, |t| < t₀ → phi ⁻¹' {t} ⊆ W := by
    refine ⟨1/2, by norm_num, fun t ht x hx => ?_⟩
    have hx1 : ‖x‖^2 - 1 = t := hx
    have hn := norm_nonneg x
    rw [abs_lt] at ht
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith
    · rw [Metric.mem_ball, dist_zero_right]
      intro hlt
      nlinarith
  have hinteg : Integrable (S.indicator (fun _ => (1:ℝ)) : E → ℝ) :=
    (integrable_indicator_iff S_compact.measurableSet).2
      (integrableOn_const (hs := S_compact.measure_lt_top.ne))
  have hT := H phi W hne hcomp hint hcd hfd ht0 (S.indicator (fun _ => (1:ℝ))) hinteg
  have hz : ∀ t : ℝ, t ≠ 0 →
      ∫ x in phi ⁻¹' {t}, S.indicator (fun _ => (1:ℝ)) x ∂(μH[1]) = 0 := by
    intro t ht
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    apply Set.indicator_of_notMem
    intro hxS
    have hx1 : phi x = t := hx
    exact ht (by rw [← hx1, S_phi x hxS])
  have h0 : ∫ x in phi ⁻¹' ({0} : Set ℝ), S.indicator (fun _ => (1:ℝ)) x ∂(μH[1])
      = (μH[1] S).toReal := by
    rw [setIntegral_indicator S_compact.measurableSet]
    have : phi ⁻¹' ({0} : Set ℝ) ∩ S = S := inter_eq_right.mpr (fun x hx => S_phi x hx)
    rw [this, setIntegral_const]
    simp [Measure.real]
  have hc : Tendsto (fun t : ℝ => ∫ x in phi ⁻¹' {t}, S.indicator (fun _ => (1:ℝ)) x ∂(μH[1]))
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hz t ht).symm
  have hu := tendsto_nhds_unique hT hc
  rw [h0] at hu
  rcases (ENNReal.toReal_eq_zero_iff _).1 hu with h | h
  · exact S_pos h
  · exact S_fin h
