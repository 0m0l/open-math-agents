import OMAStatements.S_mo_328319
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology

namespace NeumannInterval

private abbrev E := EuclideanSpace ℝ (Fin 1)

private noncomputable def e : E ≃ₗᵢ[ℝ] ℝ :=
  (OrthonormalBasis.singleton (ι := Fin 1) (𝕜 := ℝ)).repr.symm

private def I : Set ℝ := Ioo (-1) 1

private noncomputable def D : Set E := e ⁻¹' I

private noncomputable def u (x : E) : ℝ := -(e x)^2

private noncomputable def B : Measure E :=
  (Measure.hausdorffMeasure ((↑(1 : ℕ) : ℝ) - 1)).restrict (frontier D)

private lemma hI : (-1 : ℝ) < 1 := by norm_num

private lemma openD : IsOpen D := isOpen_Ioo.preimage e.continuous

private lemma memD (t : ℝ) (ht : t ∈ I) : e.symm t ∈ D := by
  simpa [D] using ht

private lemma volD : volume D = 2 := by
  rw [D, e.measurePreserving.measure_preimage (show MeasurableSet I from isOpen_Ioo.measurableSet).nullMeasurableSet]
  norm_num [I, Real.volume_Ioo]

private lemma frontierD : frontier D = {e.symm (-1), e.symm 1} := by
  change frontier (e.toHomeomorph ⁻¹' I) = _
  rw [← e.toHomeomorph.preimage_frontier, show frontier I = {-1, 1} from frontier_Ioo hI]
  ext x
  simp [← e.eq_symm_apply]

private lemma boundaryD :
    B = Measure.dirac (e.symm (-1)) + Measure.dirac (e.symm 1) := by
  rw [B, frontierD]
  norm_num only [Nat.cast_one, sub_self]
  rw [← singleton_union, Measure.restrict_union (by
    exact Set.disjoint_singleton.mpr (fun h ↦ (ne_of_lt hI) (e.symm.injective h)))
    (measurableSet_singleton _)]
  simp [Measure.restrict_singleton, Measure.hausdorffMeasure_zero_singleton]

-- The top differentiability order here makes the test functions analytic.
private lemma zero_test {φ : E → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (hs : tsupport φ ⊆ D) : φ = 0 := by
  have he : φ =ᶠ[𝓝 (e.symm 2)] 0 := by
    have hn : Dᶜ ∈ 𝓝 (e.symm 2) := by
      apply Filter.mem_of_superset ((isOpen_Ioi.preimage e.continuous).mem_nhds
        (show e.symm 2 ∈ e ⁻¹' Ioi (1 : ℝ) by simp))
      intro x hx
      exact fun hd ↦ (show 1 < e x from hx).not_ge hd.2.le
    filter_upwards [hn] with x hx
    by_contra h
    exact hx (hs (subset_tsupport φ h))
  exact funext fun x ↦ hφ.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ (e.symm 2)) he (Set.mem_univ x)

private lemma transfer (f : E → ℝ) :
    (∫ x in D, f x) = ∫ t in I, f (e.symm t) := by
  have h := e.symm.measurePreserving.setIntegral_preimage_emb
    e.symm.toHomeomorph.measurableEmbedding f D
  simpa [D, Set.preimage_preimage] using h.symm

private lemma green (φ : E → ℝ) (hφ : ContDiff ℝ ⊤ φ) :
    (∫ x in D, fderiv ℝ φ x x) =
      (volume D).toReal / (B univ).toReal * (∫ x, φ x ∂B) - ∫ x in D, φ x := by
  let ψ : ℝ → ℝ := φ ∘ e.symm
  have hψ : ContDiff ℝ ⊤ ψ := hφ.comp e.symm.toContinuousLinearEquiv.contDiff
  have hder (t : ℝ) : fderiv ℝ φ (e.symm t) (e.symm t) = t * deriv ψ t := by
    have h := ((hφ.differentiable (by simp) (e.symm t)).hasFDerivAt.comp_hasDerivAt t
      (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasDerivAt))
    have hh := h.deriv
    change deriv ψ t = _ at hh
    rw [hh]
    have hm : e.symm t = t • e.symm 1 := by
      rw [← map_smul]
      simp
    rw [hm, map_smul]
    rfl
  have hint : (∫ t in I, t * deriv ψ t) =
      ψ (-1) + ψ 1 - ∫ t in I, ψ t := by
    simp only [I, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)), ←
      intervalIntegral.integral_of_le hI.le]
    have hc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    have hprod := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      (continuous_id.continuousOn : ContinuousOn (fun t : ℝ ↦ t) _)
      hψ.continuous.continuousOn
      (fun t _ ↦ hasDerivAt_id t)
      (fun t _ ↦ (hψ.differentiable (by simp) t).hasDerivAt)
      (continuous_const.intervalIntegrable (-1) 1) (hc.intervalIntegrable (-1) 1)
    simp only [id_eq, one_mul, neg_one_mul] at hprod
    have hc' : Continuous (fun t ↦ t * deriv ψ t) := continuous_id.mul hc
    rw [intervalIntegral.integral_add (hψ.continuous.intervalIntegrable (-1) 1)
      (hc'.intervalIntegrable (-1) 1)] at hprod
    linarith
  have hB : B univ = 2 := by norm_num [boundaryD, Measure.add_apply]
  have hBint : (∫ x, φ x ∂B) = ψ (-1) + ψ 1 := by
    rw [boundaryD, integral_add_measure]
    · simp [ψ]
    all_goals exact integrable_dirac (by simp)
  rw [transfer, transfer, volD, hB, hBint]
  simp_rw [hder]
  simpa [ψ] using hint

private lemma not_convex : ¬ ∃ v : E → ℝ, ConvexOn ℝ D v ∧ u =ᵐ[volume.restrict D] v := by
  rintro ⟨v, hv, huv⟩
  have hu : Continuous u := (e.continuous.pow 2).neg
  have heq : EqOn u v D := Measure.eqOn_of_ae_eq huv hu.continuousOn (hv.continuousOn openD)
    (by rw [openD.interior_eq]; exact subset_closure)
  have hl := memD (-(1/2)) (by norm_num [I])
  have hr := memD (1/2) (by norm_num [I])
  have hz := memD 0 (by norm_num [I])
  have hm : (1/2 : ℝ) • e.symm (-(1/2)) + (1/2 : ℝ) • e.symm (1/2) = e.symm 0 := by
    apply e.injective
    simp
  have hh := hv.2 hl hr (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  rw [hm, ← heq hl, ← heq hr, ← heq hz] at hh
  norm_num [u, smul_eq_mul] at hh

private lemma memLpD {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) (hb : ∀ x ∈ D, ‖f x‖ ≤ 1) : MemLp f 2 (volume.restrict D) := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ, volD]
    simp⟩
  exact MemLp.of_bound hf.aestronglyMeasurable 1 ((ae_restrict_iff' openD.measurableSet).mpr
    (Eventually.of_forall hb))

end NeumannInterval

open NeumannInterval in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328319.main) := by
  intro h
  apply not_convex
  refine h 1 (by decide) D ⟨e.symm 0, memD 0 (by norm_num [I])⟩ openD ?_ ?_ ?_ ?_ ?_ ?_ u ?_
  · apply (e.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).isBounded.subset
    exact preimage_mono Ioo_subset_Icc_self
  · exact (convex_Ioo _ _).linear_preimage e.toLinearEquiv.toLinearMap
  · rw [volD]
    norm_num
  · rw [volD]
    simp
  · change 0 < B univ
    simp [boundaryD, Measure.add_apply]
  · change B univ < ⊤
    simp [boundaryD, Measure.add_apply]
  · refine ⟨memLpD (e.continuous.pow 2).neg ?_, id, memLpD continuous_id ?_, ?_, ?_⟩
    · intro x hx
      have ha : |e x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      simp only [u, Real.norm_eq_abs, abs_neg, abs_pow]
      nlinarith [abs_nonneg (e x)]
    · intro x hx
      change ‖x‖ ≤ 1
      rw [← e.norm_map x, Real.norm_eq_abs]
      exact abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    · intro φ v hφ hs
      rw [zero_test hφ hs]
      simp
    · exact green
