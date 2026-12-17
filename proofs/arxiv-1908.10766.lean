import OMAStatements.S_arxiv_1908_10766
import Mathlib

/-!
Since U is open and misses the open ball of radius √ε, it misses the closed ball too, so
ε < ‖x‖² on U. The map Φ ε is x ↦ ψ(‖x‖²) • x with ψ(t) = √((t - ε)/t). On U it is injective
(‖Φ x‖² = ‖x‖² - ε recovers the norm, hence the scalar) and differentiable with derivative
c • id + (2 c') ⟨x, ·⟩ x where c = ψ(‖x‖²), c' = ψ'(‖x‖²). In the standard basis this has
determinant c² + 2 c c' ‖x‖² = (t - ε)/t + ε/t = 1. The change of variables formula for
injective differentiable maps then gives the equality of areas.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10766.main := by
  intro ε U hε hU hdisj
  have hΦ : OMA.S_arxiv_1908_10766.Φ ε =
      fun y : EuclideanSpace ℝ (Fin 2) => √((‖y‖ ^ 2 - ε) / ‖y‖ ^ 2) • y := by
    funext y
    unfold OMA.S_arxiv_1908_10766.Φ
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg y)]
  have hbig : ∀ x ∈ U, ε < ‖x‖ ^ 2 := by
    intro x hx
    have hs : √ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have h1 : U ⊆ interior (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (√ε))ᶜ :=
      interior_maximal hdisj.subset_compl_right hU
    rw [interior_compl, closure_ball _ hs] at h1
    have h2 : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (√ε) := h1 hx
    rw [mem_closedBall_zero_iff, not_le] at h2
    nlinarith [Real.sqrt_nonneg ε, Real.sq_sqrt hε.le, h2]
  have hnormG : ∀ x ∈ U, ‖√((‖x‖ ^ 2 - ε) / ‖x‖ ^ 2) • x‖ ^ 2 = ‖x‖ ^ 2 - ε := by
    intro x hx
    have ht := hbig x hx
    have hpos : 0 < ‖x‖ ^ 2 := hε.trans ht
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ht.le) hpos.le)]
    linear_combination (‖x‖ ^ 2 - ε) * (inv_mul_cancel₀ hpos.ne')
  have hinj : Set.InjOn
      (fun y : EuclideanSpace ℝ (Fin 2) => √((‖y‖ ^ 2 - ε) / ‖y‖ ^ 2) • y) U := by
    intro x hx y hy hxy
    have hxy' : √((‖x‖ ^ 2 - ε) / ‖x‖ ^ 2) • x = √((‖y‖ ^ 2 - ε) / ‖y‖ ^ 2) • y := hxy
    have h1 := hnormG x hx
    rw [hxy', hnormG y hy] at h1
    have h2 : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by linarith
    rw [h2] at hxy'
    have hc : √((‖x‖ ^ 2 - ε) / ‖x‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr (hbig x hx)) (hε.trans (hbig x hx)))).ne'
    exact (smul_right_inj hc).mp hxy'
  have halg : ∀ t c : ℝ, t ≠ 0 → c ≠ 0 → c ^ 2 = (t - ε) / t →
      c ^ 2 + 2 * c * ((1 * t - (t - ε) * 1) / t ^ 2 / (2 * c)) * t = 1 := by
    intro t c ht hc hc2
    linear_combination hc2 + (ε * t⁻¹ ^ 2 * t) * (mul_inv_cancel₀ hc) +
      (1 + ε * t⁻¹) * (mul_inv_cancel₀ ht)
  have hdetgen : ∀ (x : EuclideanSpace ℝ (Fin 2)) (c c' : ℝ)
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ), (∀ v, L v = c' * (2 * inner ℝ x v)) →
      c ^ 2 + 2 * c * c' * ‖x‖ ^ 2 = 1 →
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + L.smulRight x).det = 1 := by
    intro x c c' L hL hrel
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hrel
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hL, EuclideanSpace.inner_single_right]
    linear_combination hrel
  have hderiv : ∀ x ∈ U,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => √((‖y‖ ^ 2 - ε) / ‖y‖ ^ 2) • y)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => √((‖y‖ ^ 2 - ε) / ‖y‖ ^ 2) • y) x) x ∧
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => √((‖y‖ ^ 2 - ε) / ‖y‖ ^ 2) • y) x).det
        = 1 := by
    intro x hx
    have ht := hbig x hx
    have ht0 : ‖x‖ ^ 2 ≠ 0 := (hε.trans ht).ne'
    have hq : 0 < (‖x‖ ^ 2 - ε) / ‖x‖ ^ 2 := div_pos (sub_pos.mpr ht) (hε.trans ht)
    have hc0 : √((‖x‖ ^ 2 - ε) / ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have hψ : HasDerivAt (fun t : ℝ => √((t - ε) / t))
        ((1 * ‖x‖ ^ 2 - (‖x‖ ^ 2 - ε) * 1) / (‖x‖ ^ 2) ^ 2 /
          (2 * √((‖x‖ ^ 2 - ε) / ‖x‖ ^ 2))) (‖x‖ ^ 2) :=
      (((hasDerivAt_id' (‖x‖ ^ 2)).sub_const ε).div (hasDerivAt_id' (‖x‖ ^ 2)) ht0).sqrt hq.ne'
    have hN : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hc := hψ.comp_hasFDerivAt x hN
    have hG : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => √((‖y‖ ^ 2 - ε) / ‖y‖ ^ 2) • y)
        _ x := hc.smul (hasFDerivAt_id x)
    have hrel := halg (‖x‖ ^ 2) (√((‖x‖ ^ 2 - ε) / ‖x‖ ^ 2)) ht0 hc0 (Real.sq_sqrt hq.le)
    refine ⟨hG.differentiableAt.hasFDerivAt, ?_⟩
    rw [hG.fderiv]
    refine hdetgen x _ _ _ ?_ hrel
    intro v
    simp
  rw [hΦ]
  calc MeasureTheory.volume
        ((fun y : EuclideanSpace ℝ (Fin 2) => √((‖y‖ ^ 2 - ε) / ‖y‖ ^ 2) • y) '' U)
      = ∫⁻ x in U, ENNReal.ofReal |(fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin 2) => √((‖y‖ ^ 2 - ε) / ‖y‖ ^ 2) • y) x).det| :=
        (MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image MeasureTheory.volume
          hU.measurableSet (fun x hx => (hderiv x hx).1.hasFDerivWithinAt) hinj).symm
    _ = ∫⁻ _ in U, 1 := MeasureTheory.setLIntegral_congr_fun hU.measurableSet
        (fun x hx => by simp only [(hderiv x hx).2, abs_one, ENNReal.ofReal_one])
    _ = MeasureTheory.volume U := MeasureTheory.setLIntegral_one U
