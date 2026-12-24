import OMAReductions.R_mo_510794_R1

-- Credit: @waleed91919

/-
Proof of OMA.R_mo_510794_R1.H3: Heinz vertical flux inequality `H * r ≤ 1` for an immersed
constant mean curvature `H` disk spanning a horizontal circle of radius `r`.

Method:
1. Signed mean curvature is continuous on connected `D2` with constant absolute value `H > 0`,
   hence constant (`+H` or `-H`).
2. Pointwise Laplace-Beltrami identity in arbitrary coordinates:
   `∂_0 P + ∂_1 Q = 2 * h_signed * (cross3 u0 u1)_2` where
   `P = (G * u0_2 - F * u1_2) / √(EG - F²)` and `Q = (E * u1_2 - F * u0_2) / √(EG - F²)`.
3. Polar Green's lemma on `[0, 1] × [0, 2π]` via 1D FTC and Fubini applied to `(P, Q)` and
   to `P2 = (u_0 * u1_1 - u_1 * u1_0) / 2`, `Q2 = (u_1 * u0_0 - u_0 * u0_1) / 2`.
4. On `S1`, `c(θ) = u(cos θ, sin θ)` stays on the circle `{q_2 = z, q_0² + q_1² = r²}` with
   `c'(θ) ≠ 0`, giving `|P cos θ + Q sin θ| ≤ ‖c'(θ)‖` and `|c_0 c'_1 - c_1 c'_0| = r * ‖c'(θ)‖ > 0`
   of constant sign, hence `H * r * ∫ ‖c'‖ ≤ ∫ ‖c'‖` and `H * r ≤ 1`.
-/

namespace OMA.P_mo_510794_H3

open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real

private noncomputable def e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private noncomputable def e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private noncomputable def pderivS (j : Fin 2) (f : E2 → ℝ) (p : E2) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single j 1)

private noncomputable def polar (r θ : ℝ) : E2 :=
  (r * Real.cos θ) • e0 + (r * Real.sin θ) • e1

private lemma e0_apply_zero : e0 0 = 1 := by simp [e0]
private lemma e0_apply_one : e0 1 = 0 := by simp [e0]
private lemma e1_apply_zero : e1 0 = 0 := by simp [e1]
private lemma e1_apply_one : e1 1 = 1 := by simp [e1]

private lemma polar_apply_zero (r θ : ℝ) : polar r θ 0 = r * Real.cos θ := by
  simp [polar, e0_apply_zero, e1_apply_zero]

private lemma polar_apply_one (r θ : ℝ) : polar r θ 1 = r * Real.sin θ := by
  simp [polar, e0_apply_one, e1_apply_one]

private lemma norm_polar_sq (r θ : ℝ) : ‖polar r θ‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, polar_apply_zero, polar_apply_one]
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma polar_mem_D2 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) : polar r θ ∈ D2 := by
  rw [D2, Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖polar r θ‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_polar_sq]
    nlinarith
  nlinarith [norm_nonneg (polar r θ)]

private lemma polar_one_mem_S1 (θ : ℝ) : polar 1 θ ∈ S1 := by
  rw [S1, Metric.mem_sphere, dist_zero_right]
  have hsq : ‖polar 1 θ‖ ^ 2 = 1 ^ 2 := by
    rw [norm_polar_sq]
  nlinarith [norm_nonneg (polar 1 θ)]

private lemma polar_periodic (r : ℝ) : polar r (2 * π) = polar r 0 := by
  ext i
  fin_cases i
  · simp [polar_apply_zero]
  · simp [polar_apply_one]

private lemma continuous_polar : Continuous (fun p : ℝ × ℝ => polar p.1 p.2) := by
  unfold polar
  fun_prop

private lemma hasDerivAt_polar_r (r θ : ℝ) :
    HasDerivAt (fun t => polar t θ) (Real.cos θ • e0 + Real.sin θ • e1) r := by
  have h0 : HasDerivAt (fun t : ℝ => (t * Real.cos θ) • e0) (Real.cos θ • e0) r := by
    simpa using ((hasDerivAt_id r).mul_const (Real.cos θ)).smul_const e0
  have h1 : HasDerivAt (fun t : ℝ => (t * Real.sin θ) • e1) (Real.sin θ • e1) r := by
    simpa using ((hasDerivAt_id r).mul_const (Real.sin θ)).smul_const e1
  exact h0.add h1

private lemma hasDerivAt_polar_theta (r θ : ℝ) :
    HasDerivAt (fun t => polar r t) ((-(r * Real.sin θ)) • e0 + (r * Real.cos θ) • e1) θ := by
  have h0 : HasDerivAt (fun t : ℝ => (r * Real.cos t) • e0) ((-(r * Real.sin θ)) • e0) θ := by
    have hc : HasDerivAt (fun t : ℝ => r * Real.cos t) (-(r * Real.sin θ)) θ := by
      simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
    exact hc.smul_const e0
  have h1 : HasDerivAt (fun t : ℝ => (r * Real.sin t) • e1) ((r * Real.cos θ) • e1) θ := by
    have hs : HasDerivAt (fun t : ℝ => r * Real.sin t) (r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul r
    exact hs.smul_const e1
  exact h0.add h1

private lemma hasDerivAt_comp_polar_r {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E2 → F} {r θ : ℝ} (hf : DifferentiableAt ℝ f (polar r θ)) :
    HasDerivAt (fun t => f (polar t θ))
      (Real.cos θ • fderiv ℝ f (polar r θ) e0 + Real.sin θ • fderiv ℝ f (polar r θ) e1) r := by
  have h := hf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polar_r r θ)
  simpa [Function.comp_def, map_add, map_smul] using h

private lemma hasDerivAt_comp_polar_theta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E2 → F} {r θ : ℝ} (hf : DifferentiableAt ℝ f (polar r θ)) :
    HasDerivAt (fun t => f (polar r t))
      ((-(r * Real.sin θ)) • fderiv ℝ f (polar r θ) e0 +
        (r * Real.cos θ) • fderiv ℝ f (polar r θ) e1) θ := by
  have h := hf.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polar_theta r θ)
  simpa [Function.comp_def, map_add, map_smul] using h

private lemma hasDerivAt_scalar_polar_r {f : E2 → ℝ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f (polar r θ)) :
    HasDerivAt (fun t => f (polar t θ))
      (Real.cos θ * pderivS 0 f (polar r θ) + Real.sin θ * pderivS 1 f (polar r θ)) r := by
  simpa [pderivS, e0, e1, smul_eq_mul] using hasDerivAt_comp_polar_r hf

private lemma hasDerivAt_scalar_polar_theta {f : E2 → ℝ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f (polar r θ)) :
    HasDerivAt (fun t => f (polar r t))
      (-(r * Real.sin θ) * pderivS 0 f (polar r θ) +
        (r * Real.cos θ) * pderivS 1 f (polar r θ)) θ := by
  simpa [pderivS, e0, e1, smul_eq_mul] using hasDerivAt_comp_polar_theta hf

private lemma intervalIntegral_swap_continuous {F : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ r in a..b, ∫ θ in c..d, F r θ) = ∫ θ in c..d, ∫ r in a..b, F r θ := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint_Icc : IntegrableOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc c d)
      (volume.prod volume) :=
    hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact hint_Icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma polar_green {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U)
    {P Q : E2 → ℝ} (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
        r * (pderivS 0 P (polar r θ) + pderivS 1 Q (polar r θ))) =
      ∫ θ in (0 : ℝ)..(2 * π),
        (P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ) := by
  have hP_diff : ∀ p ∈ D2, DifferentiableAt ℝ P p := fun p hp =>
    (hP.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hDU hp))
  have hQ_diff : ∀ p ∈ D2, DifferentiableAt ℝ Q p := fun p hp =>
    (hQ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hDU hp))
  have hP_cont : ContinuousOn P D2 := hP.continuousOn.mono hDU
  have hQ_cont : ContinuousOn Q D2 := hQ.continuousOn.mono hDU
  have hP0_cont : ContinuousOn (pderivS 0 P) D2 := by
    have hfd : ContinuousOn (fderiv ℝ P) U := by
      have h1 := hP.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
      refine h1.congr fun p hp => ?_
      exact (fderivWithin_of_isOpen hU hp).symm
    exact ((ContinuousLinearMap.apply ℝ ℝ e0).continuous.comp_continuousOn hfd).mono hDU
  have hP1_cont : ContinuousOn (pderivS 1 P) D2 := by
    have hfd : ContinuousOn (fderiv ℝ P) U := by
      have h1 := hP.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
      refine h1.congr fun p hp => ?_
      exact (fderivWithin_of_isOpen hU hp).symm
    exact ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.comp_continuousOn hfd).mono hDU
  have hQ0_cont : ContinuousOn (pderivS 0 Q) D2 := by
    have hfd : ContinuousOn (fderiv ℝ Q) U := by
      have h1 := hQ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
      refine h1.congr fun p hp => ?_
      exact (fderivWithin_of_isOpen hU hp).symm
    exact ((ContinuousLinearMap.apply ℝ ℝ e0).continuous.comp_continuousOn hfd).mono hDU
  have hQ1_cont : ContinuousOn (pderivS 1 Q) D2 := by
    have hfd : ContinuousOn (fderiv ℝ Q) U := by
      have h1 := hQ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
      refine h1.congr fun p hp => ?_
      exact (fderivWithin_of_isOpen hU hp).symm
    exact ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.comp_continuousOn hfd).mono hDU
  let f : ℝ → ℝ → ℝ := fun r θ => r * (P (polar r θ) * Real.cos θ + Q (polar r θ) * Real.sin θ)
  let g : ℝ → ℝ → ℝ := fun r θ => -P (polar r θ) * Real.sin θ + Q (polar r θ) * Real.cos θ
  let fr : ℝ → ℝ → ℝ := fun r θ =>
    (P (polar r θ) * Real.cos θ + Q (polar r θ) * Real.sin θ) +
    r * ((Real.cos θ * pderivS 0 P (polar r θ) + Real.sin θ * pderivS 1 P (polar r θ)) * Real.cos θ +
      (Real.cos θ * pderivS 0 Q (polar r θ) + Real.sin θ * pderivS 1 Q (polar r θ)) * Real.sin θ)
  let gθ : ℝ → ℝ → ℝ := fun r θ =>
    -(P (polar r θ) * Real.cos θ + Q (polar r θ) * Real.sin θ) +
    (-(-(r * Real.sin θ) * pderivS 0 P (polar r θ) +
        (r * Real.cos θ) * pderivS 1 P (polar r θ)) * Real.sin θ +
      (-(r * Real.sin θ) * pderivS 0 Q (polar r θ) +
        (r * Real.cos θ) * pderivS 1 Q (polar r θ)) * Real.cos θ)
  have hsum_eq : ∀ r θ : ℝ,
      fr r θ + gθ r θ = r * (pderivS 0 P (polar r θ) + pderivS 1 Q (polar r θ)) := by
    intro r θ
    dsimp only [fr, gθ]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination
      r * (pderivS 0 P (polar r θ) + pderivS 1 Q (polar r θ)) * hcs
  let rect : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * π)
  have hmaps : MapsTo (fun p : ℝ × ℝ => polar p.1 p.2) rect D2 := by
    rintro ⟨r, θ⟩ ⟨⟨hr0, hr1⟩, _⟩
    exact polar_mem_D2 hr0 hr1 θ
  have hfr_cont : ContinuousOn (Function.uncurry fr) rect := by
    have hp := hP_cont.comp continuous_polar.continuousOn hmaps
    have hq := hQ_cont.comp continuous_polar.continuousOn hmaps
    have hp0 := hP0_cont.comp continuous_polar.continuousOn hmaps
    have hp1 := hP1_cont.comp continuous_polar.continuousOn hmaps
    have hq0 := hQ0_cont.comp continuous_polar.continuousOn hmaps
    have hq1 := hQ1_cont.comp continuous_polar.continuousOn hmaps
    have hfst : ContinuousOn (fun p : ℝ × ℝ => p.1) rect := continuous_fst.continuousOn
    have hcos : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) rect :=
      (Real.continuous_cos.comp continuous_snd).continuousOn
    have hsin : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) rect :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    exact (hp.mul hcos |>.add (hq.mul hsin)).add
      (hfst.mul (((hcos.mul hp0).add (hsin.mul hp1)).mul hcos |>.add
        (((hcos.mul hq0).add (hsin.mul hq1)).mul hsin)))
  have hgθ_cont : ContinuousOn (Function.uncurry gθ) rect := by
    have hp := hP_cont.comp continuous_polar.continuousOn hmaps
    have hq := hQ_cont.comp continuous_polar.continuousOn hmaps
    have hp0 := hP0_cont.comp continuous_polar.continuousOn hmaps
    have hp1 := hP1_cont.comp continuous_polar.continuousOn hmaps
    have hq0 := hQ0_cont.comp continuous_polar.continuousOn hmaps
    have hq1 := hQ1_cont.comp continuous_polar.continuousOn hmaps
    have hfst : ContinuousOn (fun p : ℝ × ℝ => p.1) rect := continuous_fst.continuousOn
    have hcos : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) rect :=
      (Real.continuous_cos.comp continuous_snd).continuousOn
    have hsin : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) rect :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    exact ((hp.mul hcos).add (hq.mul hsin)).neg.add
      ((((hfst.mul hsin).neg.mul hp0).add ((hfst.mul hcos).mul hp1)).neg.mul hsin |>.add
        ((((hfst.mul hsin).neg.mul hq0).add ((hfst.mul hcos).mul hq1)).mul hcos))
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hftc_r : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
      ∫ r in (0 : ℝ)..1, fr r θ = P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ := by
    intro θ hθ
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => f t θ) (fr r θ) r := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      have hmem : polar r θ ∈ D2 := polar_mem_D2 hr.1 hr.2 θ
      have hdP := hasDerivAt_scalar_polar_r (hP_diff _ hmem)
      have hdQ := hasDerivAt_scalar_polar_r (hQ_diff _ hmem)
      have hcomb : HasDerivAt
          (fun t => P (polar t θ) * Real.cos θ + Q (polar t θ) * Real.sin θ) _ r :=
        (hdP.mul_const (Real.cos θ)).add (hdQ.mul_const (Real.sin θ))
      have hmul : HasDerivAt (fun t => f t θ) _ r := (hasDerivAt_id r).mul hcomb
      exact hmul.congr_deriv (by dsimp only [fr, id]; ring)
    have hint : IntervalIntegrable (fun r => fr r θ) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      change ContinuousOn (Function.uncurry fr ∘ fun r : ℝ => (r, θ)) (Set.Icc (0 : ℝ) 1)
      exact hfr_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hr, hθ⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [f]
  have hftc_θ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * π), gθ r θ = 0 := by
    intro r hr
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π), HasDerivAt (fun t => g r t) (gθ r θ) θ := by
      intro θ _
      have hmem : polar r θ ∈ D2 := polar_mem_D2 hr.1 hr.2 θ
      have hdP := hasDerivAt_scalar_polar_theta (hP_diff _ hmem)
      have hdQ := hasDerivAt_scalar_polar_theta (hQ_diff _ hmem)
      have h1 : HasDerivAt (fun t => -P (polar r t) * Real.sin t) _ θ :=
        (hdP.neg).mul (Real.hasDerivAt_sin θ)
      have h2 : HasDerivAt (fun t => Q (polar r t) * Real.cos t) _ θ :=
        hdQ.mul (Real.hasDerivAt_cos θ)
      have hadd : HasDerivAt (fun t => g r t) _ θ := h1.add h2
      exact hadd.congr_deriv (by simp only [Pi.neg_apply]; dsimp only [gθ]; ring)
    have hint : IntervalIntegrable (fun θ => gθ r θ) volume 0 (2 * π) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hpi]
      change ContinuousOn (Function.uncurry gθ ∘ fun θ : ℝ => (r, θ)) (Set.Icc (0 : ℝ) (2 * π))
      exact hgθ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ => ⟨hr, hθ⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [g, polar_periodic]
  have hstep1 :
      (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
          r * (pderivS 0 P (polar r θ) + pderivS 1 Q (polar r θ))) =
        ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π), (fr r θ + gθ r θ) := by
    simp_rw [hsum_eq]
  rw [hstep1]
  have hstep2 :
      (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π), (fr r θ + gθ r θ)) =
        ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π), fr r θ := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
    have hif : IntervalIntegrable (fun θ => fr r θ) volume 0 (2 * π) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hpi]
      change ContinuousOn (Function.uncurry fr ∘ fun θ : ℝ => (r, θ)) (Set.Icc (0 : ℝ) (2 * π))
      exact hfr_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ => ⟨hr, hθ⟩)
    have hig : IntervalIntegrable (fun θ => gθ r θ) volume 0 (2 * π) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hpi]
      change ContinuousOn (Function.uncurry gθ ∘ fun θ : ℝ => (r, θ)) (Set.Icc (0 : ℝ) (2 * π))
      exact hgθ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ => ⟨hr, hθ⟩)
    rw [intervalIntegral.integral_add hif hig, hftc_θ r hr, add_zero]
  rw [hstep2, intervalIntegral_swap_continuous (by norm_num) hpi hfr_cont]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le hpi] at hθ
  exact hftc_r θ hθ

private lemma inner_E3_eq (a b : E3) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

private lemma cross3_apply_zero (a b : E3) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross3]

private lemma cross3_apply_one (a b : E3) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross3]

private lemma cross3_apply_two (a b : E3) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross3]

private lemma det1_eq_norm_cross3_sq (a b : E3) :
    inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2 = ‖cross3 a b‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    cross3_apply_zero, cross3_apply_one, cross3_apply_two,
    inner_E3_eq, inner_E3_eq, inner_E3_eq]
  ring

private lemma det1_pos_of_inj {u : E2 → E3} {p : E2}
    (hinj : Function.Injective (fderiv ℝ u p)) :
    0 < inner ℝ (pderiv2 0 u p) (pderiv2 0 u p) *
        inner ℝ (pderiv2 1 u p) (pderiv2 1 u p) -
        (inner ℝ (pderiv2 0 u p) (pderiv2 1 u p)) ^ 2 := by
  rw [det1_eq_norm_cross3_sq]
  refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
  intro hcr
  set a := pderiv2 0 u p
  set b := pderiv2 1 u p
  have ha0 : a ≠ 0 := by
    intro h
    have : (e0 : E2) = 0 := hinj (by simpa [a, pderiv2, e0] using h)
    have h0 := congrArg (fun v : E2 => v 0) this
    simp [e0_apply_zero] at h0
  have hsq : inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2 = 0 := by
    rw [det1_eq_norm_cross3_sq, hcr, norm_zero, zero_pow two_ne_zero]
  have haa : 0 < inner ℝ a a := real_inner_self_pos.mpr ha0
  let c : ℝ := inner ℝ a b / inner ℝ a a
  have hcomb : b - c • a = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    have hba : inner ℝ b a = inner ℝ a b := real_inner_comm a b
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial, hba]
    dsimp only [c]
    field_simp [haa.ne']
    nlinarith only [hsq]
  have hlin : fderiv ℝ u p (e1 - c • e0) = 0 := by
    rw [map_sub, map_smul]
    exact hcomb
  have hvec : e1 - c • e0 = 0 := hinj (by simpa using hlin)
  have h1 := congrArg (fun v : E2 => v 1) hvec
  simp [e0_apply_one, e1_apply_one] at h1

private lemma laplace_beltrami_alg
    (a0 a1 a2 b0 b1 b2 x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℝ) :
    let E := a0 ^ 2 + a1 ^ 2 + a2 ^ 2
    let F := a0 * b0 + a1 * b1 + a2 * b2
    let G := b0 ^ 2 + b1 ^ 2 + b2 ^ 2
    let det1 := E * G - F ^ 2
    let cr0 := a1 * b2 - a2 * b1
    let cr1 := a2 * b0 - a0 * b2
    let cr2 := a0 * b1 - a1 * b0
    let E0 := 2 * (x0 * a0 + x1 * a1 + x2 * a2)
    let E1 := 2 * (y0 * a0 + y1 * a1 + y2 * a2)
    let F0 := (x0 * b0 + x1 * b1 + x2 * b2) + (a0 * y0 + a1 * y1 + a2 * y2)
    let F1 := (y0 * b0 + y1 * b1 + y2 * b2) + (a0 * z0 + a1 * z1 + a2 * z2)
    let G0 := 2 * (y0 * b0 + y1 * b1 + y2 * b2)
    let G1 := 2 * (z0 * b0 + z1 * b1 + z2 * b2)
    let D0 := E0 * G + E * G0 - 2 * F * F0
    let D1 := E1 * G + E * G1 - 2 * F * F1
    let num0 := 2 * det1 * (G0 * a2 + G * x2 - F0 * b2 - F * y2) - (G * a2 - F * b2) * D0
    let num1 := 2 * det1 * (E1 * b2 + E * z2 - F1 * a2 - F * y2) - (E * b2 - F * a2) * D1
    let L' := x0 * cr0 + x1 * cr1 + x2 * cr2
    let M' := y0 * cr0 + y1 * cr1 + y2 * cr2
    let N' := z0 * cr0 + z1 * cr1 + z2 * cr2
    num0 + num1 = 2 * (E * N' - 2 * F * M' + G * L') * cr2 := by
  dsimp only
  ring

private lemma pderiv2_symm {U : Set E2} (hU : IsOpen U) {u : E2 → E3}
    (hu : ContDiffOn ℝ ∞ u U) {p : E2} (hp : p ∈ U) :
    pderiv2 1 (pderiv2 0 u) p = pderiv2 0 (pderiv2 1 u) p := by
  have hu_at : ContDiffAt ℝ 2 u p :=
    (hu.contDiffAt (hU.mem_nhds hp)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hev : ∀ᶠ q in 𝓝 p, HasFDerivAt u (fderiv ℝ u q) q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact ((hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ u) p := by
    have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ u) p := hu_at.fderiv_right (by norm_num)
    exact hfd_cd.differentiableAt one_ne_zero
  have hsymm := second_derivative_symmetric_of_eventually hev hfd_at.hasFDerivAt e1 e0
  have h10 : pderiv2 1 (pderiv2 0 u) p = fderiv ℝ (fderiv ℝ u) p e1 e0 := by
    have h := (hfd_at.hasFDerivAt.clm_apply (hasFDerivAt_const e0 p)).fderiv
    change fderiv ℝ (fun y => fderiv ℝ u y e0) p e1 = fderiv ℝ (fderiv ℝ u) p e1 e0
    rw [h]
    simp
  have h01 : pderiv2 0 (pderiv2 1 u) p = fderiv ℝ (fderiv ℝ u) p e0 e1 := by
    have h := (hfd_at.hasFDerivAt.clm_apply (hasFDerivAt_const e1 p)).fderiv
    change fderiv ℝ (fun y => fderiv ℝ u y e1) p e0 = fderiv ℝ (fderiv ℝ u) p e0 e1
    rw [h]
    simp
  rw [h10, h01, hsymm]

private lemma contDiffOn_pderiv2 {U : Set E2} (hU : IsOpen U) {u : E2 → E3}
    (hu : ContDiffOn ℝ ∞ u U) (j : Fin 2) :
    ContDiffOn ℝ ∞ (pderiv2 j u) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ u) U := by
    have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ u U) U :=
      hu.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
    refine h1.congr fun p hp => ?_
    exact (fderivWithin_of_isOpen hU hp).symm
  exact (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn hfd

private lemma contDiffOn_coord {U : Set E2} {f : E2 → E3} (hf : ContDiffOn ℝ ∞ f U) (k : Fin 3) :
    ContDiffOn ℝ ∞ (fun p => f p k) U := by
  simpa [Function.comp_def] using (EuclideanSpace.proj k).contDiff.comp_contDiffOn hf

private lemma pderivS_coord {u : E2 → E3} {p : E2} (j : Fin 2) (k : Fin 3)
    (hu : DifferentiableAt ℝ u p) :
    pderivS j (fun q => u q k) p = pderiv2 j u p k := by
  let proj : E3 →L[ℝ] ℝ := EuclideanSpace.proj k
  have h := (proj.hasFDerivAt.comp p hu.hasFDerivAt).fderiv
  change fderiv ℝ (proj ∘ u) p (EuclideanSpace.single j 1) =
    proj (fderiv ℝ u p (EuclideanSpace.single j 1))
  rw [h]
  rfl

private lemma pderivS_inner {f g : E2 → E3} {p : E2} (j : Fin 2)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivS j (fun q => inner ℝ (f q) (g q)) p =
      inner ℝ (pderiv2 j f p) (g p) + inner ℝ (f p) (pderiv2 j g p) := by
  have h := (hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv
  unfold pderivS pderiv2
  rw [h]
  simp [real_inner_comm, add_comm]

private lemma pderivS_add {f g : E2 → ℝ} {p : E2} (j : Fin 2)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivS j (fun q => f q + g q) p = pderivS j f p + pderivS j g p := by
  have h : HasFDerivAt (fun q => f q + g q) (fderiv ℝ f p + fderiv ℝ g p) p :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  unfold pderivS
  rw [h.fderiv]
  rfl

private lemma pderivS_sub {f g : E2 → ℝ} {p : E2} (j : Fin 2)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivS j (fun q => f q - g q) p = pderivS j f p - pderivS j g p := by
  have h : HasFDerivAt (fun q => f q - g q) (fderiv ℝ f p - fderiv ℝ g p) p :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  unfold pderivS
  rw [h.fderiv]
  rfl

private lemma pderivS_mul {f g : E2 → ℝ} {p : E2} (j : Fin 2)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivS j (fun q => f q * g q) p = pderivS j f p * g p + f p * pderivS j g p := by
  have h : HasFDerivAt (fun q => f q * g q)
      (f p • fderiv ℝ g p + g p • fderiv ℝ f p) p :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  unfold pderivS
  rw [h.fderiv]
  simp [smul_eq_mul, mul_comm, add_comm]

private lemma pderivS_div_const {f : E2 → ℝ} {p : E2} (j : Fin 2) (c : ℝ)
    (hf : DifferentiableAt ℝ f p) :
    pderivS j (fun q => f q / c) p = pderivS j f p / c := by
  have h : HasFDerivAt (fun q => f q / c) (c⁻¹ • fderiv ℝ f p) p := by
    simpa only [div_eq_mul_inv, mul_comm] using hf.hasFDerivAt.const_mul c⁻¹
  unfold pderivS
  rw [h.fderiv]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma pderivS_div {f g : E2 → ℝ} {p : E2} (j : Fin 2)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    pderivS j (fun q => f q / g q) p =
      (pderivS j f p * g p - f p * pderivS j g p) / (g p) ^ 2 := by
  have hinv : HasFDerivAt (fun q => (g q)⁻¹) ((-(g p ^ 2)⁻¹) • fderiv ℝ g p) p := by
    simpa only [Function.comp_def] using
      (hasDerivAt_inv hg0).comp_hasFDerivAt p hg.hasFDerivAt
  have hmul : HasFDerivAt (fun q => f q * (g q)⁻¹)
      (f p • ((-(g p ^ 2)⁻¹) • fderiv ℝ g p) + (g p)⁻¹ • fderiv ℝ f p) p :=
    hf.hasFDerivAt.mul hinv
  have hdiv_eq : (fun q => f q / g q) = fun q => f q * (g q)⁻¹ :=
    funext fun q => div_eq_mul_inv (f q) (g q)
  unfold pderivS
  rw [hdiv_eq, hmul.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp [hg0]
  ring

private lemma pderivS_sqrt {f : E2 → ℝ} {p : E2} (j : Fin 2)
    (hf : DifferentiableAt ℝ f p) (hf0 : f p ≠ 0) :
    pderivS j (fun q => Real.sqrt (f q)) p = pderivS j f p / (2 * Real.sqrt (f p)) := by
  have h : HasFDerivAt (fun q => Real.sqrt (f q))
      ((1 / (2 * Real.sqrt (f p))) • fderiv ℝ f p) p := by
    simpa only [Function.comp_def, one_div] using
      (Real.hasDerivAt_sqrt hf0).comp_hasFDerivAt p hf.hasFDerivAt
  unfold pderivS
  rw [h.fderiv]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma boundary_flux_bound (u0 u1 : E3) (θ : ℝ)
    (hw2 : (-(Real.sin θ) • u0 + Real.cos θ • u1) 2 = 0)
    (hdet : 0 < inner ℝ u0 u0 * inner ℝ u1 u1 - (inner ℝ u0 u1) ^ 2) :
    let E := inner ℝ u0 u0
    let F := inner ℝ u0 u1
    let G := inner ℝ u1 u1
    let W := Real.sqrt (E * G - F ^ 2)
    |((G * u0 2 - F * u1 2) / W) * Real.cos θ +
        ((E * u1 2 - F * u0 2) / W) * Real.sin θ| ≤
      ‖-(Real.sin θ) • u0 + Real.cos θ • u1‖ := by
  dsimp only
  set E := inner ℝ u0 u0
  set F := inner ℝ u0 u1
  set G := inner ℝ u1 u1
  set det1 := E * G - F ^ 2
  set W := Real.sqrt det1
  have hWpos : 0 < W := Real.sqrt_pos.mpr hdet
  have hWsq : W ^ 2 = det1 := Real.sq_sqrt hdet.le
  set v : E3 := Real.cos θ • u0 + Real.sin θ • u1
  set w : E3 := -(Real.sin θ) • u0 + Real.cos θ • u1
  have hv0 : v 0 = Real.cos θ * u0 0 + Real.sin θ * u1 0 := by simp [v]
  have hv1 : v 1 = Real.cos θ * u0 1 + Real.sin θ * u1 1 := by simp [v]
  have hv2 : v 2 = Real.cos θ * u0 2 + Real.sin θ * u1 2 := by simp [v]
  have hw0 : w 0 = -(Real.sin θ) * u0 0 + Real.cos θ * u1 0 := by simp [w]
  have hw1 : w 1 = -(Real.sin θ) * u0 1 + Real.cos θ * u1 1 := by simp [w]
  have hcs := Real.cos_sq_add_sin_sq θ
  have hw2' : -(Real.sin θ) * u0 2 + Real.cos θ * u1 2 = 0 := by simpa [w] using hw2
  have hu0_0 : u0 0 = v 0 * Real.cos θ - w 0 * Real.sin θ := by
    rw [hv0, hw0]; linear_combination -u0 0 * hcs
  have hu0_1 : u0 1 = v 1 * Real.cos θ - w 1 * Real.sin θ := by
    rw [hv1, hw1]; linear_combination -u0 1 * hcs
  have hu0_2 : u0 2 = v 2 * Real.cos θ := by
    rw [hv2]; linear_combination -u0 2 * hcs - Real.sin θ * hw2'
  have hu1_0 : u1 0 = v 0 * Real.sin θ + w 0 * Real.cos θ := by
    rw [hv0, hw0]; linear_combination -u1 0 * hcs
  have hu1_1 : u1 1 = v 1 * Real.sin θ + w 1 * Real.cos θ := by
    rw [hv1, hw1]; linear_combination -u1 1 * hcs
  have hu1_2 : u1 2 = v 2 * Real.sin θ := by
    rw [hv2]; linear_combination -u1 2 * hcs + Real.cos θ * hw2'
  set e' : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  set f' : ℝ := v 0 * w 0 + v 1 * w 1
  set g' : ℝ := w 0 ^ 2 + w 1 ^ 2
  have hE : E = e' * Real.cos θ ^ 2 - 2 * f' * Real.cos θ * Real.sin θ + g' * Real.sin θ ^ 2 := by
    dsimp only [E, e', f', g']; rw [inner_E3_eq, hu0_0, hu0_1, hu0_2]; ring
  have hF : F = (e' - g') * Real.cos θ * Real.sin θ +
      f' * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    dsimp only [F, e', f', g']; rw [inner_E3_eq, hu0_0, hu0_1, hu0_2, hu1_0, hu1_1, hu1_2]; ring
  have hG : G = e' * Real.sin θ ^ 2 + 2 * f' * Real.cos θ * Real.sin θ + g' * Real.cos θ ^ 2 := by
    dsimp only [G, e', f', g']; rw [inner_E3_eq, hu1_0, hu1_1, hu1_2]; ring
  have hdet_vw : det1 = e' * g' - f' ^ 2 := by
    dsimp only [det1]
    rw [hE, hF, hG]
    have halg : (e' * Real.cos θ ^ 2 - 2 * f' * Real.cos θ * Real.sin θ + g' * Real.sin θ ^ 2) *
          (e' * Real.sin θ ^ 2 + 2 * f' * Real.cos θ * Real.sin θ + g' * Real.cos θ ^ 2) -
        ((e' - g') * Real.cos θ * Real.sin θ + f' * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) ^ 2 =
        (e' * g' - f' ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by ring
    rw [halg, hcs]
    ring
  have hnum_vw :
      (G * u0 2 - F * u1 2) * Real.cos θ + (E * u1 2 - F * u0 2) * Real.sin θ =
        g' * v 2 := by
    rw [hE, hF, hG, hu0_2, hu1_2]
    have halg : ((e' * Real.sin θ ^ 2 + 2 * f' * Real.cos θ * Real.sin θ + g' * Real.cos θ ^ 2) *
          (v 2 * Real.cos θ) -
        ((e' - g') * Real.cos θ * Real.sin θ + f' * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) *
          (v 2 * Real.sin θ)) * Real.cos θ +
        ((e' * Real.cos θ ^ 2 - 2 * f' * Real.cos θ * Real.sin θ + g' * Real.sin θ ^ 2) *
          (v 2 * Real.sin θ) -
        ((e' - g') * Real.cos θ * Real.sin θ + f' * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) *
          (v 2 * Real.cos θ)) * Real.sin θ =
        g' * v 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by ring
    rw [halg, hcs]
    ring
  have hnorm_w : ‖w‖ ^ 2 = g' := by
    dsimp only [g']
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hw2]
    ring
  have hcomb :
      ((G * u0 2 - F * u1 2) / W) * Real.cos θ +
          ((E * u1 2 - F * u0 2) / W) * Real.sin θ =
        (g' * v 2) / W := by
    rw [← hnum_vw]
    ring
  rw [hcomb, abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]
  have hsq_le : (g' * v 2) ^ 2 ≤ (‖w‖ * W) ^ 2 := by
    rw [mul_pow, mul_pow, hnorm_w, hWsq, hdet_vw]
    have hdiff : g' * (e' * g' - f' ^ 2) - g' ^ 2 * v 2 ^ 2 =
        g' * (v 0 * w 1 - v 1 * w 0) ^ 2 := by
      dsimp only [e', f', g']
      ring
    have hnn : 0 ≤ g' * (v 0 * w 1 - v 1 * w 0) ^ 2 := by
      have hg0 : 0 ≤ g' := by dsimp only [g']; positivity
      positivity
    linarith
  have habs_sq : |g' * v 2| ^ 2 ≤ (‖w‖ * W) ^ 2 := by
    rw [sq_abs]
    exact hsq_le
  have h1 : 0 ≤ |g' * v 2| := abs_nonneg _
  have h2 : 0 ≤ ‖w‖ * W := mul_nonneg (norm_nonneg w) hWpos.le
  nlinarith only [habs_sq, h1, h2]

end OMA.P_mo_510794_H3

open scoped ContDiff RealInnerProductSpace Real in
theorem OMA.solution : OMA.R_mo_510794_R1.H3 := by
  intro H r z γ u hH hr _ hCMC hrange
  open OMA.S_mo_510794 OMA.P_mo_510794_H3 MeasureTheory Set Filter Topology in
  rcases hCMC with ⟨⟨U, hUopen, hDU, huSmooth⟩, huInj, huH, huS1⟩
  let u0 : E2 → E3 := pderiv2 0 u
  let u1 : E2 → E3 := pderiv2 1 u
  let u00 : E2 → E3 := pderiv2 0 u0
  let u01 : E2 → E3 := pderiv2 0 u1
  let u11 : E2 → E3 := pderiv2 1 u1
  have hu0S : ContDiffOn ℝ ∞ u0 U := contDiffOn_pderiv2 hUopen huSmooth 0
  have hu1S : ContDiffOn ℝ ∞ u1 U := contDiffOn_pderiv2 hUopen huSmooth 1
  have hu00S : ContDiffOn ℝ ∞ u00 U := contDiffOn_pderiv2 hUopen hu0S 0
  have hu01S : ContDiffOn ℝ ∞ u01 U := contDiffOn_pderiv2 hUopen hu1S 0
  have hu11S : ContDiffOn ℝ ∞ u11 U := contDiffOn_pderiv2 hUopen hu1S 1
  let E : E2 → ℝ := fun p => inner ℝ (u0 p) (u0 p)
  let F : E2 → ℝ := fun p => inner ℝ (u0 p) (u1 p)
  let G : E2 → ℝ := fun p => inner ℝ (u1 p) (u1 p)
  let det1 : E2 → ℝ := fun p => E p * G p - (F p) ^ 2
  let W : E2 → ℝ := fun p => Real.sqrt (det1 p)
  have hdet_pos : ∀ p ∈ D2, 0 < det1 p := fun p hp => det1_pos_of_inj (huInj p hp)
  have hES : ContDiffOn ℝ ∞ E U := hu0S.inner ℝ hu0S
  have hFS : ContDiffOn ℝ ∞ F U := hu0S.inner ℝ hu1S
  have hGS : ContDiffOn ℝ ∞ G U := hu1S.inner ℝ hu1S
  have hdetS : ContDiffOn ℝ ∞ det1 U := (hES.mul hGS).sub (hFS.pow 2)
  -- Open neighborhood V ⊆ U of D2 on which det1 > 0
  let V : Set E2 := U ∩ {p | 0 < det1 p}
  have hVopen : IsOpen V := hdetS.continuousOn.isOpen_inter_preimage hUopen isOpen_Ioi
  have hDV : D2 ⊆ V := fun p hp => ⟨hDU hp, hdet_pos p hp⟩
  have hVU : V ⊆ U := Set.inter_subset_left
  have hWS : ContDiffOn ℝ ∞ W V := by
    refine ContDiffOn.sqrt (hdetS.mono hVU) fun p hp => hp.2.ne'
  -- Step 1: Signed mean curvature is constant (+H or -H) on D2
  let hSigned : E2 → ℝ := fun p =>
    let ν := (1 / W p) • cross3 (u0 p) (u1 p)
    (E p * inner ℝ (u11 p) ν - 2 * F p * inner ℝ (u01 p) ν + G p * inner ℝ (u00 p) ν) /
      (2 * det1 p)
  have hhAbs : ∀ p ∈ D2, |hSigned p| = H := fun p hp => huH p hp
  have hhCont : ContinuousOn hSigned D2 := by
    have hcrCont : ContinuousOn (fun p => cross3 (u0 p) (u1 p)) D2 := by
      have hc0 := (hu0S.continuousOn.mono hDU)
      have hc1 := (hu1S.continuousOn.mono hDU)
      have hcoord : ∀ j : Fin 3, ContinuousOn (fun p => cross3 (u0 p) (u1 p) j) D2 := by
        intro j
        fin_cases j
        · exact (((EuclideanSpace.proj 1).continuous.comp_continuousOn hc0).mul
            ((EuclideanSpace.proj 2).continuous.comp_continuousOn hc1)).sub
            (((EuclideanSpace.proj 2).continuous.comp_continuousOn hc0).mul
              ((EuclideanSpace.proj 1).continuous.comp_continuousOn hc1))
        · exact (((EuclideanSpace.proj 2).continuous.comp_continuousOn hc0).mul
            ((EuclideanSpace.proj 0).continuous.comp_continuousOn hc1)).sub
            (((EuclideanSpace.proj 0).continuous.comp_continuousOn hc0).mul
              ((EuclideanSpace.proj 2).continuous.comp_continuousOn hc1))
        · exact (((EuclideanSpace.proj 0).continuous.comp_continuousOn hc0).mul
            ((EuclideanSpace.proj 1).continuous.comp_continuousOn hc1)).sub
            (((EuclideanSpace.proj 1).continuous.comp_continuousOn hc0).mul
              ((EuclideanSpace.proj 0).continuous.comp_continuousOn hc1))
      have hpi : ContinuousOn (fun p => (EuclideanSpace.equiv (Fin 3) ℝ) (cross3 (u0 p) (u1 p))) D2 :=
        continuousOn_pi.mpr hcoord
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn hpi
    have hνCont : ContinuousOn (fun p => (1 / W p) • cross3 (u0 p) (u1 p)) D2 := by
      refine (continuousOn_const.div (hWS.continuousOn.mono hDV)
        fun p hp => (Real.sqrt_pos.mpr (hdet_pos p hp)).ne').smul hcrCont
    have hL : ContinuousOn (fun p => inner ℝ (u00 p) ((1 / W p) • cross3 (u0 p) (u1 p))) D2 :=
      (hu00S.continuousOn.mono hDU).inner hνCont
    have hM : ContinuousOn (fun p => inner ℝ (u01 p) ((1 / W p) • cross3 (u0 p) (u1 p))) D2 :=
      (hu01S.continuousOn.mono hDU).inner hνCont
    have hN : ContinuousOn (fun p => inner ℝ (u11 p) ((1 / W p) • cross3 (u0 p) (u1 p))) D2 :=
      (hu11S.continuousOn.mono hDU).inner hνCont
    refine ((((hES.continuousOn.mono hDU).mul hN).sub
      ((continuousOn_const.mul (hFS.continuousOn.mono hDU)).mul hM)).add
      ((hGS.continuousOn.mono hDU).mul hL)).div
      (continuousOn_const.mul (hdetS.continuousOn.mono hDU))
      fun p hp => mul_ne_zero two_ne_zero (hdet_pos p hp).ne'
  have hD2conn : IsPreconnected D2 := (convex_closedBall (0 : E2) 1).isPreconnected
  have hconstH : ∃ s : ℝ, |s| = H ∧ ∀ p ∈ D2, hSigned p = s := by
    have h0D2 : (0 : E2) ∈ D2 := Metric.mem_closedBall_self (by norm_num)
    refine ⟨hSigned 0, hhAbs 0 h0D2, ?_⟩
    intro p hp
    by_contra hne
    have h1 := eq_or_eq_neg_of_abs_eq (hhAbs 0 h0D2)
    have h2 := eq_or_eq_neg_of_abs_eq (hhAbs p hp)
    have hopp : hSigned p = -hSigned 0 := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h2.trans h1.symm) hne
      · linarith
      · linarith
      · exact absurd (h2.trans h1.symm) hne
    rcases le_total (hSigned 0) (hSigned p) with hle | hle
    · have h0in : (0 : ℝ) ∈ Set.Icc (hSigned 0) (hSigned p) := ⟨by linarith, by linarith⟩
      obtain ⟨q, hqD, hq0⟩ := hD2conn.intermediate_value h0D2 hp hhCont h0in
      have := hhAbs q hqD
      rw [hq0, abs_zero] at this
      linarith
    · have h0in : (0 : ℝ) ∈ Set.Icc (hSigned p) (hSigned 0) := ⟨by linarith, by linarith⟩
      obtain ⟨q, hqD, hq0⟩ := hD2conn.intermediate_value hp h0D2 hhCont h0in
      have := hhAbs q hqD
      rw [hq0, abs_zero] at this
      linarith
  obtain ⟨sH, hsH_abs, hsH_eq⟩ := hconstH
  -- Step 2: Define P, Q on V and verify ContDiffOn ℝ 1 and Laplace-Beltrami identity
  let P : E2 → ℝ := fun p => (G p * u0 p 2 - F p * u1 p 2) / W p
  let Q : E2 → ℝ := fun p => (E p * u1 p 2 - F p * u0 p 2) / W p
  have hu0_2S : ContDiffOn ℝ ∞ (fun p => u0 p 2) V := contDiffOn_coord (hu0S.mono hVU) 2
  have hu1_2S : ContDiffOn ℝ ∞ (fun p => u1 p 2) V := contDiffOn_coord (hu1S.mono hVU) 2
  have hPS : ContDiffOn ℝ 1 P V := by
    refine (((((hGS.mono hVU).mul hu0_2S).sub ((hFS.mono hVU).mul hu1_2S)).div hWS
      fun p hp => (Real.sqrt_pos.mpr hp.2).ne')).of_le (by simp)
  have hQS : ContDiffOn ℝ 1 Q V := by
    refine (((((hES.mono hVU).mul hu1_2S).sub ((hFS.mono hVU).mul hu0_2S)).div hWS
      fun p hp => (Real.sqrt_pos.mpr hp.2).ne')).of_le (by simp)
  have hdivPQ : ∀ p ∈ D2,
      pderivS 0 P p + pderivS 1 Q p = 2 * sH * cross3 (u0 p) (u1 p) 2 := by
    intro p hp
    have hpV : p ∈ V := hDV hp
    have hpU : p ∈ U := hDU hp
    have hnhU : U ∈ 𝓝 p := hUopen.mem_nhds hpU
    have hnhV : V ∈ 𝓝 p := hVopen.mem_nhds hpV
    have du0 : DifferentiableAt ℝ u0 p := (hu0S.differentiableOn (by simp)).differentiableAt hnhU
    have du1 : DifferentiableAt ℝ u1 p := (hu1S.differentiableOn (by simp)).differentiableAt hnhU
    have dE : DifferentiableAt ℝ E p := (hES.differentiableOn (by simp)).differentiableAt hnhU
    have dF : DifferentiableAt ℝ F p := (hFS.differentiableOn (by simp)).differentiableAt hnhU
    have dG : DifferentiableAt ℝ G p := (hGS.differentiableOn (by simp)).differentiableAt hnhU
    have ddet : DifferentiableAt ℝ det1 p := (hdetS.differentiableOn (by simp)).differentiableAt hnhU
    have dW : DifferentiableAt ℝ W p := (hWS.differentiableOn (by simp)).differentiableAt hnhV
    have du0_2 : DifferentiableAt ℝ (fun q => u0 q 2) p :=
      (hu0_2S.differentiableOn (by simp)).differentiableAt hnhV
    have du1_2 : DifferentiableAt ℝ (fun q => u1 q 2) p :=
      (hu1_2S.differentiableOn (by simp)).differentiableAt hnhV
    have hsym : pderiv2 1 u0 p = u01 p := pderiv2_symm hUopen huSmooth hpU
    have hdetp : 0 < det1 p := hdet_pos p hp
    have hWp : 0 < W p := Real.sqrt_pos.mpr hdetp
    have hWsq : (W p) ^ 2 = det1 p := Real.sq_sqrt hdetp.le
    have hE0 : pderivS 0 E p = 2 * inner ℝ (u00 p) (u0 p) := by
      dsimp only [E]; rw [pderivS_inner 0 du0 du0, real_inner_comm (u0 p)]; ring
    have hE1 : pderivS 1 E p = 2 * inner ℝ (u01 p) (u0 p) := by
      dsimp only [E]; rw [pderivS_inner 1 du0 du0, hsym, real_inner_comm (u0 p)]; ring
    have hF0 : pderivS 0 F p = inner ℝ (u00 p) (u1 p) + inner ℝ (u0 p) (u01 p) := by
      dsimp only [F]; exact pderivS_inner 0 du0 du1
    have hF1 : pderivS 1 F p = inner ℝ (u01 p) (u1 p) + inner ℝ (u0 p) (u11 p) := by
      dsimp only [F]; rw [pderivS_inner 1 du0 du1, hsym]
    have hG0 : pderivS 0 G p = 2 * inner ℝ (u01 p) (u1 p) := by
      dsimp only [G]; rw [pderivS_inner 0 du1 du1, real_inner_comm (u1 p)]; ring
    have hG1 : pderivS 1 G p = 2 * inner ℝ (u11 p) (u1 p) := by
      dsimp only [G]; rw [pderivS_inner 1 du1 du1, real_inner_comm (u1 p)]; ring
    have hD0 : pderivS 0 det1 p =
        pderivS 0 E p * G p + E p * pderivS 0 G p - 2 * F p * pderivS 0 F p := by
      have ha : pderivS 0 (fun q => E q * G q) p = pderivS 0 E p * G p + E p * pderivS 0 G p :=
        pderivS_mul 0 dE dG
      have hb : pderivS 0 (fun q => F q * F q) p = pderivS 0 F p * F p + F p * pderivS 0 F p :=
        pderivS_mul 0 dF dF
      have hdet_eq : det1 = fun q => E q * G q - F q * F q := by ext q; dsimp only [det1]; ring
      rw [hdet_eq]
      have hc : pderivS 0 (fun q => E q * G q - F q * F q) p =
          (pderivS 0 E p * G p + E p * pderivS 0 G p) -
            (pderivS 0 F p * F p + F p * pderivS 0 F p) :=
        (pderivS_sub 0 (dE.mul dG) (dF.mul dF)).trans (congrArg₂ (· - ·) ha hb)
      rw [hc]
      ring
    have hD1 : pderivS 1 det1 p =
        pderivS 1 E p * G p + E p * pderivS 1 G p - 2 * F p * pderivS 1 F p := by
      have ha : pderivS 1 (fun q => E q * G q) p = pderivS 1 E p * G p + E p * pderivS 1 G p :=
        pderivS_mul 1 dE dG
      have hb : pderivS 1 (fun q => F q * F q) p = pderivS 1 F p * F p + F p * pderivS 1 F p :=
        pderivS_mul 1 dF dF
      have hdet_eq : det1 = fun q => E q * G q - F q * F q := by ext q; dsimp only [det1]; ring
      rw [hdet_eq]
      have hc : pderivS 1 (fun q => E q * G q - F q * F q) p =
          (pderivS 1 E p * G p + E p * pderivS 1 G p) -
            (pderivS 1 F p * F p + F p * pderivS 1 F p) :=
        (pderivS_sub 1 (dE.mul dG) (dF.mul dF)).trans (congrArg₂ (· - ·) ha hb)
      rw [hc]
      ring
    have hW0 : pderivS 0 W p = pderivS 0 det1 p / (2 * W p) := pderivS_sqrt 0 ddet hdetp.ne'
    have hW1 : pderivS 1 W p = pderivS 1 det1 p / (2 * W p) := pderivS_sqrt 1 ddet hdetp.ne'
    have hP0 : pderivS 0 P p =
        ((pderivS 0 G p * u0 p 2 + G p * u00 p 2 -
            pderivS 0 F p * u1 p 2 - F p * u01 p 2) * W p -
          (G p * u0 p 2 - F p * u1 p 2) * (pderivS 0 det1 p / (2 * W p))) / (W p) ^ 2 := by
      have ha : pderivS 0 (fun q => G q * u0 q 2) p = pderivS 0 G p * u0 p 2 + G p * u00 p 2 := by
        rw [pderivS_mul 0 dG du0_2, pderivS_coord 0 2 du0]
      have hb : pderivS 0 (fun q => F q * u1 q 2) p = pderivS 0 F p * u1 p 2 + F p * u01 p 2 := by
        rw [pderivS_mul 0 dF du1_2, pderivS_coord 0 2 du1]
      have hc : pderivS 0 (fun q => G q * u0 q 2 - F q * u1 q 2) p =
          (pderivS 0 G p * u0 p 2 + G p * u00 p 2) - (pderivS 0 F p * u1 p 2 + F p * u01 p 2) :=
        (pderivS_sub 0 (dG.mul du0_2) (dF.mul du1_2)).trans (congrArg₂ (· - ·) ha hb)
      have hd : pderivS 0 P p =
          (pderivS 0 (fun q => G q * u0 q 2 - F q * u1 q 2) p * W p -
            (G p * u0 p 2 - F p * u1 p 2) * pderivS 0 W p) / (W p) ^ 2 :=
        pderivS_div 0 ((dG.mul du0_2).sub (dF.mul du1_2)) dW hWp.ne'
      rw [hd, hc, hW0]
      ring
    have hQ1 : pderivS 1 Q p =
        ((pderivS 1 E p * u1 p 2 + E p * u11 p 2 -
            pderivS 1 F p * u0 p 2 - F p * u01 p 2) * W p -
          (E p * u1 p 2 - F p * u0 p 2) * (pderivS 1 det1 p / (2 * W p))) / (W p) ^ 2 := by
      have ha : pderivS 1 (fun q => E q * u1 q 2) p = pderivS 1 E p * u1 p 2 + E p * u11 p 2 := by
        rw [pderivS_mul 1 dE du1_2, pderivS_coord 1 2 du1]
      have hb : pderivS 1 (fun q => F q * u0 q 2) p = pderivS 1 F p * u0 p 2 + F p * u01 p 2 := by
        rw [pderivS_mul 1 dF du0_2, pderivS_coord 1 2 du0, hsym]
      have hc : pderivS 1 (fun q => E q * u1 q 2 - F q * u0 q 2) p =
          (pderivS 1 E p * u1 p 2 + E p * u11 p 2) - (pderivS 1 F p * u0 p 2 + F p * u01 p 2) :=
        (pderivS_sub 1 (dE.mul du1_2) (dF.mul du0_2)).trans (congrArg₂ (· - ·) ha hb)
      have hd : pderivS 1 Q p =
          (pderivS 1 (fun q => E q * u1 q 2 - F q * u0 q 2) p * W p -
            (E p * u1 p 2 - F p * u0 p 2) * pderivS 1 W p) / (W p) ^ 2 :=
        pderivS_div 1 ((dE.mul du1_2).sub (dF.mul du0_2)) dW hWp.ne'
      rw [hd, hc, hW1]
      ring
    rw [← hsH_eq p hp]
    dsimp only [hSigned]
    have hcr : ∀ v : E3, inner ℝ v ((1 / W p) • cross3 (u0 p) (u1 p)) =
        (v 0 * cross3 (u0 p) (u1 p) 0 + v 1 * cross3 (u0 p) (u1 p) 1 +
          v 2 * cross3 (u0 p) (u1 p) 2) / W p := by
      intro v
      rw [inner_smul_right, inner_E3_eq]
      ring
    rw [hP0, hQ1, hcr (u11 p), hcr (u01 p), hcr (u00 p)]
    have h2detW : 2 * det1 p * W p ≠ 0 := by positivity
    rw [← sub_eq_zero]
    have hclr : ∀ X Y : ℝ, (2 * det1 p * W p) * X = (2 * det1 p * W p) * Y → X - Y = 0 := by
      intro X Y hxy
      have := mul_left_cancel₀ h2detW hxy
      linarith
    apply hclr
    have hLHS : (2 * det1 p * W p) *
        (((pderivS 0 G p * u0 p 2 + G p * u00 p 2 -
              pderivS 0 F p * u1 p 2 - F p * u01 p 2) * W p -
            (G p * u0 p 2 - F p * u1 p 2) * (pderivS 0 det1 p / (2 * W p))) / (W p) ^ 2 +
          ((pderivS 1 E p * u1 p 2 + E p * u11 p 2 -
              pderivS 1 F p * u0 p 2 - F p * u01 p 2) * W p -
            (E p * u1 p 2 - F p * u0 p 2) * (pderivS 1 det1 p / (2 * W p))) / (W p) ^ 2) =
        (2 * det1 p * (pderivS 0 G p * u0 p 2 + G p * u00 p 2 -
            pderivS 0 F p * u1 p 2 - F p * u01 p 2) -
          (G p * u0 p 2 - F p * u1 p 2) * pderivS 0 det1 p) +
        (2 * det1 p * (pderivS 1 E p * u1 p 2 + E p * u11 p 2 -
            pderivS 1 F p * u0 p 2 - F p * u01 p 2) -
          (E p * u1 p 2 - F p * u0 p 2) * pderivS 1 det1 p) := by
      field_simp [hWp.ne']
      rw [hWsq]
      try ring
    have hRHS : (2 * det1 p * W p) *
        (2 * ((E p * ((u11 p 0 * cross3 (u0 p) (u1 p) 0 + u11 p 1 * cross3 (u0 p) (u1 p) 1 +
              u11 p 2 * cross3 (u0 p) (u1 p) 2) / W p) -
            2 * F p * ((u01 p 0 * cross3 (u0 p) (u1 p) 0 + u01 p 1 * cross3 (u0 p) (u1 p) 1 +
              u01 p 2 * cross3 (u0 p) (u1 p) 2) / W p) +
            G p * ((u00 p 0 * cross3 (u0 p) (u1 p) 0 + u00 p 1 * cross3 (u0 p) (u1 p) 1 +
              u00 p 2 * cross3 (u0 p) (u1 p) 2) / W p)) / (2 * det1 p)) *
          cross3 (u0 p) (u1 p) 2) =
        2 * (E p * (u11 p 0 * cross3 (u0 p) (u1 p) 0 + u11 p 1 * cross3 (u0 p) (u1 p) 1 +
              u11 p 2 * cross3 (u0 p) (u1 p) 2) -
            2 * F p * (u01 p 0 * cross3 (u0 p) (u1 p) 0 + u01 p 1 * cross3 (u0 p) (u1 p) 1 +
              u01 p 2 * cross3 (u0 p) (u1 p) 2) +
            G p * (u00 p 0 * cross3 (u0 p) (u1 p) 0 + u00 p 1 * cross3 (u0 p) (u1 p) 1 +
              u00 p 2 * cross3 (u0 p) (u1 p) 2)) *
          cross3 (u0 p) (u1 p) 2 := by
      field_simp [hWp.ne', hdetp.ne']
    rw [hLHS, hRHS, hD0, hD1, hE0, hE1, hF0, hF1, hG0, hG1]
    simp only [E, F, G, det1, inner_E3_eq, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    simpa only [pow_two] using laplace_beltrami_alg
      (u0 p 0) (u0 p 1) (u0 p 2) (u1 p 0) (u1 p 1) (u1 p 2)
      (u00 p 0) (u00 p 1) (u00 p 2) (u01 p 0) (u01 p 1) (u01 p 2)
      (u11 p 0) (u11 p 1) (u11 p 2)
  -- Step 3: Second Green field (P2, Q2) with divergence = (cross3 u0 u1)_2
  let P2 : E2 → ℝ := fun p => (u p 0 * u1 p 1 - u p 1 * u1 p 0) / 2
  let Q2 : E2 → ℝ := fun p => (u p 1 * u0 p 0 - u p 0 * u0 p 1) / 2
  have hu_0S : ContDiffOn ℝ ∞ (fun p => u p 0) U := contDiffOn_coord huSmooth 0
  have hu_1S : ContDiffOn ℝ ∞ (fun p => u p 1) U := contDiffOn_coord huSmooth 1
  have hu0_0S : ContDiffOn ℝ ∞ (fun p => u0 p 0) U := contDiffOn_coord hu0S 0
  have hu0_1S : ContDiffOn ℝ ∞ (fun p => u0 p 1) U := contDiffOn_coord hu0S 1
  have hu1_0S : ContDiffOn ℝ ∞ (fun p => u1 p 0) U := contDiffOn_coord hu1S 0
  have hu1_1S : ContDiffOn ℝ ∞ (fun p => u1 p 1) U := contDiffOn_coord hu1S 1
  have hP2S : ContDiffOn ℝ 1 P2 U :=
    (((hu_0S.mul hu1_1S).sub (hu_1S.mul hu1_0S)).div_const 2).of_le (by simp)
  have hQ2S : ContDiffOn ℝ 1 Q2 U :=
    (((hu_1S.mul hu0_0S).sub (hu_0S.mul hu0_1S)).div_const 2).of_le (by simp)
  have hdivP2Q2 : ∀ p ∈ D2, pderivS 0 P2 p + pderivS 1 Q2 p = cross3 (u0 p) (u1 p) 2 := by
    intro p hp
    have hnhU : U ∈ 𝓝 p := hUopen.mem_nhds (hDU hp)
    have du : DifferentiableAt ℝ u p := (huSmooth.differentiableOn (by simp)).differentiableAt hnhU
    have du0 : DifferentiableAt ℝ u0 p := (hu0S.differentiableOn (by simp)).differentiableAt hnhU
    have du1 : DifferentiableAt ℝ u1 p := (hu1S.differentiableOn (by simp)).differentiableAt hnhU
    have du_0 : DifferentiableAt ℝ (fun q => u q 0) p :=
      (hu_0S.differentiableOn (by simp)).differentiableAt hnhU
    have du_1 : DifferentiableAt ℝ (fun q => u q 1) p :=
      (hu_1S.differentiableOn (by simp)).differentiableAt hnhU
    have du0_0 : DifferentiableAt ℝ (fun q => u0 q 0) p :=
      (hu0_0S.differentiableOn (by simp)).differentiableAt hnhU
    have du0_1 : DifferentiableAt ℝ (fun q => u0 q 1) p :=
      (hu0_1S.differentiableOn (by simp)).differentiableAt hnhU
    have du1_0 : DifferentiableAt ℝ (fun q => u1 q 0) p :=
      (hu1_0S.differentiableOn (by simp)).differentiableAt hnhU
    have du1_1 : DifferentiableAt ℝ (fun q => u1 q 1) p :=
      (hu1_1S.differentiableOn (by simp)).differentiableAt hnhU
    have hsym : pderiv2 1 u0 p = u01 p := pderiv2_symm hUopen huSmooth (hDU hp)
    have hP2_0 : pderivS 0 P2 p =
        (u0 p 0 * u1 p 1 + u p 0 * u01 p 1 - u0 p 1 * u1 p 0 - u p 1 * u01 p 0) / 2 := by
      have ha : pderivS 0 (fun q => u q 0 * u1 q 1) p = u0 p 0 * u1 p 1 + u p 0 * u01 p 1 := by
        rw [pderivS_mul 0 du_0 du1_1, pderivS_coord 0 0 du, pderivS_coord 0 1 du1]
      have hb : pderivS 0 (fun q => u q 1 * u1 q 0) p = u0 p 1 * u1 p 0 + u p 1 * u01 p 0 := by
        rw [pderivS_mul 0 du_1 du1_0, pderivS_coord 0 1 du, pderivS_coord 0 0 du1]
      have hc : pderivS 0 (fun q => u q 0 * u1 q 1 - u q 1 * u1 q 0) p =
          (u0 p 0 * u1 p 1 + u p 0 * u01 p 1) - (u0 p 1 * u1 p 0 + u p 1 * u01 p 0) :=
        (pderivS_sub 0 (du_0.mul du1_1) (du_1.mul du1_0)).trans (congrArg₂ (· - ·) ha hb)
      have hd : pderivS 0 P2 p =
          pderivS 0 (fun q => u q 0 * u1 q 1 - u q 1 * u1 q 0) p / 2 :=
        pderivS_div_const 0 2 ((du_0.mul du1_1).sub (du_1.mul du1_0))
      rw [hd, hc]
      ring
    have hQ2_1 : pderivS 1 Q2 p =
        (u1 p 1 * u0 p 0 + u p 1 * u01 p 0 - u1 p 0 * u0 p 1 - u p 0 * u01 p 1) / 2 := by
      have ha : pderivS 1 (fun q => u q 1 * u0 q 0) p = u1 p 1 * u0 p 0 + u p 1 * u01 p 0 := by
        rw [pderivS_mul 1 du_1 du0_0, pderivS_coord 1 1 du, pderivS_coord 1 0 du0, hsym]
      have hb : pderivS 1 (fun q => u q 0 * u0 q 1) p = u1 p 0 * u0 p 1 + u p 0 * u01 p 1 := by
        rw [pderivS_mul 1 du_0 du0_1, pderivS_coord 1 0 du, pderivS_coord 1 1 du0, hsym]
      have hc : pderivS 1 (fun q => u q 1 * u0 q 0 - u q 0 * u0 q 1) p =
          (u1 p 1 * u0 p 0 + u p 1 * u01 p 0) - (u1 p 0 * u0 p 1 + u p 0 * u01 p 1) :=
        (pderivS_sub 1 (du_1.mul du0_0) (du_0.mul du0_1)).trans (congrArg₂ (· - ·) ha hb)
      have hd : pderivS 1 Q2 p =
          pderivS 1 (fun q => u q 1 * u0 q 0 - u q 0 * u0 q 1) p / 2 :=
        pderivS_div_const 1 2 ((du_1.mul du0_0).sub (du_0.mul du0_1))
      rw [hd, hc]
      ring
    rw [hP2_0, hQ2_1, cross3_apply_two]
    ring
  -- Combine both Polar Green's integrals
  have hgreen1 := polar_green hVopen hDV hPS hQS
  have hgreen2 := polar_green hUopen hDU hP2S hQ2S
  have hint_eq :
      (∫ θ in (0 : ℝ)..(2 * π), (P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ)) =
        2 * sH * ∫ θ in (0 : ℝ)..(2 * π),
          (P2 (polar 1 θ) * Real.cos θ + Q2 (polar 1 θ) * Real.sin θ) := by
    rw [← hgreen1, ← hgreen2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ρ hρ => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hρ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hmem : polar ρ θ ∈ D2 := polar_mem_D2 hρ.1 hρ.2 θ
    rw [hdivPQ _ hmem, hdivP2Q2 _ hmem]
    ring
  -- Step 4: Boundary curve c(θ) = u(polar 1 θ) and its derivative w(θ)
  let c : ℝ → E3 := fun θ => u (polar 1 θ)
  let w : ℝ → E3 := fun θ => -(Real.sin θ) • u0 (polar 1 θ) + Real.cos θ • u1 (polar 1 θ)
  have hc_deriv : ∀ θ : ℝ, HasDerivAt c (w θ) θ := by
    intro θ
    have hmem : polar 1 θ ∈ D2 := polar_mem_D2 (by norm_num) le_rfl θ
    have du : DifferentiableAt ℝ u (polar 1 θ) :=
      (huSmooth.differentiableOn (by simp)).differentiableAt (hUopen.mem_nhds (hDU hmem))
    simpa [c, w, u0, u1, pderiv2, e0, e1] using hasDerivAt_comp_polar_theta (r := 1) du
  have hc_circle : ∀ θ : ℝ, c θ 2 = z ∧ c θ 0 ^ 2 + c θ 1 ^ 2 = r ^ 2 := by
    intro θ
    have hmem : c θ ∈ Set.range γ := by
      rw [← huS1]
      exact ⟨polar 1 θ, polar_one_mem_S1 θ, rfl⟩
    rw [hrange] at hmem
    exact hmem
  have hw2 : ∀ θ : ℝ, w θ 2 = 0 := by
    intro θ
    have hd : HasDerivAt (fun t => c t 2) (w θ 2) θ := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ (hc_deriv θ)
    have hconst : (fun t => c t 2) = fun _ => z := funext fun t => (hc_circle t).1
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const θ z)
  have hcw_orth : ∀ θ : ℝ, c θ 0 * w θ 0 + c θ 1 * w θ 1 = 0 := by
    intro θ
    let c0 : ℝ → ℝ := fun t => c t 0
    let c1 : ℝ → ℝ := fun t => c t 1
    have hd0 : HasDerivAt c0 (w θ 0) θ := by
      simpa [c0, Function.comp_def] using
        (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ (hc_deriv θ)
    have hd1 : HasDerivAt c1 (w θ 1) θ := by
      simpa [c1, Function.comp_def] using
        (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ (hc_deriv θ)
    have hsum : HasDerivAt (fun t => c0 t * c0 t + c1 t * c1 t)
        ((w θ 0 * c0 θ + c0 θ * w θ 0) + (w θ 1 * c1 θ + c1 θ * w θ 1)) θ :=
      (hd0.mul hd0).add (hd1.mul hd1)
    have hconst : (fun t => c0 t * c0 t + c1 t * c1 t) = fun _ => r ^ 2 :=
      funext fun t => by simpa [c0, c1, sq] using (hc_circle t).2
    rw [hconst] at hsum
    have h0 := hsum.unique (hasDerivAt_const θ (r ^ 2))
    dsimp only [c0, c1] at h0
    linarith
  have hw_ne : ∀ θ : ℝ, w θ ≠ 0 := by
    intro θ h0
    have hmem : polar 1 θ ∈ D2 := polar_mem_D2 (by norm_num) le_rfl θ
    have hlin : fderiv ℝ u (polar 1 θ) (-(Real.sin θ) • e0 + Real.cos θ • e1) = 0 := by
      simpa [w, u0, u1, pderiv2, e0, e1, map_add, map_smul] using h0
    have hvec : -(Real.sin θ) • e0 + Real.cos θ • e1 = 0 := huInj (polar 1 θ) hmem (by simpa using hlin)
    have h0' := congrArg (fun v : E2 => v 0) hvec
    have h1' := congrArg (fun v : E2 => v 1) hvec
    simp [e0_apply_zero, e0_apply_one, e1_apply_zero, e1_apply_one] at h0' h1'
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hw_cont : Continuous w := by
    have hp1 : Continuous (fun θ : ℝ => polar 1 θ) :=
      continuous_polar.comp (continuous_const.prodMk continuous_id)
    have hmaps1 : MapsTo (fun θ : ℝ => polar 1 θ) Set.univ D2 := fun θ _ =>
      polar_mem_D2 (by norm_num) le_rfl θ
    have hu0c : Continuous (fun θ => u0 (polar 1 θ)) :=
      continuousOn_univ.mp ((hu0S.continuousOn.mono hDU).comp hp1.continuousOn hmaps1)
    have hu1c : Continuous (fun θ => u1 (polar 1 θ)) :=
      continuousOn_univ.mp ((hu1S.continuousOn.mono hDU).comp hp1.continuousOn hmaps1)
    exact (Real.continuous_sin.neg.smul hu0c).add (Real.continuous_cos.smul hu1c)
  have hc_cont : Continuous c := by
    have hp1 : Continuous (fun θ : ℝ => polar 1 θ) :=
      continuous_polar.comp (continuous_const.prodMk continuous_id)
    have hmaps1 : MapsTo (fun θ : ℝ => polar 1 θ) Set.univ D2 := fun θ _ =>
      polar_mem_D2 (by norm_num) le_rfl θ
    exact continuousOn_univ.mp
      ((huSmooth.continuousOn.mono hDU).comp hp1.continuousOn hmaps1)
  -- Express P2 cos + Q2 sin = (1/2) * (c_0 w_1 - c_1 w_0)
  let ψ : ℝ → ℝ := fun θ => c θ 0 * w θ 1 - c θ 1 * w θ 0
  have hP2_bdry : ∀ θ : ℝ,
      P2 (polar 1 θ) * Real.cos θ + Q2 (polar 1 θ) * Real.sin θ = ψ θ / 2 := by
    intro θ
    dsimp only [P2, Q2, ψ, c, w]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hψ_abs : ∀ θ : ℝ, |ψ θ| = r * ‖w θ‖ := by
    intro θ
    have hsq : (ψ θ) ^ 2 = (r * ‖w θ‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hw2 θ]
      have hc2 := (hc_circle θ).2
      have horth := hcw_orth θ
      dsimp only [ψ]
      nlinarith [sq_nonneg (c θ 0 * w θ 0 + c θ 1 * w θ 1)]
    have habs : |ψ θ| ^ 2 = (r * ‖w θ‖) ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (ψ θ), mul_nonneg hr.le (norm_nonneg (w θ))]
  have hψ_ne : ∀ θ : ℝ, ψ θ ≠ 0 := by
    intro θ h0
    have := hψ_abs θ
    rw [h0, abs_zero] at this
    have hpos : 0 < r * ‖w θ‖ := mul_pos hr (norm_pos_iff.mpr (hw_ne θ))
    linarith
  have hψ_cont : Continuous ψ := by
    have hc0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hc_cont
    have hc1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.comp hc_cont
    have hw0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hw_cont
    have hw1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.comp hw_cont
    exact (hc0.mul hw1).sub (hc1.mul hw0)
  have hψ_sign : (∀ θ : ℝ, 0 < ψ θ) ∨ (∀ θ : ℝ, ψ θ < 0) := by
    rcases lt_or_gt_of_ne (hψ_ne 0) with hneg | hpos
    · right
      intro θ
      by_contra hge
      have hgt : 0 < ψ θ := lt_of_le_of_ne (not_lt.mp hge) (hψ_ne θ).symm
      have h0in : (0 : ℝ) ∈ Set.Icc (ψ 0) (ψ θ) := ⟨hneg.le, hgt.le⟩
      obtain ⟨t, _, ht0⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ 0)
        (Set.mem_univ θ) hψ_cont.continuousOn h0in
      exact hψ_ne t ht0
    · left
      intro θ
      by_contra hle
      have hlt : ψ θ < 0 := lt_of_le_of_ne (not_lt.mp hle) (hψ_ne θ)
      have h0in : (0 : ℝ) ∈ Set.Icc (ψ θ) (ψ 0) := ⟨hlt.le, hpos.le⟩
      obtain ⟨t, _, ht0⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ θ)
        (Set.mem_univ 0) hψ_cont.continuousOn h0in
      exact hψ_ne t ht0
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hpi_pos : (0 : ℝ) < 2 * π := by positivity
  have hint_ψ : |∫ θ in (0 : ℝ)..(2 * π), ψ θ| = r * ∫ θ in (0 : ℝ)..(2 * π), ‖w θ‖ := by
    have hnorm_eq : (∫ θ in (0 : ℝ)..(2 * π), |ψ θ|) = r * ∫ θ in (0 : ℝ)..(2 * π), ‖w θ‖ := by
      simp_rw [hψ_abs]
      exact intervalIntegral.integral_const_mul r (fun θ => ‖w θ‖)
    rw [← hnorm_eq]
    rcases hψ_sign with hpos | hneg
    · have heq : (∫ θ in (0 : ℝ)..(2 * π), |ψ θ|) = ∫ θ in (0 : ℝ)..(2 * π), ψ θ :=
        intervalIntegral.integral_congr fun θ _ => abs_of_pos (hpos θ)
      rw [heq, abs_of_nonneg]
      exact intervalIntegral.integral_nonneg hpi fun θ _ => (hpos θ).le
    · have heq : (∫ θ in (0 : ℝ)..(2 * π), |ψ θ|) = -(∫ θ in (0 : ℝ)..(2 * π), ψ θ) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun θ _ => abs_of_neg (hneg θ)
      rw [heq, abs_of_nonpos]
      have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), -ψ θ :=
        intervalIntegral.integral_nonneg hpi fun θ _ => by linarith [hneg θ]
      rw [intervalIntegral.integral_neg] at hnn
      linarith
  -- Step 5: Bound the LHS integral by ∫ ‖w θ‖ and divide by ∫ ‖w θ‖ > 0
  have hLHS_le :
      |∫ θ in (0 : ℝ)..(2 * π), (P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ)| ≤
        ∫ θ in (0 : ℝ)..(2 * π), ‖w θ‖ := by
    have hPQ_cont : Continuous (fun θ : ℝ =>
        P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ) := by
      have hp1 : Continuous (fun θ : ℝ => polar 1 θ) :=
        continuous_polar.comp (continuous_const.prodMk continuous_id)
      have hmaps1 : MapsTo (fun θ : ℝ => polar 1 θ) Set.univ D2 := fun θ _ =>
        polar_mem_D2 (by norm_num) le_rfl θ
      have hPc : Continuous (fun θ => P (polar 1 θ)) :=
        continuousOn_univ.mp ((hPS.continuousOn.mono hDV).comp hp1.continuousOn hmaps1)
      have hQc : Continuous (fun θ => Q (polar 1 θ)) :=
        continuousOn_univ.mp ((hQS.continuousOn.mono hDV).comp hp1.continuousOn hmaps1)
      exact (hPc.mul Real.continuous_cos).add (hQc.mul Real.continuous_sin)
    have h1 :
        |∫ θ in (0 : ℝ)..(2 * π), (P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ)| ≤
          ∫ θ in (0 : ℝ)..(2 * π), |P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ| :=
      intervalIntegral.abs_integral_le_integral_abs hpi
    have h2 : (∫ θ in (0 : ℝ)..(2 * π),
        |P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ|) ≤
        ∫ θ in (0 : ℝ)..(2 * π), ‖w θ‖ := by
      refine intervalIntegral.integral_mono_on hpi
        (hPQ_cont.abs.intervalIntegrable 0 (2 * π))
        (hw_cont.norm.intervalIntegrable 0 (2 * π)) fun θ _ => ?_
      have hmem : polar 1 θ ∈ D2 := polar_mem_D2 (by norm_num) le_rfl θ
      exact boundary_flux_bound (u0 (polar 1 θ)) (u1 (polar 1 θ)) θ (hw2 θ) (hdet_pos _ hmem)
    exact h1.trans h2
  have hRHS_eq :
      |∫ θ in (0 : ℝ)..(2 * π), (P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ)| =
        H * r * ∫ θ in (0 : ℝ)..(2 * π), ‖w θ‖ := by
    rw [hint_eq]
    have h2eq : (∫ θ in (0 : ℝ)..(2 * π),
        (P2 (polar 1 θ) * Real.cos θ + Q2 (polar 1 θ) * Real.sin θ)) =
        (∫ θ in (0 : ℝ)..(2 * π), ψ θ) / 2 := by
      simp_rw [hP2_bdry]
      exact intervalIntegral.integral_div 2 ψ
    rw [h2eq]
    have hcancel : 2 * sH * ((∫ θ in (0 : ℝ)..(2 * π), ψ θ) / 2) =
        sH * ∫ θ in (0 : ℝ)..(2 * π), ψ θ := by ring
    rw [hcancel, abs_mul, hsH_abs, hint_ψ]
    ring
  have hlen_pos : 0 < ∫ θ in (0 : ℝ)..(2 * π), ‖w θ‖ := by
    refine intervalIntegral.integral_pos hpi_pos hw_cont.norm.continuousOn
      (fun θ _ => norm_nonneg (w θ)) ⟨0, ⟨le_rfl, hpi⟩, norm_pos_iff.mpr (hw_ne 0)⟩
  rw [hRHS_eq] at hLHS_le
  nlinarith only [hLHS_le, hlen_pos]
