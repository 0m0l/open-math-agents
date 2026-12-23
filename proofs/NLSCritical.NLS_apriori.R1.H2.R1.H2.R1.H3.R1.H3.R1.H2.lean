import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H2`:
Trimming, smooth Gaussian median frequency scale, and energy-critical rescaling on a compact
subinterval `[a, b]` with pointwise tightness for local Schwartz solutions of the 3D
energy-critical defocusing NLS.
-/


/-
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H3.R1.H1`:
Conservation of Hamiltonian energy for local Schwartz solutions of the 3D energy-critical
defocusing NLS on `[-l, l]`.

Method (elementary convexity + Dini-derivative argument, requiring no Strichartz estimates):
1. 3D coordinate partial derivatives, smooth radial cutoff, 1st-order complex IBP, and
   differentiation under compactly supported integrals.
2. 3D Gagliardo-Nirenberg-Sobolev inequality `∫ ‖f‖^6 ≤ 4096 * (∑_j ∫ ‖∂_j f‖^2)^3` for
   Schwartz functions via 1D FTC and Loomis-Whitney (nested `lintegral` Cauchy-Schwarz).
3. Continuity on `[-l, l]` of `NLSCritical.energy (s.u t)` and of smooth gradient/nonlinear
   pairings, deduced from `s.C0H1` and the 3D Sobolev inequality.
4. Weak time-derivative `HasDerivAt` of `τ ↦ ∫ Re(φ * u(τ))` via cutoff `χ_R`, 1st-order
   spatial IBP, `s.C0H1`, `s.L10_loc`, and dominated convergence as `R → ∞`.
5. Convexity of the energy functional gives `E(t₁) - E(t₀) ≥ g_{t₀}(t₁) - g_{t₀}(t₀)` with
   `HasDerivAt g_{t₀} 0 t₀` for every `t₀ ∈ (-l, l)`, forcing both one-sided Dini derivatives
   to trap `E` to be constant on `(-l, l)` and hence on `[-l, l]` by continuity.
-/

namespace OMA.Energy3D

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian

abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)

noncomputable def pd (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (e3 j)

noncomputable def pdc (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)

/- Section 1: 3D partial derivatives, cutoffs, IBP, and compactly supported time derivatives -/

lemma norm_e3 (j : Fin 3) : ‖e3 j‖ = 1 := by
  simp [e3, PiLp.norm_single]

lemma hasCompactSupport_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : HasCompactSupport f) (v : R3) :
    HasCompactSupport (fun x => fderiv ℝ f x v) :=
  (hf.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] F => L v) rfl

lemma contDiff_infty_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : ContDiff ℝ ∞ f) (v : R3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma pdc_re (j : Fin 3) {f : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) :
    pd j (fun y => (f y).re) x = (pdc j f x).re := by
  have h : HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp (fderiv ℝ f x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (fun y => (f y).re) x (e3 j) = (fderiv ℝ f x (e3 j)).re
  rw [h.fderiv]; rfl

lemma pdc_im (j : Fin 3) {f : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) :
    pd j (fun y => (f y).im) x = (pdc j f x).im := by
  have h : HasFDerivAt (fun y => (f y).im) (Complex.imCLM.comp (fderiv ℝ f x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (fun y => (f y).im) x (e3 j) = (fderiv ℝ f x (e3 j)).im
  rw [h.fderiv]; rfl

lemma pdc_ofReal_mul (j : Fin 3) {a : R3 → ℝ} {f : R3 → ℂ} {x : R3}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    pdc j (fun y => (a y : ℂ) * f y) x = (pd j a x : ℂ) * f x + (a x : ℂ) * pdc j f x := by
  have ha_c : HasFDerivAt (fun y => (a y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ a x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt
  have h : HasFDerivAt (fun y => (a y : ℂ) * f y)
      ((a x : ℂ) • fderiv ℝ f x + f x • (Complex.ofRealCLM.comp (fderiv ℝ a x))) x :=
    ha_c.mul hf.hasFDerivAt
  change fderiv ℝ (fun y => (a y : ℂ) * f y) x (e3 j) = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  change (a x : ℂ) * pdc j f x + f x * (pd j a x : ℂ) = _
  ring

lemma laplacian_eq_sum_pdc {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    Δ u x = ∑ j : Fin 3, pdc j (pdc j u) x := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  have hfd_u : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hcomp : fderiv ℝ (fun y => fderiv ℝ u y (e3 j)) x =
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ u) x) :=
    ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x
      (hfd_u.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fderiv ℝ u) x (e3 j) (e3 j) = fderiv ℝ (fun y => fderiv ℝ u y (e3 j)) x (e3 j)
  rw [hcomp]; rfl

lemma ibp_line_real {g f : R3 → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) (x₀ : R3) :
    ∫ s : ℝ, g (x₀ + s • e3 j) * pd j f (x₀ + s • e3 j) =
      - ∫ s : ℝ, pd j g (x₀ + s • e3 j) * f (x₀ + s • e3 j) := by
  have hdg_cont : Continuous (pd j g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cont : Continuous (pd j f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (pd j g) := hasCompactSupport_fderiv_apply hg_supp (e3 j)
  have hline_at : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x₀ + r • e3 j) (e3 j) s := fun s => by
    simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x₀
  have hcont_line : Continuous (fun s : ℝ => x₀ + s • e3 j) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsupp_slice : ∀ {φ : R3 → ℝ}, HasCompactSupport φ →
      HasCompactSupport (fun s : ℝ => φ (x₀ + s • e3 j)) := by
    intro φ hφ
    obtain ⟨R, hR⟩ := hφ.isBounded.subset_closedBall (0 : R3)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(max R 0 + ‖x₀‖)) (b := max R 0 + ‖x₀‖)) ?_
    intro s hs
    have hmem : x₀ + s • e3 j ∈ tsupport φ := subset_tsupport φ hs
    have hleR : ‖x₀ + s • e3 j‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have habs : |s| ≤ ‖x₀ + s • e3 j‖ + ‖x₀‖ := by
      have h1 : |s| = ‖s • e3 j‖ := by rw [norm_smul, Real.norm_eq_abs, norm_e3, mul_one]
      calc |s| = ‖s • e3 j‖ := h1
        _ = ‖(x₀ + s • e3 j) - x₀‖ := by congr 1; abel
        _ ≤ ‖x₀ + s • e3 j‖ + ‖x₀‖ := norm_sub_le _ _
    exact abs_le.mp (by linarith [le_max_left R 0])
  have ha_supp := hsupp_slice hg_supp
  have ha'_supp := hsupp_slice hdg_supp
  exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ => (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline_at s))
    (fun s _ => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline_at s))
    (((hg.continuous.comp hcont_line).mul (hdf_cont.comp hcont_line)).integrable_of_hasCompactSupport
      ha_supp.mul_right)
    (((hdg_cont.comp hcont_line).mul (hf.continuous.comp hcont_line)).integrable_of_hasCompactSupport
      ha'_supp.mul_right)
    (((hg.continuous.comp hcont_line).mul (hf.continuous.comp hcont_line)).integrable_of_hasCompactSupport
      ha_supp.mul_right)

lemma ibp_coord_real {g f : R3 → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    ∫ x : R3, g x * pd j f x = - ∫ x : R3, pd j g x * f x := by
  have hdg_cont : Continuous (pd j g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cont : Continuous (pd j f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (pd j g) := hasCompactSupport_fderiv_apply hg_supp (e3 j)
  have hint_lhs : Integrable (fun x : R3 => g x * pd j f x) volume :=
    (hg.continuous.mul hdf_cont).integrable_of_hasCompactSupport hg_supp.mul_right
  have hint_rhs : Integrable (fun x : R3 => pd j g x * f x) volume :=
    (hdg_cont.mul hf.continuous).integrable_of_hasCompactSupport hdg_supp.mul_right
  let e_j : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have he_mp : MeasurePreserving e_j (volume : Measure R3) ((volume : Measure ℝ).prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have hrewrite : ∀ (F : R3 → ℝ), Integrable F volume →
      ∫ x : R3, F x = ∫ y : Fin 2 → ℝ, ∫ s : ℝ, F (e_j.symm (s, y)) := fun F hF => by
    rw [← he_mp.symm.integral_comp e_j.symm.measurableEmbedding F]
    have hF' : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e_j.symm p)) (volume.prod volume) :=
      (he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF
    rw [integral_prod_symm _ hF']
  rw [hrewrite _ hint_lhs, hrewrite _ hint_rhs, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hslice : ∀ s : ℝ, e_j.symm (s, y) = e_j.symm (0, y) + s • e3 j := fun s => by
    ext i
    dsimp only [e_j, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [e3]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [e3, Fin.succAbove_ne]
  have hL : ∫ s : ℝ, g (e_j.symm (s, y)) * pd j f (e_j.symm (s, y)) =
      ∫ s : ℝ, g (e_j.symm (0, y) + s • e3 j) * pd j f (e_j.symm (0, y) + s • e3 j) :=
    integral_congr_ae (Eventually.of_forall fun s => by dsimp only; rw [hslice s])
  have hR : ∫ s : ℝ, pd j g (e_j.symm (s, y)) * f (e_j.symm (s, y)) =
      ∫ s : ℝ, pd j g (e_j.symm (0, y) + s • e3 j) * f (e_j.symm (0, y) + s • e3 j) :=
    integral_congr_ae (Eventually.of_forall fun s => by dsimp only; rw [hslice s])
  dsimp only
  rw [hL, hR]
  exact ibp_line_real hg hg_supp hf j (e_j.symm (0, y))

lemma ibp_coord_complex_re {g f : R3 → ℂ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    ∫ x : R3, (g x * pdc j f x).re = - ∫ x : R3, (pdc j g x * f x).re := by
  have hg_re : ContDiff ℝ 1 (fun x => (g x).re) := Complex.reCLM.contDiff.comp hg
  have hg_im : ContDiff ℝ 1 (fun x => (g x).im) := Complex.imCLM.contDiff.comp hg
  have hf_re : ContDiff ℝ 1 (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
  have hf_im : ContDiff ℝ 1 (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
  have hgs_re : HasCompactSupport (fun x => (g x).re) := hg_supp.comp_left rfl
  have hgs_im : HasCompactSupport (fun x => (g x).im) := hg_supp.comp_left rfl
  have hdg_re_c : Continuous (pd j (fun x => (g x).re)) :=
    (hg_re.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_im_c : Continuous (pd j (fun x => (g x).im)) :=
    (hg_im.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_re_c : Continuous (pd j (fun x => (f x).re)) :=
    (hf_re.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_im_c : Continuous (pd j (fun x => (f x).im)) :=
    (hf_im.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := ibp_coord_real hg_re hgs_re hf_re j
  have h2 := ibp_coord_real hg_im hgs_im hf_im j
  have hint1 : Integrable (fun x : R3 => (g x).re * pd j (fun y => (f y).re) x) volume :=
    (hg_re.continuous.mul hdf_re_c).integrable_of_hasCompactSupport hgs_re.mul_right
  have hint2 : Integrable (fun x : R3 => (g x).im * pd j (fun y => (f y).im) x) volume :=
    (hg_im.continuous.mul hdf_im_c).integrable_of_hasCompactSupport hgs_im.mul_right
  have hint3 : Integrable (fun x : R3 => pd j (fun y => (g y).re) x * (f x).re) volume :=
    (hdg_re_c.mul hf_re.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hgs_re (e3 j)).mul_right
  have hint4 : Integrable (fun x : R3 => pd j (fun y => (g y).im) x * (f x).im) volume :=
    (hdg_im_c.mul hf_im.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hgs_im (e3 j)).mul_right
  have hL : (fun x : R3 => (g x * pdc j f x).re) =
      fun x => (g x).re * pd j (fun y => (f y).re) x - (g x).im * pd j (fun y => (f y).im) x := by
    ext x
    rw [Complex.mul_re, pdc_re j (hf.differentiable (by simp) x),
      pdc_im j (hf.differentiable (by simp) x)]
  have hR : (fun x : R3 => (pdc j g x * f x).re) =
      fun x => pd j (fun y => (g y).re) x * (f x).re - pd j (fun y => (g y).im) x * (f x).im := by
    ext x
    rw [Complex.mul_re, pdc_re j (hg.differentiable (by simp) x),
      pdc_im j (hg.differentiable (by simp) x)]
  rw [hL, hR, integral_sub hint1 hint2, integral_sub hint3 hint4, h1, h2]
  ring

/- Smooth radial cutoff χ_R -/

noncomputable def cutoffBump : ContDiffBump (0 : R3) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := by norm_num

noncomputable def cutoffFun (R : ℝ) (x : R3) : ℝ :=
  cutoffBump (R⁻¹ • x)

lemma contDiff_cutoffFun (R : ℝ) : ContDiff ℝ ∞ (cutoffFun R) :=
  (cutoffBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul R⁻¹)

lemma cutoffFun_nonneg (R : ℝ) (x : R3) : 0 ≤ cutoffFun R x := cutoffBump.nonneg
lemma cutoffFun_le_one (R : ℝ) (x : R3) : cutoffFun R x ≤ 1 := cutoffBump.le_one

lemma cutoffFun_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) :
    cutoffFun R x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  simp only [cutoffBump, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
  exact hx

lemma cutoffFun_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) :
    cutoffFun R x = 0 := by
  apply cutoffBump.zero_of_le_dist
  simp only [cutoffBump, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
    le_inv_mul_iff₀ hR]
  linarith

lemma hasCompactSupport_cutoffFun {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffFun R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hx (cutoffFun_eq_zero_of_le_norm hR hgt.le)

lemma pd_cutoffFun_eq {R : ℝ} (j : Fin 3) (x : R3) :
    pd j (cutoffFun R) x = R⁻¹ * pd j cutoffBump (R⁻¹ • x) := by
  have h1 : HasFDerivAt (fun y : R3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h2 : HasFDerivAt cutoffBump (fderiv ℝ cutoffBump (R⁻¹ • x)) (R⁻¹ • x) :=
    ((cutoffBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasFDerivAt
  have hcomp : fderiv ℝ (fun y : R3 => cutoffBump (R⁻¹ • y)) x =
      (fderiv ℝ cutoffBump (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ R3) :=
    (h2.comp x h1).fderiv
  change fderiv ℝ (fun y => cutoffBump (R⁻¹ • y)) x (e3 j) = _
  rw [hcomp]
  simp [pd, smul_eq_mul]

lemma cutoffFun_pd_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℝ), 0 < R → ∀ (j : Fin 3) (x : R3),
      |pd j (cutoffFun R) x| ≤ M / R := by
  have hχ : ContDiff ℝ ∞ cutoffBump := cutoffBump.contDiff (n := (⊤ : ℕ∞))
  have hb1 : ∀ j : Fin 3, ∃ C : ℝ, ∀ y : R3, |pd j cutoffBump y| ≤ C := fun j => by
    have hc := (contDiff_infty_fderiv_apply hχ (e3 j)).continuous
    have hs := hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport (e3 j)
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
    exact ⟨C, fun y => by dsimp only [pd]; simpa [Real.norm_eq_abs] using hC y⟩
  choose C1 hC1 using hb1
  let M : ℝ := 1 + ∑ j : Fin 3, max (C1 j) 0
  have hMpos : 0 < M := by
    have h1 : 0 ≤ ∑ j : Fin 3, max (C1 j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  refine ⟨M, hMpos, fun R hR j x => ?_⟩
  have hC1_le : C1 j ≤ M := by
    have hle : max (C1 j) 0 ≤ ∑ a : Fin 3, max (C1 a) 0 :=
      Finset.single_le_sum (fun a _ => le_max_right (C1 a) 0) (Finset.mem_univ j)
    linarith [le_max_left (C1 j) 0]
  rw [pd_cutoffFun_eq, abs_mul, abs_inv, abs_of_pos hR, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((hC1 j _).trans hC1_le) (inv_nonneg.mpr hR.le)

lemma ibp_decay_complex_re {g f : R3 → ℂ} (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 1 f)
    (j : Fin 3)
    (h1 : Integrable (fun x : R3 => ‖g x‖ * ‖pdc j f x‖) volume)
    (h2 : Integrable (fun x : R3 => ‖pdc j g x‖ * ‖f x‖) volume)
    (h3 : Integrable (fun x : R3 => ‖g x‖ * ‖f x‖) volume) :
    ∫ x : R3, (g x * pdc j f x).re = - ∫ x : R3, (pdc j g x * f x).re := by
  obtain ⟨M, hMpos, hM⟩ := cutoffFun_pd_bound
  let Rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hR_pos : ∀ n : ℕ, 0 < Rseq n := fun n => by dsimp only [Rseq]; positivity
  have hR_ge1 : ∀ n : ℕ, 1 ≤ Rseq n := fun n => by dsimp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hstep : ∀ n : ℕ,
      ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re =
        (- ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) -
          (∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) := fun n => by
    have hcut_cd : ContDiff ℝ 1 (fun x => (cutoffFun (Rseq n) x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_cutoffFun (Rseq n)).of_le (by simp))
    have hcg_cd : ContDiff ℝ 1 (fun x => (cutoffFun (Rseq n) x : ℂ) * g x) := hcut_cd.mul hg
    have hcg_supp : HasCompactSupport (fun x => (cutoffFun (Rseq n) x : ℂ) * g x) :=
      ((hasCompactSupport_cutoffFun (hR_pos n)).comp_left Complex.ofReal_zero).mul_right
    have hibp := ibp_coord_complex_re hcg_cd hcg_supp hf j
    have hprod_eq : ∀ x : R3,
        (pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * g y) x * f x).re =
          ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re +
          ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re := fun x => by
      rw [pdc_ofReal_mul j (((contDiff_cutoffFun (Rseq n)).differentiable (by simp)) x)
        (hg.differentiable (by simp) x)]
      have hring : ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x +
          (cutoffFun (Rseq n) x : ℂ) * pdc j g x) * f x =
          (cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x +
          (pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x := by ring
      rw [hring, Complex.add_re]
    have ha_int : Integrable (fun x : R3 => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) volume := by
      have hc : Continuous (fun x : R3 => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) :=
        Complex.continuous_re.comp (((hcut_cd.continuous.mul
          ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).mul hf.continuous))
      exact h2.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re|
            ≤ ‖(cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x‖ := Complex.abs_re_le_norm _
          _ = |cutoffFun (Rseq n) x| * ‖pdc j g x‖ * ‖f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * ‖pdc j g x‖ * ‖f x‖ := by
              rw [abs_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖pdc j g x‖ * ‖f x‖ := by ring)
    have hb_int : Integrable (fun x : R3 => ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) volume := by
      have hc : Continuous (fun x : R3 => ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) :=
        Complex.continuous_re.comp
          (((Complex.continuous_ofReal.comp
            ((contDiff_infty_fderiv_apply (contDiff_cutoffFun (Rseq n)) (e3 j)).continuous)).mul
            hg.continuous).mul hf.continuous)
      exact (h3.const_mul M).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re|
            ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x‖ := Complex.abs_re_le_norm _
          _ = |pd j (cutoffFun (Rseq n)) x| * ‖g x‖ * ‖f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (M / Rseq n) * ‖g x‖ * ‖f x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hM (Rseq n) (hR_pos n) j x) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ M * (‖g x‖ * ‖f x‖) := by
              have hdiv : M / Rseq n ≤ M := div_le_self hMpos.le (hR_ge1 n)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hdiv (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [hibp]
    have heq : ∫ x : R3, (pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * g y) x * f x).re =
        (∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) +
        (∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re) := by
      simp_rw [hprod_eq]
      exact integral_add ha_int hb_int
    rw [heq]; ring
  have hcut_tendsto : ∀ x : R3, Tendsto (fun n : ℕ => cutoffFun (Rseq n) x) atTop (𝓝 1) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
    symm
    exact cutoffFun_eq_one_of_norm_le (hR_pos n) (by
      have h1 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h2 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
      dsimp only [Rseq]; linarith)
  have hL_lim : Tendsto (fun n : ℕ => ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re)
      atTop (𝓝 (∫ x : R3, (g x * pdc j f x).re)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * ‖pdc j f x‖)
      (fun n => (Complex.continuous_re.comp
        (((Complex.continuous_ofReal.comp (contDiff_cutoffFun (Rseq n)).continuous).mul hg.continuous).mul
          ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))).aestronglyMeasurable)
      h1
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re|
            ≤ ‖(cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x‖ := Complex.abs_re_le_norm _
          _ = |cutoffFun (Rseq n) x| * ‖g x‖ * ‖pdc j f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * ‖g x‖ * ‖pdc j f x‖ := by
              rw [abs_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖g x‖ * ‖pdc j f x‖ := by ring)
      (Eventually.of_forall fun x => by
        have h : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x))
            atTop (𝓝 ((1 : ℂ) * g x * pdc j f x)) :=
          (((Complex.continuous_ofReal.tendsto 1).comp (hcut_tendsto x)).mul_const (g x)).mul_const (pdc j f x)
        have h1 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * g x * pdc j f x).re)
            atTop (𝓝 (((1 : ℂ) * g x * pdc j f x).re)) :=
          (Complex.continuous_re.tendsto _).comp h
        simpa only [one_mul] using h1)
  have hR1_lim : Tendsto (fun n : ℕ => ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re)
      atTop (𝓝 (∫ x : R3, (pdc j g x * f x).re)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖pdc j g x‖ * ‖f x‖)
      (fun n => (Complex.continuous_re.comp
        (((Complex.continuous_ofReal.comp (contDiff_cutoffFun (Rseq n)).continuous).mul
          ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).mul hf.continuous)).aestronglyMeasurable)
      h2
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re|
            ≤ ‖(cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x‖ := Complex.abs_re_le_norm _
          _ = |cutoffFun (Rseq n) x| * ‖pdc j g x‖ * ‖f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * ‖pdc j g x‖ * ‖f x‖ := by
              rw [abs_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖pdc j g x‖ * ‖f x‖ := by ring)
      (Eventually.of_forall fun x => by
        have h : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x))
            atTop (𝓝 ((1 : ℂ) * pdc j g x * f x)) :=
          (((Complex.continuous_ofReal.tendsto 1).comp (hcut_tendsto x)).mul_const (pdc j g x)).mul_const (f x)
        have h1 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re)
            atTop (𝓝 (((1 : ℂ) * pdc j g x * f x).re)) :=
          (Complex.continuous_re.tendsto _).comp h
        simpa only [one_mul] using h1)
  have hR2_lim : Tendsto (fun n : ℕ => ∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re)
      atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, |∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re| ≤
        (M / Rseq n) * ∫ x : R3, ‖g x‖ * ‖f x‖ := fun n => by
      calc |∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re|
          ≤ ∫ x : R3, |((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x : R3 => ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re)
        _ ≤ ∫ x : R3, (M / Rseq n) * (‖g x‖ * ‖f x‖) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (h3.const_mul (M / Rseq n)) (Eventually.of_forall fun x => ?_)
            calc |((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re|
                ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x‖ := Complex.abs_re_le_norm _
              _ = |pd j (cutoffFun (Rseq n)) x| * (‖g x‖ * ‖f x‖) := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
              _ ≤ (M / Rseq n) * (‖g x‖ * ‖f x‖) :=
                  mul_le_mul_of_nonneg_right (hM (Rseq n) (hR_pos n) j x)
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (M / Rseq n) * ∫ x : R3, ‖g x‖ * ‖f x‖ := integral_const_mul _ _
    have hzero : Tendsto (fun n : ℕ => (M / Rseq n) * ∫ x : R3, ‖g x‖ * ‖f x‖) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => M / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [zero_mul] using hinv.mul_const (∫ x : R3, ‖g x‖ * ‖f x‖)
    exact squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using hbound n) hzero
  have hcomb : Tendsto (fun n : ℕ =>
      (- ∫ x : R3, ((cutoffFun (Rseq n) x : ℂ) * pdc j g x * f x).re) -
        (∫ x : R3, ((pd j (cutoffFun (Rseq n)) x : ℂ) * g x * f x).re))
      atTop (𝓝 (- ∫ x : R3, (pdc j g x * f x).re)) := by
    simpa only [sub_zero] using hR1_lim.neg.sub hR2_lim
  exact tendsto_nhds_unique hL_lim (by simpa only [← hstep] using hcomb)

lemma sol_contDiff_space {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Icc (-l) l) : ContDiff ℝ ∞ (s.u t) := by
  have hcomp : ContDiffOn ℝ ∞ (Function.uncurry s.u ∘ fun x : R3 => (t, x)) univ :=
    s.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht, mem_univ x⟩)
  exact contDiffOn_univ.mp hcomp

lemma sol_contDiffAt_open {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) (x : R3) :
    ContDiffAt ℝ ∞ (Function.uncurry s.u) (t, x) := by
  have hmem : Icc (-l) l ×ˢ (univ : Set R3) ∈ 𝓝 (t, x) := by
    have hopen : IsOpen (Ioo (-l) l ×ˢ (univ : Set R3)) := isOpen_Ioo.prod isOpen_univ
    exact Filter.mem_of_superset (hopen.mem_nhds ⟨ht, mem_univ x⟩)
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  exact (s.smooth (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩).contDiffAt hmem

lemma contDiffOn_spatial_pdc {l : ℝ} (hl : 0 < l) {F : ℝ × R3 → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Icc (-l) l ×ˢ univ)) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × R3 => pdc j (fun y => F (p.1, y)) p.2) (Icc (-l) l ×ˢ univ) := by
  have hud : UniqueDiffOn ℝ (Icc (-l) l ×ˢ (univ : Set R3)) :=
    (uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F (Icc (-l) l ×ˢ univ)) (Icc (-l) l ×ˢ univ) :=
    hF.fderivWithin hud (by simp)
  have hclm : ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p ((0 : ℝ), e3 j))
      (Icc (-l) l ×ˢ univ) := hfd.clm_apply contDiffOn_const
  refine hclm.congr fun p hp => ?_
  have hline : HasFDerivWithinAt (fun y : R3 => (p.1, y))
      (ContinuousLinearMap.inr ℝ ℝ R3) univ p.2 :=
    (hasFDerivAt_const p.1 p.2 |>.prodMk (hasFDerivAt_id p.2)).hasFDerivWithinAt
  have hFp : HasFDerivWithinAt F (fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p)
      (Icc (-l) l ×ˢ univ) p :=
    (hF.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have hcomp : HasFDerivAt (fun y : R3 => F (p.1, y))
      ((fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p).comp (ContinuousLinearMap.inr ℝ ℝ R3)) p.2 := by
    rw [← hasFDerivWithinAt_univ]
    have hmap : Set.MapsTo (fun y : R3 => (p.1, y)) univ (Icc (-l) l ×ˢ (univ : Set R3)) :=
      fun y _ => ⟨hp.1, mem_univ y⟩
    exact hFp.comp p.2 hline hmap
  change fderiv ℝ (fun y => F (p.1, y)) p.2 (e3 j) = _
  rw [hcomp.fderiv]
  rfl

lemma continuousOn_integral_compact {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {l : ℝ} {K : Set E} (hK_comp : IsCompact K)
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {F : ℝ → E → ℝ} (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hsupp : ∀ t ∈ Icc (-l) l, ∀ x : E, x ∉ K → F t x = 0) :
    ContinuousOn (fun t => ∫ x : E, F t x ∂μ) (Icc (-l) l) := by
  have hcomp_IK : IsCompact (Icc (-l) l ×ˢ K) := isCompact_Icc.prod hK_comp
  obtain ⟨M, hM⟩ := hcomp_IK.exists_bound_of_continuousOn
    (hF_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  let bound : E → ℝ := Set.indicator K (fun _ => max M 0)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
  refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · intro t ht
    have hc : Continuous (F t) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht, mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · intro t ht
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · simp only [bound, Set.indicator_of_mem hx]
      exact (hM (t, x) ⟨ht, hx⟩).trans (le_max_left M 0)
    · simp only [bound, Set.indicator_of_notMem hx, hsupp t ht x hx, norm_zero, le_refl]
  · refine Eventually.of_forall fun x => ?_
    exact hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ x⟩)

lemma hasDerivAt_integral_compact {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {l : ℝ} {K : Set E} (hK_comp : IsCompact K)
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {F F' : ℝ → E → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc (-l) l ×ˢ univ))
    (hsupp : ∀ t ∈ Icc (-l) l, ∀ x : E, x ∉ K → F t x = 0 ∧ F' t x = 0)
    (hderiv : ∀ t ∈ Ioo (-l) l, ∀ x : E, HasDerivAt (fun τ => F τ x) (F' t x) t)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) :
    HasDerivAt (fun τ => ∫ x : E, F τ x ∂μ) (∫ x : E, F' t x ∂μ) t := by
  let δ : ℝ := min (t - (-l)) (l - t) / 2
  have hδ : 0 < δ := div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) two_pos
  have hball_sub : Metric.ball t δ ⊆ Ioo (-l) l := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    have h1 : δ ≤ (t - (-l)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (l - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hcb_sub : Metric.closedBall t δ ⊆ Icc (-l) l := by
    intro τ hτ
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hτ
    have h1 : δ ≤ (t - (-l)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (l - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hcomp_K : IsCompact (Metric.closedBall t δ ×ˢ K) := (isCompact_closedBall t δ).prod hK_comp
  obtain ⟨M, hM⟩ := hcomp_K.exists_bound_of_continuousOn
    (hF'_cont.mono (Set.prod_mono hcb_sub (subset_univ _)))
  let bound : E → ℝ := Set.indicator K (fun _ => max M 0)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hδ)
    (F := F) (F' := F') (bound := bound) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun τ hτ => ?_
    have hc : Continuous (F τ) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self (hball_sub hτ), mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · have hc : Continuous (F t) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩))
    obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hc.continuousOn
    let b0 : E → ℝ := Set.indicator K (fun _ => max M0 0)
    have hb0 : Integrable b0 μ :=
      (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
    refine hb0.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [b0, Set.indicator_of_mem hx]
      exact (hM0 x hx).trans (le_max_left _ _)
    · simp only [b0, Set.indicator_of_notMem hx, (hsupp t (Ioo_subset_Icc_self ht) x hx).1,
        norm_zero, le_refl]
  · have hc : Continuous (F' t) := continuousOn_univ.mp
      (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩))
    exact hc.aestronglyMeasurable
  · refine Eventually.of_forall fun x τ hτ => ?_
    have hτ_cb : τ ∈ Metric.closedBall t δ := Metric.ball_subset_closedBall hτ
    by_cases hx : x ∈ K
    · simp only [bound, Set.indicator_of_mem hx]
      exact (hM (τ, x) ⟨hτ_cb, hx⟩).trans (le_max_left _ _)
    · simp only [bound, Set.indicator_of_notMem hx,
        (hsupp τ (hcb_sub hτ_cb) x hx).2, norm_zero, le_refl]
  · refine Eventually.of_forall fun x τ hτ => hderiv τ (hball_sub hτ) x

/- Section 2: 3D Gagliardo-Nirenberg-Sobolev inequality for Schwartz functions -/

noncomputable def schwartzPdc (j : Fin 3) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)

lemma schwartzPdc_apply (j : Fin 3) (f : SchwartzMap R3 ℂ) (x : R3) :
    schwartzPdc j f x = pdc j f x := rfl

lemma schwartz_integrable_pow (f : SchwartzMap R3 ℂ) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun x : R3 => ‖f x‖ ^ k) volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  have h1 : Integrable (fun x : R3 => ‖f x‖) volume := f.integrable.norm
  refine (h1.const_mul (C ^ (k - 1))).mono' (h1.aestronglyMeasurable.pow k)
    (Eventually.of_forall fun x => ?_)
  have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  have hpow : ‖f x‖ ^ k = ‖f x‖ ^ (k - 1) * ‖f x‖ := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfx (k - 1)) (norm_nonneg _)

lemma schwartz_integrable_mul_norm (f g : SchwartzMap R3 ℂ) :
    Integrable (fun x : R3 => ‖f x‖ * ‖g x‖) volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  have h1 : Integrable (fun x : R3 => ‖g x‖) volume := g.integrable.norm
  refine (h1.const_mul C).mono' (f.continuous.norm.aestronglyMeasurable.mul h1.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right hfx (norm_nonneg _)

noncomputable def r3EquivProd : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))

lemma r3EquivProd_mp :
    MeasurePreserving r3EquivProd (volume : Measure R3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

noncomputable def mkR3 (a b c : ℝ) : R3 := r3EquivProd.symm (a, (b, c))

lemma mkR3_coord (a b c : ℝ) :
    (mkR3 a b c).ofLp 0 = a ∧ (mkR3 a b c).ofLp 1 = b ∧ (mkR3 a b c).ofLp 2 = c := by
  refine ⟨?_, ?_, ?_⟩
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 0 = a; simp
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 1 = b; simp
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 2 = c; simp

lemma mkR3_add_e3 (a b c s : ℝ) :
    mkR3 (a + s) b c = mkR3 a b c + s • e3 0 ∧
    mkR3 a (b + s) c = mkR3 a b c + s • e3 1 ∧
    mkR3 a b (c + s) = mkR3 a b c + s • e3 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord (a + s) b c).1, (mkR3_coord (a + s) b c).2.1,
        (mkR3_coord (a + s) b c).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord a (b + s) c).1, (mkR3_coord a (b + s) c).2.1,
        (mkR3_coord a (b + s) c).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord a b (c + s)).1, (mkR3_coord a b (c + s)).2.1,
        (mkR3_coord a b (c + s)).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]

lemma lintegral_r3_eq_triple (F : R3 → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : R3, F x = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, F (mkR3 a b c) := by
  rw [← r3EquivProd_mp.symm.lintegral_comp_emb r3EquivProd.symm.measurableEmbedding F]
  have h1 : Measurable (fun p : ℝ × (ℝ × ℝ) => F (r3EquivProd.symm p)) :=
    hF.comp r3EquivProd.symm.measurable
  rw [lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h2 : Measurable (fun q : ℝ × ℝ => F (r3EquivProd.symm (a, q))) :=
    h1.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ h2.aemeasurable]
  rfl

lemma lintegral_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x ^ (1 / 2 : ℝ) * g x ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ∂μ) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hf.pow_const (1 / 2 : ℝ)) (hg.pow_const (1 / 2 : ℝ))
  have h1 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [h1] at h
  exact h

lemma loomis_whitney_lintegral {H0 H1 H2 : ℝ → ℝ → ℝ≥0∞}
    (h0 : Measurable (Function.uncurry H0))
    (h1 : Measurable (Function.uncurry H1))
    (h2 : Measurable (Function.uncurry H2)) :
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
      H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
    (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by
  have hm0_c : ∀ b : ℝ, Measurable (fun c : ℝ => H0 b c) := fun b =>
    h0.comp (measurable_const.prodMk measurable_id)
  have hm1_c : ∀ a : ℝ, Measurable (fun c : ℝ => H1 a c) := fun a =>
    h1.comp (measurable_const.prodMk measurable_id)
  have hm0_b : Measurable (fun b : ℝ => ∫⁻ c : ℝ, H0 b c) :=
    h0.lintegral_prod_right'
  have hm1_a : Measurable (fun a : ℝ => ∫⁻ c : ℝ, H1 a c) :=
    h1.lintegral_prod_right'
  have hm2_b : ∀ a : ℝ, Measurable (fun b : ℝ => H2 a b) := fun a =>
    h2.comp (measurable_const.prodMk measurable_id)
  have hm2_a : Measurable (fun a : ℝ => ∫⁻ b : ℝ, H2 a b) :=
    h2.lintegral_prod_right'
  have hstep1 : ∀ a b : ℝ,
      (∫⁻ c : ℝ, H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
      H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
        (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) := fun a b => by
    have hprod_m : Measurable (fun c : ℝ => H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ)) :=
      ((hm0_c b).pow_const _).mul ((hm1_c a).pow_const _)
    have hrw : (fun c : ℝ => H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) =
        fun c => H2 a b ^ (1 / 2 : ℝ) * (H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ)) := by
      funext c; ring
    rw [hrw, lintegral_const_mul _ hprod_m, mul_assoc]
    exact mul_le_mul' le_rfl (lintegral_cs (hm0_c b).aemeasurable (hm1_c a).aemeasurable)
  have hstep2 : ∀ a : ℝ,
      (∫⁻ b : ℝ, ∫⁻ c : ℝ,
        H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
      (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
        (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
        (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := fun a => by
    have hprod_m : Measurable (fun b : ℝ => H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ)) :=
      ((hm2_b a).pow_const _).mul (hm0_b.pow_const _)
    calc (∫⁻ b : ℝ, ∫⁻ c : ℝ,
            H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ))
        ≤ ∫⁻ b : ℝ, H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
            (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) := lintegral_mono (hstep1 a)
      _ = (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            ∫⁻ b : ℝ, H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := by
          rw [← lintegral_const_mul _ hprod_m]
          refine lintegral_congr fun b => by ring
      _ ≤ (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            ((∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
              (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ)) :=
          mul_le_mul' le_rfl (lintegral_cs (hm2_b a).aemeasurable hm0_b.aemeasurable)
      _ = (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
            (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := by ring
  have hprod_m3 : Measurable (fun a : ℝ => (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ)) :=
    (hm1_a.pow_const _).mul (hm2_a.pow_const _)
  calc (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
          H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ))
      ≤ ∫⁻ a : ℝ, (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
          (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
          (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := lintegral_mono hstep2
    _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          ∫⁻ a : ℝ, (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by
        rw [← lintegral_const_mul _ hprod_m3]
        refine lintegral_congr fun a => by ring
    _ ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          ((∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl (lintegral_cs hm1_a.aemeasurable hm2_a.aemeasurable)
    _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
          (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by ring

lemma schwartz_norm_pow4_le_line (f : SchwartzMap R3 ℂ) (j : Fin 3) (x : R3) :
    ENNReal.ofReal (‖f x‖ ^ 4) ≤
      ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x + r • e3 j) (e3 j) s := fun s => by
    simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x
  have hderiv_pow4 : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 4)
        (4 * ‖f (x + s • e3 j)‖ ^ 2 *
          (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := fun s => by
    have hf_d : HasDerivAt (fun r : ℝ => f (x + r • e3 j)) (pdc j f (x + s • e3 j)) s :=
      (hcd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline s)
    have hre : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).re) (pdc j f (x + s • e3 j)).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf_d
    have him : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).im) (pdc j f (x + s • e3 j)).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf_d
    have hnsq : HasDerivAt (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 2)
        (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := by
      have h1 : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).re ^ 2 + (f (x + r • e3 j)).im ^ 2)
          ((2 : ℕ) * (f (x + s • e3 j)).re ^ (2 - 1) * (pdc j f (x + s • e3 j)).re +
           (2 : ℕ) * (f (x + s • e3 j)).im ^ (2 - 1) * (pdc j f (x + s • e3 j)).im) s :=
        (hre.pow 2).add (him.pow 2)
      have hfun : (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 2) =
          fun r => (f (x + r • e3 j)).re ^ 2 + (f (x + r • e3 j)).im ^ 2 := by
        ext r; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hfun]
      convert h1 using 1
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have h4 : HasDerivAt (fun r : ℝ => (‖f (x + r • e3 j)‖ ^ 2) ^ 2)
        ((2 : ℕ) * (‖f (x + s • e3 j)‖ ^ 2) ^ (2 - 1) *
          (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re)) s :=
      hnsq.pow 2
    have hfun4 : (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 4) =
        fun r => (‖f (x + r • e3 j)‖ ^ 2) ^ 2 := by
      ext r; ring
    rw [hfun4]
    convert h4 using 1
    norm_num; ring
  have hbound_R : ∀ R : ℝ, 0 ≤ R →
      ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
    intro R hR
    let g' : ℝ → ℝ := fun s =>
      4 * ‖f (x + s • e3 j)‖ ^ 2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
    have hg'_cont : Continuous g' := by
      have hcl : Continuous (fun s : ℝ => x + s • e3 j) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfc : Continuous (fun s : ℝ => f (x + s • e3 j)) := f.continuous.comp hcl
      have hdfc : Continuous (fun s : ℝ => pdc j f (x + s • e3 j)) :=
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous).comp hcl
      exact (continuous_const.mul (hfc.norm.pow 2)).mul
        (Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp hfc).mul hdfc))
    have hftc : ∫ s in (-R)..0, g' s = ‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv_pow4 s) (hg'_cont.intervalIntegrable (-R) 0)
      simpa only [zero_smul, add_zero] using h
    have hpw : ∀ s : ℝ, g' s ≤ 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := fun s => by
      dsimp only [g']
      have hre : (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re ≤
          ‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖ := by
        calc (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
            ≤ ‖starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ = ‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖ := by rw [norm_mul, Complex.norm_conj]
      calc 4 * ‖f (x + s • e3 j)‖ ^ 2 *
              (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
          ≤ 4 * ‖f (x + s • e3 j)‖ ^ 2 * (‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖) :=
            mul_le_mul_of_nonneg_left hre (by positivity)
        _ = 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := by ring
    have hmaj_cont : Continuous (fun s : ℝ => 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
      have hcl : Continuous (fun s : ℝ => x + s • e3 j) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (continuous_const.mul ((f.continuous.comp hcl).norm.pow 3)).mul
        (((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.comp hcl).norm)
    have hle_real : ‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4 ≤
        ∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := by
      rw [← hftc]
      exact intervalIntegral.integral_mono_on (by linarith)
        (hg'_cont.intervalIntegrable (-R) 0) (hmaj_cont.intervalIntegrable (-R) 0)
        (fun s _ => hpw s)
    calc ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4)
        ≤ ENNReal.ofReal (∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (∫ s in Ioc (-R) 0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
      _ = ∫⁻ s in Ioc (-R) 0, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          ofReal_integral_eq_lintegral_ofReal
            (hmaj_cont.integrableOn_Ioc)
            (Eventually.of_forall fun _ => by positivity)
      _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          setLIntegral_le_lintegral _ _
  have hlim_zero : Tendsto (fun n : ℕ => ‖f (x + (-(n : ℝ)) • e3 j)‖) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := f.decay' 1 0
    have hbound : ∀ n : ℕ, ‖x‖ + 1 ≤ (n : ℝ) →
        ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C / ((n : ℝ) - ‖x‖) := fun n hn => by
      have hdec := hC (x + (-(n : ℝ)) • e3 j)
      have hnorm_ge : (n : ℝ) - ‖x‖ ≤ ‖x + (-(n : ℝ)) • e3 j‖ := by
        have h1 : (n : ℝ) = ‖(-(n : ℝ)) • e3 j‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), norm_e3, mul_one]
        have h2 : ‖(-(n : ℝ)) • e3 j‖ ≤ ‖x + (-(n : ℝ)) • e3 j‖ + ‖x‖ := by
          calc ‖(-(n : ℝ)) • e3 j‖ = ‖(x + (-(n : ℝ)) • e3 j) - x‖ := by congr 1; abel
            _ ≤ ‖x + (-(n : ℝ)) • e3 j‖ + ‖x‖ := norm_sub_le _ _
        linarith
      have hpos : 0 < (n : ℝ) - ‖x‖ := by linarith
      have hmul : ((n : ℝ) - ‖x‖) * ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C := by
        have hdec' : ‖x + (-(n : ℝ)) • e3 j‖ * ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C := by
          change ‖x + (-(n : ℝ)) • e3 j‖ * ‖f.toFun (x + (-(n : ℝ)) • e3 j)‖ ≤ C
          simpa only [pow_one, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
            LinearIsometryEquiv.norm_map] using hdec
        calc ((n : ℝ) - ‖x‖) * ‖f (x + (-(n : ℝ)) • e3 j)‖
            ≤ ‖x + (-(n : ℝ)) • e3 j‖ * ‖f (x + (-(n : ℝ)) • e3 j)‖ :=
              mul_le_mul_of_nonneg_right hnorm_ge (norm_nonneg _)
          _ ≤ C := hdec'
      exact (le_div_iff₀' hpos).mpr hmul
    have hdiv0 : Tendsto (fun n : ℕ => C / ((n : ℝ) - ‖x‖)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm' ?_ hdiv0
    filter_upwards [eventually_ge_atTop (Nat.ceil (‖x‖ + 1))] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound n (by linarith [Nat.le_ceil (‖x‖ + 1), Nat.cast_le (α := ℝ).mpr hn])
  have hsub_lim : Tendsto (fun n : ℕ => ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-(n : ℝ)) • e3 j)‖ ^ 4))
      atTop (𝓝 (ENNReal.ofReal (‖f x‖ ^ 4))) := by
    have h4 : Tendsto (fun n : ℕ => ‖f x‖ ^ 4 - ‖f (x + (-(n : ℝ)) • e3 j)‖ ^ 4) atTop (𝓝 (‖f x‖ ^ 4)) := by
      simpa using tendsto_const_nhds.sub (hlim_zero.pow 4)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h4
  exact le_of_tendsto hsub_lim (Eventually.of_forall fun (n : ℕ) => hbound_R (n : ℝ) (Nat.cast_nonneg n))

lemma sobolev_lintegral_bound (f : SchwartzMap R3 ℂ) :
    (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ≤
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 0 f x‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 1 f x‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 2 f x‖)) ^ (1 / 2 : ℝ) := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  let G : Fin 3 → R3 → ℝ≥0∞ := fun j x => ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc j f x‖)
  have hG_meas : ∀ j : Fin 3, Measurable (G j) := fun j =>
    ENNReal.continuous_ofReal.measurable.comp
      (((continuous_const.mul (f.continuous.norm.pow 3)).mul
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.norm)).measurable)
  let H0 : ℝ → ℝ → ℝ≥0∞ := fun b c => ∫⁻ a : ℝ, G 0 (mkR3 a b c)
  let H1 : ℝ → ℝ → ℝ≥0∞ := fun a c => ∫⁻ b : ℝ, G 1 (mkR3 a b c)
  let H2 : ℝ → ℝ → ℝ≥0∞ := fun a b => ∫⁻ c : ℝ, G 2 (mkR3 a b c)
  have hmk_meas : Measurable (fun p : ℝ × (ℝ × ℝ) => mkR3 p.1 p.2.1 p.2.2) :=
    r3EquivProd.symm.measurable
  have hH0_meas : Measurable (Function.uncurry H0) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.2 p.1.1 p.1.2)) :=
      (hG_meas 0).comp (hmk_meas.comp
        (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst))))
    exact hm.lintegral_prod_right'
  have hH1_meas : Measurable (Function.uncurry H1) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 1 (mkR3 p.1.1 p.2 p.1.2)) :=
      (hG_meas 1).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    exact hm.lintegral_prod_right'
  have hH2_meas : Measurable (Function.uncurry H2) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 2 (mkR3 p.1.1 p.1.2 p.2)) :=
      (hG_meas 2).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact hm.lintegral_prod_right'
  have hpt_bound : ∀ a b c : ℝ,
      ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6) ≤
        H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ) := fun a b c => by
    have h0 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H0 b c := by
      have h := schwartz_norm_pow4_le_line f 0 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H0, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 0 = mkR3 (a + s) b c := fun s =>
        (mkR3_add_e3 a b c s).1.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 r b c)‖ ^ 3 * ‖pdc 0 f (mkR3 r b c)‖)) a
    have h1 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H1 a c := by
      have h := schwartz_norm_pow4_le_line f 1 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H1, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 1 = mkR3 a (b + s) c := fun s =>
        (mkR3_add_e3 a b c s).2.1.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 a r c)‖ ^ 3 * ‖pdc 1 f (mkR3 a r c)‖)) b
    have h2 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H2 a b := by
      have h := schwartz_norm_pow4_le_line f 2 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H2, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 2 = mkR3 a b (c + s) := fun s =>
        (mkR3_add_e3 a b c s).2.2.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 a b r)‖ ^ 3 * ‖pdc 2 f (mkR3 a b r)‖)) c
    have hpow : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6) =
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 + 1 / 2 = 3 / 2 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.rpow_natCast ‖f (mkR3 a b c)‖ 4, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      rw [← Real.rpow_natCast ‖f (mkR3 a b c)‖ 6]
      congr 1; norm_num
    rw [hpow]
    exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow h0 (by norm_num))
      (ENNReal.rpow_le_rpow h1 (by norm_num))) (ENNReal.rpow_le_rpow h2 (by norm_num))
  have hH0_tot : (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) = ∫⁻ x : R3, G 0 x := by
    rw [lintegral_r3_eq_triple (G 0) (hG_meas 0)]
    have hm0 : Measurable (fun p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.1.1 p.1.2 p.2)) :=
      (hG_meas 0).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hm1 : AEMeasurable (Function.uncurry fun a b : ℝ => ∫⁻ c : ℝ, G 0 (mkR3 a b c))
        (volume.prod volume) := hm0.lintegral_prod_right'.aemeasurable
    rw [lintegral_lintegral_swap hm1]
    refine lintegral_congr fun b => ?_
    have hm2 : AEMeasurable (Function.uncurry fun a c : ℝ => G 0 (mkR3 a b c))
        (volume.prod volume) :=
      ((hG_meas 0).comp (hmk_meas.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).aemeasurable
    exact (lintegral_lintegral_swap hm2).symm
  have hH1_tot : (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) = ∫⁻ x : R3, G 1 x := by
    rw [lintegral_r3_eq_triple (G 1) (hG_meas 1)]
    refine lintegral_congr fun a => ?_
    have hm2 : AEMeasurable (Function.uncurry fun b c : ℝ => G 1 (mkR3 a b c))
        (volume.prod volume) :=
      ((hG_meas 1).comp (hmk_meas.comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))).aemeasurable
    exact (lintegral_lintegral_swap hm2).symm
  have hH2_tot : (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) = ∫⁻ x : R3, G 2 x := by
    rw [lintegral_r3_eq_triple (G 2) (hG_meas 2)]
  have hf6_m : Measurable (fun x : R3 => ENNReal.ofReal (‖f x‖ ^ 6)) :=
    ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.pow 6).measurable
  rw [lintegral_r3_eq_triple (fun x : R3 => ENNReal.ofReal (‖f x‖ ^ 6)) hf6_m]
  calc (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6))
      ≤ ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
          H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ) :=
        lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun c => hpt_bound a b c
    _ ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
        (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
        (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) :=
        loomis_whitney_lintegral hH0_meas hH1_meas hH2_meas
    _ = _ := by rw [hH0_tot, hH1_tot, hH2_tot]

lemma sobolev_L6_le_H1 (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖f x‖ ^ 6 ≤ 4096 * (∑ j : Fin 3, ∫ x : R3, ‖pdc j f x‖ ^ 2) ^ 3 := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  let G : Fin 3 → R3 → ℝ≥0∞ := fun j x => ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc j f x‖)
  have hlw : (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ≤
      (∫⁻ x : R3, G 0 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, G 1 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, G 2 x) ^ (1 / 2 : ℝ) := sobolev_lintegral_bound f
  have hGj_le : ∀ j : Fin 3,
      (∫⁻ x : R3, G j x) ≤
        ENNReal.ofReal 4 *
          (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, ENNReal.ofReal (‖pdc j f x‖ ^ 2)) ^ (1 / 2 : ℝ) := fun j => by
    have hrw : ∀ x : R3, G j x =
        ENNReal.ofReal 4 *
          (ENNReal.ofReal (‖f x‖ ^ 6) ^ (1 / 2 : ℝ) * ENNReal.ofReal (‖pdc j f x‖ ^ 2) ^ (1 / 2 : ℝ)) := fun x => by
      dsimp only [G]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : (‖f x‖ ^ 6) ^ (1 / 2 : ℝ) = ‖f x‖ ^ 3 := by
        rw [← Real.rpow_natCast ‖f x‖ 6, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖f x‖ 3]
        congr 1; norm_num
      have h2 : (‖pdc j f x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖pdc j f x‖ := by
        rw [← Real.rpow_natCast ‖pdc j f x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [h1, h2]; ring
    simp_rw [hrw]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    exact mul_le_mul' le_rfl (lintegral_cs
      (ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.pow 6).measurable).aemeasurable
      (ENNReal.continuous_ofReal.measurable.comp
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.norm.pow 2).measurable).aemeasurable)
  -- Convert lintegrals to Bochner integrals and finish algebraically
  have hf6_int : Integrable (fun x : R3 => ‖f x‖ ^ 6) volume := schwartz_integrable_pow f 6 (by norm_num)
  have hdu2_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j f x‖ ^ 2) volume := fun j =>
    schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  set I6 : ℝ := ∫ x : R3, ‖f x‖ ^ 6
  set D : Fin 3 → ℝ := fun j => ∫ x : R3, ‖pdc j f x‖ ^ 2
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun _ => by positivity
  have hD_nn : ∀ j : Fin 3, 0 ≤ D j := fun j => integral_nonneg fun _ => by positivity
  have hI6_eq : ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6) = ENNReal.ofReal I6 :=
    (ofReal_integral_eq_lintegral_ofReal hf6_int (Eventually.of_forall fun _ => by positivity)).symm
  have hD_eq : ∀ j : Fin 3, ∫⁻ x : R3, ENNReal.ofReal (‖pdc j f x‖ ^ 2) = ENNReal.ofReal (D j) := fun j =>
    (ofReal_integral_eq_lintegral_ofReal (hdu2_int j) (Eventually.of_forall fun _ => by positivity)).symm
  have hGj_real : ∀ j : Fin 3,
      (∫⁻ x : R3, G j x) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D j ^ (1 / 4 : ℝ)) := fun j => by
    have h := ENNReal.rpow_le_rpow (hGj_le j) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [hI6_eq, hD_eq j] at h
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hI6_nn (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (hD_nn j) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4]
  have hcomb_enn : ENNReal.ofReal I6 ≤
      ENNReal.ofReal (8 * I6 ^ (3 / 4 : ℝ) * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))) := by
    rw [← hI6_eq]
    calc (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6))
        ≤ (∫⁻ x : R3, G 0 x) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, G 1 x) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, G 2 x) ^ (1 / 2 : ℝ) := hlw
      _ ≤ ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 0 ^ (1 / 4 : ℝ)) *
          ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ)) *
          ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) :=
          mul_le_mul' (mul_le_mul' (hGj_real 0) (hGj_real 1)) (hGj_real 2)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hp3 : I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) = I6 ^ (3 / 4 : ℝ) := by
            rcases eq_or_lt_of_le hI6_nn with h0 | hpos
            · rw [← h0]; norm_num
            · rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; norm_num
          calc 2 * I6 ^ (1 / 4 : ℝ) * D 0 ^ (1 / 4 : ℝ) *
                (2 * I6 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ)) *
                (2 * I6 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))
              = 8 * (I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ)) *
                (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by ring
            _ = _ := by rw [hp3]
  have hcomb : I6 ≤ 8 * I6 ^ (3 / 4 : ℝ) * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb_enn
    rwa [ENNReal.toReal_ofReal hI6_nn, ENNReal.toReal_ofReal (by positivity)] at h
  have hI6_le_prod : I6 ≤ 4096 * (D 0 * D 1 * D 2) := by
    rcases eq_or_lt_of_le hI6_nn with h0 | hpos
    · rw [← h0]; positivity
    · have h14 : I6 ^ (1 / 4 : ℝ) ≤ 8 * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by
        have hmul : I6 ^ (1 / 4 : ℝ) * I6 ^ (3 / 4 : ℝ) = I6 := by
          rw [← Real.rpow_add hpos]; norm_num
        have hpos34 : 0 < I6 ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hpos _
        nlinarith [hcomb, hmul]
      have hpow4 := pow_le_pow_left₀ (by positivity) h14 4
      have h4_eq : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 4 : ℝ)) ^ 4 = y := fun y hy => by
        rw [← Real.rpow_natCast (y ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hy]; norm_num
      calc I6 = (I6 ^ (1 / 4 : ℝ)) ^ 4 := (h4_eq I6 hI6_nn).symm
        _ ≤ (8 * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))) ^ 4 := hpow4
        _ = 4096 * ((D 0 ^ (1 / 4 : ℝ)) ^ 4 * (D 1 ^ (1 / 4 : ℝ)) ^ 4 * (D 2 ^ (1 / 4 : ℝ)) ^ 4) := by ring
        _ = 4096 * (D 0 * D 1 * D 2) := by
            rw [h4_eq (D 0) (hD_nn 0), h4_eq (D 1) (hD_nn 1), h4_eq (D 2) (hD_nn 2)]
  set S : ℝ := ∑ j : Fin 3, D j
  have hS_ge : ∀ j : Fin 3, D j ≤ S := fun j =>
    Finset.single_le_sum (fun i _ => hD_nn i) (Finset.mem_univ j)
  have hprod_le : D 0 * D 1 * D 2 ≤ S ^ 3 := by
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hD_nn i
    calc D 0 * D 1 * D 2 ≤ S * S * S :=
          mul_le_mul (mul_le_mul (hS_ge 0) (hS_ge 1) (hD_nn 1) hS_nn) (hS_ge 2) (hD_nn 2) (by positivity)
      _ = S ^ 3 := by ring
  exact hI6_le_prod.trans (mul_le_mul_of_nonneg_left hprod_le (by norm_num))

/- Section 3: Algebraic inequalities, L^2 norm helpers, and continuity from C0H1 -/

lemma lp_norm_sq_eq_integral {F : Type*} [NormedAddCommGroup F] (g : Lp F 2 (volume : Measure R3)) :
    ∫ x : R3, ‖g x‖ ^ 2 = ‖g‖ ^ 2 := by
  have hint : Integrable (fun x : R3 => ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hlint : ∫⁻ x : R3, ENNReal.ofReal (‖g x‖ ^ 2) = ENNReal.ofReal (∫ x : R3, ‖g x‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)).symm
  have hel : eLpNorm g 2 volume = (∫⁻ x : R3, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.toReal_ofNat, ← ofReal_norm_eq_enorm (g x),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  have hnorm : ‖g‖ = (∫ x : R3, ‖g x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [Lp.norm_def, hel, hlint,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
  rw [hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

lemma young_pow5_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 5 * b ≤ (5 / 6) * a ^ 6 + (1 / 6) * b ^ 6 := by
  have hfact : (5 / 6) * a ^ 6 + (1 / 6) * b ^ 6 - a ^ 5 * b =
      (1 / 6) * (b - a) ^ 2 * (b ^ 4 + 2 * b ^ 3 * a + 3 * b ^ 2 * a ^ 2 + 4 * b * a ^ 3 + 5 * a ^ 4) := by
    ring
  have hnn : 0 ≤ (1 / 6) * (b - a) ^ 2 *
      (b ^ 4 + 2 * b ^ 3 * a + 3 * b ^ 2 * a ^ 2 + 4 * b * a ^ 3 + 5 * a ^ 4) := by
    positivity
  linarith

lemma young_pow5_scaled {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    a ^ 5 * b ≤ (5 / 6) * δ ^ 6 * a ^ 6 + (1 / 6) * δ ^ (-30 : ℤ) * b ^ 6 := by
  have h := young_pow5_mul (a := δ * a) (b := δ⁻¹ ^ 5 * b) (by positivity) (by positivity)
  have hL : (δ * a) ^ 5 * (δ⁻¹ ^ 5 * b) = a ^ 5 * b := by
    have hne : δ ≠ 0 := hδ.ne'
    field_simp
  have hR1 : (δ * a) ^ 6 = δ ^ 6 * a ^ 6 := by ring
  have hR2 : (δ⁻¹ ^ 5 * b) ^ 6 = δ ^ (-30 : ℤ) * b ^ 6 := by
    rw [mul_pow, ← pow_mul, inv_pow, zpow_neg, show (30 : ℤ) = ((30 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [hL, hR1, hR2] at h
  linarith

lemma abs_pow6_sub_pow6_le (z w : ℂ) :
    |‖z‖ ^ 6 - ‖w‖ ^ 6| ≤ 1500 * ‖w‖ ^ 5 * ‖z - w‖ + 1500 * ‖z - w‖ ^ 6 := by
  set a : ℝ := ‖z‖
  set b : ℝ := ‖w‖
  set d : ℝ := ‖z - w‖
  have ha0 : 0 ≤ a := norm_nonneg z
  have hb0 : 0 ≤ b := norm_nonneg w
  have hd0 : 0 ≤ d := norm_nonneg (z - w)
  have hab : |a - b| ≤ d := abs_norm_sub_norm_le z w
  have ha_le : a ≤ b + d := by linarith [(abs_le.mp hab).2]
  have hfact : a ^ 6 - b ^ 6 =
      (a - b) * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) := by ring
  have hsum_nn : 0 ≤ a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5 := by
    positivity
  have hsum_le : a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5 ≤
      6 * (2 * b + d) ^ 5 := by
    have h1 : a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5 ≤
        6 * (a + b) ^ 5 := by
      have hexp : 6 * (a + b) ^ 5 -
          (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) =
          5 * a ^ 5 + 29 * a ^ 4 * b + 59 * a ^ 3 * b ^ 2 + 59 * a ^ 2 * b ^ 3 + 29 * a * b ^ 4 + 5 * b ^ 5 := by
        ring
      have hnn : 0 ≤ 5 * a ^ 5 + 29 * a ^ 4 * b + 59 * a ^ 3 * b ^ 2 + 59 * a ^ 2 * b ^ 3 +
          29 * a * b ^ 4 + 5 * b ^ 5 := by positivity
      linarith
    have h2 : (a + b) ^ 5 ≤ (2 * b + d) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    linarith
  have h2bd : (2 * b + d) ^ 5 ≤ 243 * (b ^ 5 + d ^ 5) := by
    rcases le_total b d with hbd | hdb
    · calc (2 * b + d) ^ 5 ≤ (3 * d) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        _ = 243 * d ^ 5 := by ring
        _ ≤ 243 * (b ^ 5 + d ^ 5) := by nlinarith [pow_nonneg hb0 5]
    · calc (2 * b + d) ^ 5 ≤ (3 * b) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        _ = 243 * b ^ 5 := by ring
        _ ≤ 243 * (b ^ 5 + d ^ 5) := by nlinarith [pow_nonneg hd0 5]
  rw [hfact, abs_mul, abs_of_nonneg hsum_nn]
  calc |a - b| * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5)
      ≤ d * (6 * (2 * b + d) ^ 5) := mul_le_mul hab hsum_le hsum_nn hd0
    _ ≤ d * (6 * (243 * (b ^ 5 + d ^ 5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2bd (by norm_num)) hd0
    _ = 1458 * b ^ 5 * d + 1458 * d ^ 6 := by ring
    _ ≤ 1500 * b ^ 5 * d + 1500 * d ^ 6 := by
        have h1 : 0 ≤ b ^ 5 * d := by positivity
        have h2 : 0 ≤ d ^ 6 := by positivity
        linarith

lemma norm_pow4_mul_sub_le (z w : ℂ) :
    ‖((‖z‖ ^ 4 : ℝ) : ℂ) * z - ((‖w‖ ^ 4 : ℝ) : ℂ) * w‖ ≤
      450 * ‖w‖ ^ 4 * ‖z - w‖ + 450 * ‖z - w‖ ^ 5 := by
  set a : ℝ := ‖z‖
  set b : ℝ := ‖w‖
  set d : ℝ := ‖z - w‖
  have ha0 : 0 ≤ a := norm_nonneg z
  have hb0 : 0 ≤ b := norm_nonneg w
  have hd0 : 0 ≤ d := norm_nonneg (z - w)
  have hab : |a - b| ≤ d := abs_norm_sub_norm_le z w
  have ha_le : a ≤ b + d := by linarith [(abs_le.mp hab).2]
  have hsplit : ((‖z‖ ^ 4 : ℝ) : ℂ) * z - ((‖w‖ ^ 4 : ℝ) : ℂ) * w =
      ((‖z‖ ^ 4 : ℝ) : ℂ) * (z - w) + (((‖z‖ ^ 4 - ‖w‖ ^ 4 : ℝ) : ℂ) * w) := by
    push_cast; ring
  rw [hsplit]
  have htri := norm_add_le (((a ^ 4 : ℝ) : ℂ) * (z - w)) ((((a ^ 4 - b ^ 4 : ℝ) : ℂ) * w))
  have h1 : ‖((a ^ 4 : ℝ) : ℂ) * (z - w)‖ = a ^ 4 * d := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(((a ^ 4 - b ^ 4 : ℝ) : ℂ) * w)‖ = |a ^ 4 - b ^ 4| * b := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h4fact : |a ^ 4 - b ^ 4| ≤ 4 * (2 * b + d) ^ 3 * d := by
    have heq : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
    have hnn : 0 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by positivity
    have hle : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * (2 * b + d) ^ 3 := by
      have hsub1 : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * (a + b) ^ 3 := by
        have hexp : 4 * (a + b) ^ 3 - (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) =
            3 * a ^ 3 + 11 * a ^ 2 * b + 11 * a * b ^ 2 + 3 * b ^ 3 := by ring
        have hp : 0 ≤ 3 * a ^ 3 + 11 * a ^ 2 * b + 11 * a * b ^ 2 + 3 * b ^ 3 := by positivity
        linarith
      have hsub2 : (a + b) ^ 3 ≤ (2 * b + d) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      linarith
    rw [heq, abs_mul, abs_of_nonneg hnn]
    calc |a - b| * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3)
        ≤ d * (4 * (2 * b + d) ^ 3) := mul_le_mul hab hle hnn hd0
      _ = 4 * (2 * b + d) ^ 3 * d := by ring
  have hsum4 : a ^ 4 + 4 * (2 * b + d) ^ 3 * b ≤ 450 * (b ^ 4 + d ^ 4) := by
    have h1a : a ^ 4 ≤ (2 * b + d) ^ 4 := pow_le_pow_left₀ ha0 (by linarith) 4
    have h2b : 4 * (2 * b + d) ^ 3 * b ≤ 4 * (2 * b + d) ^ 4 := by
      have h3 : (2 * b + d) ^ 3 * b ≤ (2 * b + d) ^ 3 * (2 * b + d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc 4 * (2 * b + d) ^ 3 * b = 4 * ((2 * b + d) ^ 3 * b) := by ring
        _ ≤ 4 * ((2 * b + d) ^ 3 * (2 * b + d)) := by linarith
        _ = 4 * (2 * b + d) ^ 4 := by ring
    have h3c : (2 * b + d) ^ 4 ≤ 81 * (b ^ 4 + d ^ 4) := by
      rcases le_total b d with hbd | hdb
      · calc (2 * b + d) ^ 4 ≤ (3 * d) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
          _ = 81 * d ^ 4 := by ring
          _ ≤ 81 * (b ^ 4 + d ^ 4) := by nlinarith [pow_nonneg hb0 4]
      · calc (2 * b + d) ^ 4 ≤ (3 * b) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
          _ = 81 * b ^ 4 := by ring
          _ ≤ 81 * (b ^ 4 + d ^ 4) := by nlinarith [pow_nonneg hd0 4]
    have hbd_nn : 0 ≤ b ^ 4 + d ^ 4 := by positivity
    linarith
  calc ‖((a ^ 4 : ℝ) : ℂ) * (z - w) + (((a ^ 4 - b ^ 4 : ℝ) : ℂ) * w)‖
      ≤ a ^ 4 * d + |a ^ 4 - b ^ 4| * b := by rw [← h1, ← h2]; exact htri
    _ ≤ a ^ 4 * d + 4 * (2 * b + d) ^ 3 * d * b :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right h4fact hb0)
    _ = (a ^ 4 + 4 * (2 * b + d) ^ 3 * b) * d := by ring
    _ ≤ (450 * (b ^ 4 + d ^ 4)) * d := mul_le_mul_of_nonneg_right hsum4 hd0
    _ = 450 * b ^ 4 * d + 450 * d ^ 5 := by ring

lemma c0h1_grad_L2_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l) (j : Fin 3) :
    ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2 ≤ ‖v t₁ - v t₂‖ ^ 2 := by
  obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
  obtain ⟨f₂, hf₂⟩ := s.schwartz t₂ ht₂
  have hint_lhs : Integrable (fun x : R3 => ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) volume := by
    have heq : (fun x : R3 => pdc j (s.u t₁) x - pdc j (s.u t₂) x) =
        fun x => (schwartzPdc j (f₁ - f₂)) x := by
      ext x
      have hsub : (fun y : R3 => (f₁ - f₂) y) = fun y => s.u t₁ y - s.u t₂ y := by
        ext y; change f₁ y - f₂ y = s.u t₁ y - s.u t₂ y; rw [hf₁, hf₂]
      change pdc j (s.u t₁) x - pdc j (s.u t₂) x = fderiv ℝ (fun y => (f₁ - f₂) y) x (e3 j)
      rw [hsub]
      have hd1 := (sol_contDiff_space s ht₁).differentiable (by simp) x
      have hd2 := (sol_contDiff_space s ht₂).differentiable (by simp) x
      rw [fderiv_fun_sub hd1 hd2]; rfl
    have heq2 : (fun x : R3 => ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) =
        fun x => ‖(schwartzPdc j (f₁ - f₂)) x‖ ^ 2 := by
      ext x; rw [congrFun heq x]
    rw [heq2]
    exact schwartz_integrable_pow (schwartzPdc j (f₁ - f₂)) 2 (by norm_num)
  have hint_rhs : Integrable (fun x : R3 => ‖(v t₁ - v t₂) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v t₁ - v t₂))).mp
      (Lp.memLp (v t₁ - v t₂))
  rw [← lp_norm_sq_eq_integral (v t₁ - v t₂)]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hv t₁ ht₁, hv t₂ ht₂, Lp.coeFn_sub (v t₁) (v t₂)] with x hx1 hx2 hsub
  have hle : ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ≤ ‖(v t₁ - v t₂) x‖ := by
    have heq : pdc j (s.u t₁) x - pdc j (s.u t₂) x = ((v t₁ - v t₂) x) (e3 j) := by
      dsimp only [pdc]
      rw [hx1, hx2, hsub, Pi.sub_apply, ContinuousLinearMap.sub_apply]
    rw [heq]
    calc ‖((v t₁ - v t₂) x) (e3 j)‖ ≤ ‖(v t₁ - v t₂) x‖ * ‖e3 j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(v t₁ - v t₂) x‖ := by rw [norm_e3, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

lemma c0h1_grad_L2_self_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t : ℝ} (ht : t ∈ Icc (-l) l) (j : Fin 3) :
    ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2 ≤ ‖v t‖ ^ 2 := by
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hint_lhs : Integrable (fun x : R3 => ‖pdc j (s.u t) x‖ ^ 2) volume := by
    have heq : pdc j (s.u t) = schwartzPdc j f := by ext x; rw [hf]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  have hint_rhs : Integrable (fun x : R3 => ‖(v t) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v t))).mp (Lp.memLp (v t))
  rw [← lp_norm_sq_eq_integral (v t)]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hv t ht] with x hx
  have hle : ‖pdc j (s.u t) x‖ ≤ ‖v t x‖ := by
    dsimp only [pdc]; rw [hx]
    calc ‖(v t x) (e3 j)‖ ≤ ‖v t x‖ * ‖e3 j‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖v t x‖ := by rw [norm_e3, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

lemma c0h1_u_diff_L6_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l) :
    ∫ x : R3, ‖s.u t₁ x - s.u t₂ x‖ ^ 6 ≤ 4096 * (3 * ‖v t₁ - v t₂‖ ^ 2) ^ 3 := by
  obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
  obtain ⟨f₂, hf₂⟩ := s.schwartz t₂ ht₂
  have hsob := sobolev_L6_le_H1 (f₁ - f₂)
  have hfeq : ∀ x : R3, (f₁ - f₂) x = s.u t₁ x - s.u t₂ x := fun x => by
    change f₁ x - f₂ x = s.u t₁ x - s.u t₂ x; rw [hf₁, hf₂]
  have hpdc_eq : ∀ j : Fin 3, ∀ x : R3,
      pdc j (⇑(f₁ - f₂)) x = pdc j (s.u t₁) x - pdc j (s.u t₂) x := fun j x => by
    have hfun : (⇑(f₁ - f₂) : R3 → ℂ) = fun y => s.u t₁ y - s.u t₂ y := funext hfeq
    change fderiv ℝ (⇑(f₁ - f₂)) x (e3 j) = _
    rw [hfun, fderiv_fun_sub ((sol_contDiff_space s ht₁).differentiable (by simp) x)
      ((sol_contDiff_space s ht₂).differentiable (by simp) x)]
    rfl
  have hL : (∫ x : R3, ‖(f₁ - f₂) x‖ ^ 6) = ∫ x : R3, ‖s.u t₁ x - s.u t₂ x‖ ^ 6 :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hfeq x])
  have hR : (∑ j : Fin 3, ∫ x : R3, ‖pdc j (⇑(f₁ - f₂)) x‖ ^ 2) =
      ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hpdc_eq j x])
  rw [hL, hR] at hsob
  have hsum_le : (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) ≤
      3 * ‖v t₁ - v t₂‖ ^ 2 := by
    calc (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2)
        ≤ ∑ _j : Fin 3, ‖v t₁ - v t₂‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => c0h1_grad_L2_le s hv ht₁ ht₂ j
      _ = 3 * ‖v t₁ - v t₂‖ ^ 2 := by simp
  exact hsob.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hsum_le 3)
    (by norm_num))

lemma abs_int_sq_sub_le {f g : R3 → ℂ}
    (hf : Integrable (fun x : R3 => ‖f x‖ ^ 2) volume)
    (hg : Integrable (fun x : R3 => ‖g x‖ ^ 2) volume)
    (hd : Integrable (fun x : R3 => ‖f x - g x‖ ^ 2) volume)
    {c : ℝ} (hc : 0 < c) :
    |(∫ x : R3, ‖f x‖ ^ 2) - (∫ x : R3, ‖g x‖ ^ 2)| ≤
      c * (∫ x : R3, ‖g x‖ ^ 2) + (1 + 1 / c) * (∫ x : R3, ‖f x - g x‖ ^ 2) := by
  rw [← integral_sub hf hg]
  calc |∫ x : R3, (‖f x‖ ^ 2 - ‖g x‖ ^ 2)|
      ≤ ∫ x : R3, |‖f x‖ ^ 2 - ‖g x‖ ^ 2| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x : R3 => ‖f x‖ ^ 2 - ‖g x‖ ^ 2)
    _ ≤ ∫ x : R3, (c * ‖g x‖ ^ 2 + (1 + 1 / c) * ‖f x - g x‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((hg.const_mul c).add (hd.const_mul (1 + 1 / c))) (Eventually.of_forall fun x => ?_)
        set a := ‖f x‖
        set b := ‖g x‖
        set d := ‖f x - g x‖
        have hab : |a - b| ≤ d := abs_norm_sub_norm_le _ _
        have ha_le : a ≤ b + d := by linarith [(abs_le.mp hab).2]
        have hsq : |a ^ 2 - b ^ 2| ≤ 2 * b * d + d ^ 2 := by
          rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ a + b)]
          calc |a - b| * (a + b) ≤ d * (2 * b + d) :=
                mul_le_mul hab (by linarith) (by positivity) (norm_nonneg _)
            _ = 2 * b * d + d ^ 2 := by ring
        have hamgm : 2 * b * d ≤ c * b ^ 2 + (1 / c) * d ^ 2 := by
          have h0 : 0 ≤ (c * b - d) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
          have hexp : c * b ^ 2 + (1 / c) * d ^ 2 - 2 * b * d = (c * b - d) ^ 2 / c := by
            field_simp; ring
          linarith
        linarith
    _ = c * (∫ x : R3, ‖g x‖ ^ 2) + (1 + 1 / c) * (∫ x : R3, ‖f x - g x‖ ^ 2) := by
        rw [integral_add (hg.const_mul c) (hd.const_mul (1 + 1 / c)),
          integral_const_mul, integral_const_mul]

lemma continuousOn_kinetic_coord {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) (j : Fin 3) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2) (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
  have hdu0_int : Integrable (fun x : R3 => ‖pdc j (s.u t₀) x‖ ^ 2) volume := by
    have heq : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₀) 2 (by norm_num)
  set K0 : ℝ := ‖v t₀‖
  have hK0_nn : 0 ≤ K0 := norm_nonneg _
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := min 1 (ε / (2 * (2 * K0 + 2)))
  have hr0_pos : 0 < r0 := lt_min one_pos (div_pos hε (by positivity))
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hvd_le1 : ‖v t - v t₀‖ ≤ 1 := hvd.le.trans (min_le_left _ _)
  have hvd_kin : ‖v t - v t₀‖ ≤ ε / (2 * (2 * K0 + 2)) := hvd.le.trans (min_le_right _ _)
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hdu_int : Integrable (fun x : R3 => ‖pdc j (s.u t) x‖ ^ 2) volume := by
    have heq : pdc j (s.u t) = schwartzPdc j f := by ext x; rw [hf]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  have hdiff_j := c0h1_grad_L2_le s hv ht ht₀ j
  have h0_j := c0h1_grad_L2_self_le s hv ht₀ j
  have hdiff_int_j : Integrable (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) volume := by
    have heq : (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) =
        fun x => ‖(schwartzPdc j (f - f₀)) x‖ ^ 2 := by
      ext x
      have hsub : (fun y : R3 => (f - f₀) y) = fun y => s.u t y - s.u t₀ y := by
        ext y; change f y - f₀ y = s.u t y - s.u t₀ y; rw [hf, hf₀]
      have hp : pdc j (s.u t) x - pdc j (s.u t₀) x = (schwartzPdc j (f - f₀)) x := by
        change pdc j (s.u t) x - pdc j (s.u t₀) x = fderiv ℝ (fun y => (f - f₀) y) x (e3 j)
        rw [hsub, fderiv_fun_sub ((sol_contDiff_space s ht).differentiable (by simp) x)
          ((sol_contDiff_space s ht₀).differentiable (by simp) x)]
        rfl
      rw [hp]
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j (f - f₀)) 2 (by norm_num)
  rw [Real.dist_eq]
  set D0 : ℝ := |(∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2) - (∫ x : R3, ‖pdc j (s.u t₀) x‖ ^ 2)|
  have hcs : ∀ c : ℝ, 0 < c → D0 ≤ c * K0 ^ 2 + (1 + 1 / c) * ‖v t - v t₀‖ ^ 2 := fun c hc =>
    (abs_int_sq_sub_le hdu_int hdu0_int hdiff_int_j hc).trans
      (add_le_add (mul_le_mul_of_nonneg_left h0_j hc.le)
        (mul_le_mul_of_nonneg_left hdiff_j (by positivity)))
  have hle_bound : D0 ≤ (2 * K0 + 2) * ‖v t - v t₀‖ := by
    by_cases h0 : ‖v t - v t₀‖ = 0
    · have hD0_le : ∀ c : ℝ, 0 < c → D0 ≤ c * K0 ^ 2 := fun c hc => by
        have h := hcs c hc
        rw [h0] at h
        nlinarith
      have hD0_z : D0 = 0 := by
        by_contra hne
        have hpos : 0 < D0 := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        have h1 := hD0_le (D0 / (2 * (K0 ^ 2 + 1))) (div_pos hpos (by positivity))
        have hlt : D0 / (2 * (K0 ^ 2 + 1)) * K0 ^ 2 < D0 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      rw [hD0_z]; positivity
    · have hpos : 0 < ‖v t - v t₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      by_cases hK0 : K0 = 0
      · have h := hcs 1 one_pos
        rw [hK0] at h
        nlinarith [hvd_le1, hK0_nn]
      · have hK0_pos : 0 < K0 := lt_of_le_of_ne hK0_nn (Ne.symm hK0)
        have h := hcs (‖v t - v t₀‖ / K0) (div_pos hpos hK0_pos)
        have hsimp : (‖v t - v t₀‖ / K0) * K0 ^ 2 +
            (1 + 1 / (‖v t - v t₀‖ / K0)) * ‖v t - v t₀‖ ^ 2 =
            2 * K0 * ‖v t - v t₀‖ + ‖v t - v t₀‖ ^ 2 := by
          have h1 : ‖v t - v t₀‖ ≠ 0 := hpos.ne'
          have h2 : K0 ≠ 0 := hK0_pos.ne'
          field_simp; ring
        rw [hsimp] at h
        nlinarith [hvd_le1]
  calc D0 ≤ (2 * K0 + 2) * ‖v t - v t₀‖ := hle_bound
    _ ≤ (2 * K0 + 2) * (ε / (2 * (2 * K0 + 2))) := mul_le_mul_of_nonneg_left hvd_kin (by positivity)
    _ = ε / 2 := by
        have hne : (2 * K0 + 2 : ℝ) ≠ 0 := by positivity
        field_simp
    _ < ε := half_lt_self hε

lemma continuousOn_potential {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, ‖s.u t x‖ ^ 6) (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
  have hu06_int : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 6) volume := by
    rw [hf₀]; exact schwartz_integrable_pow f₀ 6 (by norm_num)
  set I0 : ℝ := ∫ x : R3, ‖s.u t₀ x‖ ^ 6
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => by positivity
  set A : ℝ := 1500 * (I0 + 1)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set δ0 : ℝ := min 1 ((ε / (3 * A)) ^ (1 / 6 : ℝ))
  have hδ0_pos : 0 < δ0 := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
  have hδ0_pow6 : δ0 ^ 6 ≤ ε / (3 * A) := by
    calc δ0 ^ 6 ≤ ((ε / (3 * A)) ^ (1 / 6 : ℝ)) ^ 6 :=
          pow_le_pow_left₀ hδ0_pos.le (min_le_right _ _) 6
      _ = ε / (3 * A) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  set Cpot : ℝ := 1500 * ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * (4096 * 27)
  have hCpot_pos : 0 < Cpot := by dsimp only [Cpot]; positivity
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := (ε / (3 * Cpot)) ^ (1 / 6 : ℝ)
  have hr0_pos : 0 < r0 := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hvd_pow6 : ‖v t - v t₀‖ ^ 6 < ε / (3 * Cpot) := by
    calc ‖v t - v t₀‖ ^ 6 < r0 ^ 6 := pow_lt_pow_left₀ hvd (norm_nonneg _) (by norm_num)
      _ = ε / (3 * Cpot) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hu6_int : Integrable (fun x : R3 => ‖s.u t x‖ ^ 6) volume := by
    rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
  have hdiff6_int : Integrable (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) volume := by
    have heq : (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) = fun x => ‖(f - f₀) x‖ ^ 6 := by
      ext x; change ‖s.u t x - s.u t₀ x‖ ^ 6 = ‖f x - f₀ x‖ ^ 6; rw [hf, hf₀]
    rw [heq]; exact schwartz_integrable_pow (f - f₀) 6 (by norm_num)
  rw [Real.dist_eq, ← integral_sub hu6_int hu06_int]
  have hdom_int : Integrable (fun x : R3 =>
      1500 * ((5 / 6) * δ0 ^ 6 * ‖s.u t₀ x‖ ^ 6 + ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ‖s.u t x - s.u t₀ x‖ ^ 6)) volume :=
    ((hu06_int.const_mul _).add (hdiff6_int.const_mul _)).const_mul 1500
  have hint_le : |∫ x : R3, (‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6)| ≤
      1500 * ((5 / 6) * δ0 ^ 6 * I0 + ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) := by
    calc |∫ x : R3, (‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6)|
        ≤ ∫ x : R3, |‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : R3 => ‖s.u t x‖ ^ 6 - ‖s.u t₀ x‖ ^ 6)
      _ ≤ ∫ x : R3, 1500 * ((5 / 6) * δ0 ^ 6 * ‖s.u t₀ x‖ ^ 6 +
            ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ‖s.u t x - s.u t₀ x‖ ^ 6) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom_int
            (Eventually.of_forall fun x => ?_)
          have h1 := abs_pow6_sub_pow6_le (s.u t x) (s.u t₀ x)
          have h2 := young_pow5_scaled (norm_nonneg (s.u t₀ x)) (norm_nonneg (s.u t x - s.u t₀ x)) hδ0_pos
          linarith
      _ = 1500 * ((5 / 6) * δ0 ^ 6 * I0 +
            ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) := by
          rw [integral_const_mul, integral_add (hu06_int.const_mul _) (hdiff6_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have h1 : 1500 * ((5 / 6) * δ0 ^ 6 * I0) ≤ ε / 3 := by
    calc 1500 * ((5 / 6) * δ0 ^ 6 * I0)
        ≤ A * δ0 ^ 6 := by dsimp only [A]; nlinarith [pow_nonneg hδ0_pos.le 6]
      _ ≤ A * (ε / (3 * A)) := mul_le_mul_of_nonneg_left hδ0_pow6 hA_pos.le
      _ = ε / 3 := by field_simp
  have h2 : 1500 * (((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) < ε / 3 := by
    have hsob : ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6 ≤ 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by
      calc ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6
          ≤ 4096 * (3 * ‖v t - v t₀‖ ^ 2) ^ 3 := c0h1_u_diff_L6_le s hv ht ht₀
        _ = 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by ring
    calc 1500 * (((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
        ≤ Cpot * ‖v t - v t₀‖ ^ 6 := by
          have hcoef : (1500 : ℝ) * (((1 / 6) * δ0 ^ (-30 : ℤ) + 1) *
              (4096 * 27 * ‖v t - v t₀‖ ^ 6)) = Cpot * ‖v t - v t₀‖ ^ 6 := by
            dsimp only [Cpot]; ring
          rw [← hcoef]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsob (by positivity)) (by norm_num)
      _ < Cpot * (ε / (3 * Cpot)) := mul_lt_mul_of_pos_left hvd_pow6 hCpot_pos
      _ = ε / 3 := by field_simp
  linarith

lemma continuousOn_energy {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) :
    ContinuousOn (fun t : ℝ => NLSCritical.energy (s.u t)) (Icc (-l) l) := by
  have hcomb : ContinuousOn (fun t : ℝ =>
      (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2) +
      (1 / 6) * (∫ x : R3, ‖s.u t x‖ ^ 6)) (Icc (-l) l) :=
    (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_kinetic_coord s j)).add (continuousOn_const.mul (continuousOn_potential s))
  refine hcomb.congr fun t ht => ?_
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hdu_i : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u t) x‖ ^ 2) volume := fun j => by
    have heq : pdc j (s.u t) = schwartzPdc j f := by ext x; rw [hf]; rfl
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  have hu6_i : Integrable (fun x : R3 => ‖s.u t x‖ ^ 6) volume := by
    rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
  unfold NLSCritical.energy
  change ∫ x : R3, (1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) x‖ ^ 2) + (1 / 6) * ‖s.u t x‖ ^ 6 = _
  rw [integral_add ((integrable_finsetSum _ fun j _ => hdu_i j).const_mul _) (hu6_i.const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hdu_i j]

/- Continuity of weak pairings with a fixed smooth L^2 ∩ L^6 test function φ -/

lemma continuousOn_grad_pairing {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {ψ : R3 → ℂ} (hψ_c : Continuous ψ) (hψ2 : Integrable (fun x : R3 => ‖ψ x‖ ^ 2) volume)
    (j : Fin 3) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, (ψ x * pdc j (s.u t) x).re) (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set M2 : ℝ := ∫ x : R3, ‖ψ x‖ ^ 2
  have hM2_nn : 0 ≤ M2 := integral_nonneg fun _ => sq_nonneg _
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := ε / (Real.sqrt (M2 + 1) + 1)
  have hr0_pos : 0 < r0 := div_pos hε (by positivity)
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hprod_int : ∀ τ ∈ Icc (-l) l, Integrable (fun x : R3 => (ψ x * pdc j (s.u τ) x).re) volume := by
    intro τ hτ
    obtain ⟨f, hf⟩ := s.schwartz τ hτ
    have hdu_i : Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := by
      have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
      rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
    have hc : Continuous (fun x : R3 => (ψ x * pdc j (s.u τ) x).re) :=
      Complex.continuous_re.comp (hψ_c.mul
        ((contDiff_infty_fderiv_apply (sol_contDiff_space s hτ) (e3 j)).continuous))
    refine ((hψ2.const_mul (1 / 2)).add (hdu_i.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    calc |(ψ x * pdc j (s.u τ) x).re|
        ≤ ‖ψ x‖ * ‖pdc j (s.u τ) x‖ := by
          rw [← norm_mul]; exact Complex.abs_re_le_norm _
      _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖ψ x‖ - ‖pdc j (s.u τ) x‖)]
  rw [Real.dist_eq, ← integral_sub (hprod_int t ht) (hprod_int t₀ ht₀)]
  have hdiff_int : Integrable (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) volume := by
    obtain ⟨f, hf⟩ := s.schwartz t ht
    obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
    have heq : (fun x : R3 => ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) =
        fun x => ‖(schwartzPdc j (f - f₀)) x‖ ^ 2 := by
      ext x
      have hsub : (fun y : R3 => (f - f₀) y) = fun y => s.u t y - s.u t₀ y := by
        ext y; change f y - f₀ y = s.u t y - s.u t₀ y; rw [hf, hf₀]
      have hp : pdc j (s.u t) x - pdc j (s.u t₀) x = (schwartzPdc j (f - f₀)) x := by
        change pdc j (s.u t) x - pdc j (s.u t₀) x = fderiv ℝ (fun y => (f - f₀) y) x (e3 j)
        rw [hsub, fderiv_fun_sub ((sol_contDiff_space s ht).differentiable (by simp) x)
          ((sol_contDiff_space s ht₀).differentiable (by simp) x)]
        rfl
      rw [hp]
    rw [heq]; exact schwartz_integrable_pow (schwartzPdc j (f - f₀)) 2 (by norm_num)
  have hcs_c : ∀ c : ℝ, 0 < c →
      |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)| ≤
        (c / 2) * M2 + (1 / (2 * c)) * ‖v t - v t₀‖ ^ 2 := fun c hc => by
    calc |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)|
        ≤ ∫ x : R3, |(ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re| := by
          have hrw : ∀ x : R3, (ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re =
              (ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re := fun x => by
            rw [mul_sub, Complex.sub_re]
          simp_rw [hrw]
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : R3 => (ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re)
      _ ≤ ∫ x : R3, ((c / 2) * ‖ψ x‖ ^ 2 + (1 / (2 * c)) * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((hψ2.const_mul (c / 2)).add (hdiff_int.const_mul (1 / (2 * c))))
            (Eventually.of_forall fun x => ?_)
          have h1 : |(ψ x * (pdc j (s.u t) x - pdc j (s.u t₀) x)).re| ≤
              ‖ψ x‖ * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ := by
            rw [← norm_mul]; exact Complex.abs_re_le_norm _
          have h2 : 0 ≤ (c * ‖ψ x‖ - ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖) ^ 2 / (2 * c) :=
            div_nonneg (sq_nonneg _) (by positivity)
          have hexp : (c / 2) * ‖ψ x‖ ^ 2 + (1 / (2 * c)) * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 -
              ‖ψ x‖ * ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ =
              (c * ‖ψ x‖ - ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖) ^ 2 / (2 * c) := by
            field_simp; ring
          linarith
      _ = (c / 2) * M2 + (1 / (2 * c)) * ∫ x : R3, ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 := by
          rw [integral_add (hψ2.const_mul _) (hdiff_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (c / 2) * M2 + (1 / (2 * c)) * ‖v t - v t₀‖ ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (c0h1_grad_L2_le s hv ht ht₀ j) (by positivity))
  set sM : ℝ := Real.sqrt (M2 + 1)
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr (by positivity)
  by_cases h0 : ‖v t - v t₀‖ = 0
  · have hle : ∀ c : ℝ, 0 < c →
        |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)| ≤ (c / 2) * M2 := fun c hc => by
      simpa [h0] using hcs_c c hc
    have h := hle (ε / (M2 + 1)) (div_pos hε (by positivity))
    calc |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)|
        ≤ (ε / (M2 + 1) / 2) * M2 := h
      _ < ε := by
          rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  · have hpos : 0 < ‖v t - v t₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h := hcs_c (‖v t - v t₀‖ / sM) (div_pos hpos hsM_pos)
    have hsq : sM ^ 2 = M2 + 1 := Real.sq_sqrt (by positivity)
    have hval : (‖v t - v t₀‖ / sM / 2) * M2 + (1 / (2 * (‖v t - v t₀‖ / sM))) * ‖v t - v t₀‖ ^ 2 ≤
        sM * ‖v t - v t₀‖ := by
      have h1 : (‖v t - v t₀‖ / sM / 2) * M2 ≤ (‖v t - v t₀‖ / sM / 2) * sM ^ 2 := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (‖v t - v t₀‖ / sM / 2) * sM ^ 2 +
          (1 / (2 * (‖v t - v t₀‖ / sM))) * ‖v t - v t₀‖ ^ 2 = sM * ‖v t - v t₀‖ := by
        have hne1 : sM ≠ 0 := hsM_pos.ne'
        have hne2 : ‖v t - v t₀‖ ≠ 0 := hpos.ne'
        field_simp; ring
      linarith
    calc |∫ x : R3, ((ψ x * pdc j (s.u t) x).re - (ψ x * pdc j (s.u t₀) x).re)|
        ≤ sM * ‖v t - v t₀‖ := h.trans hval
      _ < sM * r0 := mul_lt_mul_of_pos_left hvd hsM_pos
      _ ≤ ε := by
          dsimp only [r0]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith

lemma nl_pairing_pt_bound (p b d δ0 : ℝ) (hp0 : 0 ≤ p) (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (hδ0 : 0 < δ0) (hδ0_le1 : δ0 ≤ 1) :
    450 * (p * b ^ 4 * d + p * d ^ 5) ≤
      450 * ((5 / 6) * δ0 ^ 6 * (p ^ 6 + b ^ 6) + (1 / 6) * δ0 ^ 6 * p ^ 6 +
        ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * d ^ 6) := by
  have hpb4 : p * b ^ 4 ≤ p ^ 5 + b ^ 5 := by
    rcases le_total p b with hle | hge
    · have h1 : p * b ^ 4 ≤ b ^ 5 := by
        calc p * b ^ 4 ≤ b * b ^ 4 := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = b ^ 5 := by ring
      linarith [pow_nonneg hp0 5]
    · have h1 : p * b ^ 4 ≤ p ^ 5 := by
        calc p * b ^ 4 ≤ p * p ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hge 4) hp0
          _ = p ^ 5 := by ring
      linarith [pow_nonneg hb0 5]
  have hterm1 : p * b ^ 4 * d ≤
      (5 / 6) * δ0 ^ 6 * (p ^ 6 + b ^ 6) + (1 / 3) * δ0 ^ (-30 : ℤ) * d ^ 6 := by
    have h1 := young_pow5_scaled hp0 hd0 hδ0
    have h2 := young_pow5_scaled hb0 hd0 hδ0
    have h3 : p * b ^ 4 * d ≤ p ^ 5 * d + b ^ 5 * d := by
      nlinarith [mul_le_mul_of_nonneg_right hpb4 hd0]
    linarith
  have hterm2 : p * d ^ 5 ≤
      (1 / 6) * δ0 ^ 6 * p ^ 6 + (5 / 6) * δ0 ^ (-6 : ℤ) * d ^ 6 := by
    have h := young_pow5_mul (a := δ0⁻¹ * d) (b := δ0 ^ 5 * p) (by positivity) (by positivity)
    have hL : (δ0⁻¹ * d) ^ 5 * (δ0 ^ 5 * p) = p * d ^ 5 := by
      have hne : δ0 ≠ 0 := hδ0.ne'
      field_simp
    have hR1 : (δ0⁻¹ * d) ^ 6 = δ0 ^ (-6 : ℤ) * d ^ 6 := by
      rw [mul_pow, inv_pow, zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast]
    have hR2 : (δ0 ^ 5 * p) ^ 6 ≤ δ0 ^ 6 * p ^ 6 := by
      have h30 : δ0 ^ 30 ≤ δ0 ^ 6 := pow_le_pow_of_le_one hδ0.le hδ0_le1 (by norm_num)
      have hexp : (δ0 ^ 5 * p) ^ 6 = δ0 ^ 30 * p ^ 6 := by ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_right h30 (by positivity)
    rw [hL, hR1] at h
    linarith
  linarith

lemma continuousOn_nl_pairing {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_c : Continuous φ) (hφ6 : Integrable (fun x : R3 => ‖φ x‖ ^ 6) volume) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, (φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re)
      (Icc (-l) l) := by
  obtain ⟨v, hv⟩ := s.C0H1
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
  have hu06_int : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 6) volume := by
    rw [hf₀]; exact schwartz_integrable_pow f₀ 6 (by norm_num)
  set P6 : ℝ := ∫ x : R3, ‖φ x‖ ^ 6
  set I0 : ℝ := ∫ x : R3, ‖s.u t₀ x‖ ^ 6
  have hP6_nn : 0 ≤ P6 := integral_nonneg fun _ => by positivity
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => by positivity
  set A : ℝ := 450 * ((5 / 6) * (P6 + I0) + (1 / 6) * P6 + 1)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set δ0 : ℝ := min 1 ((ε / (2 * A)) ^ (1 / 6 : ℝ))
  have hδ0_pos : 0 < δ0 := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
  have hδ0_pow6 : δ0 ^ 6 ≤ ε / (2 * A) := by
    calc δ0 ^ 6 ≤ ((ε / (2 * A)) ^ (1 / 6 : ℝ)) ^ 6 :=
          pow_le_pow_left₀ hδ0_pos.le (min_le_right _ _) 6
      _ = ε / (2 * A) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  set Cnl : ℝ := 450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ) + 1) * (4096 * 27)
  have hCnl_pos : 0 < Cnl := by dsimp only [Cnl]; positivity
  have hv_cont := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set r0 : ℝ := (ε / (3 * Cnl)) ^ (1 / 6 : ℝ)
  have hr0_pos : 0 < r0 := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  obtain ⟨δt, hδt_pos, hδt⟩ := hv_cont r0 hr0_pos
  refine ⟨δt, hδt_pos, fun t ht hdist => ?_⟩
  have hvd : ‖v t - v t₀‖ < r0 := by simpa [dist_eq_norm] using hδt hdist
  have hvd_pow6 : ‖v t - v t₀‖ ^ 6 < ε / (3 * Cnl) := by
    calc ‖v t - v t₀‖ ^ 6 < r0 ^ 6 := pow_lt_pow_left₀ hvd (norm_nonneg _) (by norm_num)
      _ = ε / (3 * Cnl) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (div_pos hε (by positivity)).le]; norm_num
  have hnl_int : ∀ τ ∈ Icc (-l) l,
      Integrable (fun x : R3 => (φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) volume := by
    intro τ hτ
    obtain ⟨f, hf⟩ := s.schwartz τ hτ
    have hu6_i : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 6) volume := by
      rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
    have hc : Continuous (fun x : R3 => (φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) :=
      Complex.continuous_re.comp (hφ_c.mul
        ((Complex.continuous_ofReal.comp ((sol_contDiff_space s hτ).continuous.norm.pow 4)).mul
          (sol_contDiff_space s hτ).continuous))
    refine ((hφ6.const_mul (1 / 6)).add (hu6_i.const_mul (5 / 6))).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    calc |(φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
        ≤ ‖φ x‖ * ‖s.u τ x‖ ^ 5 := by
          calc |(φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
              ≤ ‖φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)‖ := Complex.abs_re_le_norm _
            _ = ‖φ x‖ * ‖s.u τ x‖ ^ 5 := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
      _ ≤ (1 / 6) * ‖φ x‖ ^ 6 + (5 / 6) * ‖s.u τ x‖ ^ 6 := by
          have h := young_pow5_mul (norm_nonneg (s.u τ x)) (norm_nonneg (φ x))
          linarith
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have hdiff6_int : Integrable (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) volume := by
    have heq : (fun x : R3 => ‖s.u t x - s.u t₀ x‖ ^ 6) = fun x => ‖(f - f₀) x‖ ^ 6 := by
      ext x; change ‖s.u t x - s.u t₀ x‖ ^ 6 = ‖f x - f₀ x‖ ^ 6; rw [hf, hf₀]
    rw [heq]; exact schwartz_integrable_pow (f - f₀) 6 (by norm_num)
  rw [Real.dist_eq, ← integral_sub (hnl_int t ht) (hnl_int t₀ ht₀)]
  have hdom1 : Integrable (fun x : R3 => (5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6)) volume :=
    (hφ6.add hu06_int).const_mul _
  have hdom2 : Integrable (fun x : R3 => (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6) volume :=
    hφ6.const_mul _
  have hdom3 : Integrable (fun x : R3 =>
      ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ‖s.u t x - s.u t₀ x‖ ^ 6) volume :=
    hdiff6_int.const_mul _
  have hdom : Integrable (fun x : R3 =>
      450 * ((5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6) +
        (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6 +
        ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ‖s.u t x - s.u t₀ x‖ ^ 6)) volume :=
    ((hdom1.add hdom2).add hdom3).const_mul 450
  have hint_le : |∫ x : R3, ((φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re -
        (φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re)| ≤
      450 * ((5 / 6) * δ0 ^ 6 * (P6 + I0) + (1 / 6) * δ0 ^ 6 * P6 +
        ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) := by
    calc |∫ x : R3, ((φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re -
            (φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re)|
        ≤ ∫ x : R3, |(φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
            (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re| := by
          have hrw : ∀ x : R3,
              (φ x * (((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x)).re -
              (φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re =
              (φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re := fun x => by
            rw [mul_sub, Complex.sub_re]
          simp_rw [hrw]
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x : R3 => (φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
              (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re)
      _ ≤ ∫ x : R3, 450 * ((5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6) +
            (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6 +
            ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * ‖s.u t x - s.u t₀ x‖ ^ 6) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom
            (Eventually.of_forall fun x => ?_)
          have hstep1 : |(φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re| ≤
              450 * (‖φ x‖ * ‖s.u t₀ x‖ ^ 4 * ‖s.u t x - s.u t₀ x‖ +
                ‖φ x‖ * ‖s.u t x - s.u t₀ x‖ ^ 5) := by
            calc |(φ x * ((((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                    (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x))).re|
                ≤ ‖φ x‖ * ‖(((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x) -
                    (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)‖ := by
                  rw [← norm_mul]; exact Complex.abs_re_le_norm _
              _ ≤ ‖φ x‖ * (450 * ‖s.u t₀ x‖ ^ 4 * ‖s.u t x - s.u t₀ x‖ +
                    450 * ‖s.u t x - s.u t₀ x‖ ^ 5) :=
                  mul_le_mul_of_nonneg_left (norm_pow4_mul_sub_le (s.u t x) (s.u t₀ x)) (norm_nonneg _)
              _ = _ := by ring
          exact hstep1.trans (nl_pairing_pt_bound ‖φ x‖ ‖s.u t₀ x‖ ‖s.u t x - s.u t₀ x‖ δ0
            (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hδ0_pos (min_le_left _ _))
      _ = _ := by
          have hdom12 : Integrable (fun x : R3 =>
              (5 / 6) * δ0 ^ 6 * (‖φ x‖ ^ 6 + ‖s.u t₀ x‖ ^ 6) + (1 / 6) * δ0 ^ 6 * ‖φ x‖ ^ 6) volume :=
            hdom1.add hdom2
          rw [integral_const_mul, integral_add hdom12 hdom3, integral_add hdom1 hdom2,
            integral_const_mul, integral_const_mul, integral_const_mul, integral_add hφ6 hu06_int]
  have h1 : 450 * ((5 / 6) * δ0 ^ 6 * (P6 + I0) + (1 / 6) * δ0 ^ 6 * P6) ≤ ε / 2 := by
    calc 450 * ((5 / 6) * δ0 ^ 6 * (P6 + I0) + (1 / 6) * δ0 ^ 6 * P6)
        = 450 * ((5 / 6) * (P6 + I0) + (1 / 6) * P6) * δ0 ^ 6 := by ring
      _ ≤ A * δ0 ^ 6 := by dsimp only [A]; nlinarith [pow_nonneg hδ0_pos.le 6]
      _ ≤ A * (ε / (2 * A)) := mul_le_mul_of_nonneg_left hδ0_pow6 hA_pos.le
      _ = ε / 2 := by field_simp
  have h2 : 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
      ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6) < ε / 3 := by
    have hsob : ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6 ≤ 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by
      calc ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6
          ≤ 4096 * (3 * ‖v t - v t₀‖ ^ 2) ^ 3 := c0h1_u_diff_L6_le s hv ht ht₀
        _ = 4096 * 27 * ‖v t - v t₀‖ ^ 6 := by ring
    calc 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
            ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
        ≤ Cnl * ‖v t - v t₀‖ ^ 6 := by
          have hle_c : 450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * (4096 * 27) ≤ Cnl := by
            dsimp only [Cnl]; linarith
          calc 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
                  ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
              ≤ 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
                  (4096 * 27 * ‖v t - v t₀‖ ^ 6)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsob (by positivity)) (by norm_num)
            _ = (450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * (4096 * 27)) *
                  ‖v t - v t₀‖ ^ 6 := by ring
            _ ≤ Cnl * ‖v t - v t₀‖ ^ 6 := mul_le_mul_of_nonneg_right hle_c (by positivity)
      _ < Cnl * (ε / (3 * Cnl)) := mul_lt_mul_of_pos_left hvd_pow6 hCnl_pos
      _ = ε / 3 := by field_simp
  linarith

/- Section 4: Weak time derivative of τ ↦ ∫ Re(φ * u(τ)) for smooth L^2 ∩ L^6 test function φ -/

lemma cutoff_pairing_hasDerivAt {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ) {R : ℝ} (hRpos : 0 < R)
    {τ : ℝ} (hτ : τ ∈ Ioo (-l) l) :
    HasDerivAt (fun σ => ∫ x : R3, ((cutoffFun R x : ℂ) * φ x * s.u σ x).re)
      ((- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
          pdc j (s.u τ) x).re) -
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
          (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) τ := by
  have hu_cd : ContDiffOn ℝ ∞ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) := s.smooth
  have hdu_cd : ∀ j : Fin 3, ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => pdc j (s.u p.1) p.2) (Icc (-l) l ×ˢ univ) := fun j =>
    contDiffOn_spatial_pdc hl hu_cd j
  have hd2u_cd : ∀ j : Fin 3, ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => pdc j (pdc j (s.u p.1)) p.2) (Icc (-l) l ×ˢ univ) := fun j =>
    contDiffOn_spatial_pdc hl (hdu_cd j) j
  have hcut_φ_cd : ContDiff ℝ ∞ (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun R)).mul hφ_cd
  have hcut_φ_supp : HasCompactSupport (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    ((hasCompactSupport_cutoffFun hRpos).comp_left Complex.ofReal_zero).mul_right
  let F : ℝ → R3 → ℝ := fun σ x => ((cutoffFun R x : ℂ) * φ x * s.u σ x).re
  let F' : ℝ → R3 → ℝ := fun σ x =>
    ((cutoffFun R x : ℂ) * φ x *
      (Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u σ)) x) -
        Complex.I * (((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x))).re
  have hcut_c : Continuous (fun p : ℝ × R3 => (cutoffFun R p.2 : ℂ) * φ p.2) :=
    hcut_φ_cd.continuous.comp continuous_snd
  have hF_c : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ) := by
    have heq : Function.uncurry F = fun p : ℝ × R3 => ((cutoffFun R p.2 : ℂ) * φ p.2 * s.u p.1 p.2).re := by
      funext ⟨σ, x⟩; rfl
    rw [heq]
    exact Complex.continuous_re.comp_continuousOn (hcut_c.continuousOn.mul hu_cd.continuousOn)
  have hF'_c : ContinuousOn (Function.uncurry F') (Icc (-l) l ×ˢ univ) := by
    have heq : Function.uncurry F' = fun p : ℝ × R3 =>
        ((cutoffFun R p.2 : ℂ) * φ p.2 *
          (Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u p.1)) p.2) -
            Complex.I * (((‖s.u p.1 p.2‖ ^ 4 : ℝ) : ℂ) * s.u p.1 p.2))).re := by
      funext ⟨σ, x⟩; rfl
    rw [heq]
    have hlap_c : ContinuousOn (fun p : ℝ × R3 => ∑ j : Fin 3, pdc j (pdc j (s.u p.1)) p.2)
        (Icc (-l) l ×ˢ univ) :=
      continuousOn_finsetSum Finset.univ fun j _ => (hd2u_cd j).continuousOn
    have hnl_c : ContinuousOn (fun p : ℝ × R3 => (((‖s.u p.1 p.2‖ ^ 4 : ℝ) : ℂ) * s.u p.1 p.2))
        (Icc (-l) l ×ˢ univ) :=
      (Complex.continuous_ofReal.comp_continuousOn ((hu_cd.continuousOn.norm).pow 4)).mul hu_cd.continuousOn
    exact Complex.continuous_re.comp_continuousOn
      (hcut_c.continuousOn.mul ((continuousOn_const.mul hlap_c).sub (continuousOn_const.mul hnl_c)))
  have hderiv_pt : ∀ σ ∈ Ioo (-l) l, ∀ x : R3, HasDerivAt (fun r => F r x) (F' σ x) σ := by
    intro σ hσ x
    have hcd := sol_contDiffAt_open s hσ x
    have hu_t : HasDerivAt (fun r => s.u r x) (deriv (s.u · x) σ) σ := by
      have hline : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : R3)) σ :=
        (hasDerivAt_id σ).prodMk (hasDerivAt_const σ x)
      exact (((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt σ hline).differentiableAt).hasDerivAt
    have hpde := s.solution σ (Ioo_subset_Icc_self hσ) x
    have hdtu : deriv (s.u · x) σ =
        Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u σ)) x) -
          Complex.I * (((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x) := by
      have hmul : Complex.I * deriv (s.u · x) σ =
          (((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x) - Δ (s.u σ) x := by
        have := eq_sub_of_add_eq hpde; simpa using this
      have h1 : (-Complex.I) * (Complex.I * deriv (s.u · x) σ) =
          (-Complex.I) * ((((‖s.u σ x‖ ^ 4 : ℝ) : ℂ) * s.u σ x) - Δ (s.u σ) x) := congrArg _ hmul
      rw [← mul_assoc] at h1
      simp only [neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h1
      have hu2 : ContDiff ℝ 2 (s.u σ) :=
        (sol_contDiff_space s (Ioo_subset_Icc_self hσ)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [h1, laplacian_eq_sum_pdc hu2 x]; ring
    have hd1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ
      (hu_t.const_mul ((cutoffFun R x : ℂ) * φ x))
    rw [hdtu] at hd1
    exact hd1
  have hfin : (volume : Measure R3) (Metric.closedBall (0 : R3) (2 * R)) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hd_int : HasDerivAt (fun σ => ∫ x : R3, F σ x) (∫ x : R3, F' τ x) τ :=
    hasDerivAt_integral_compact (isCompact_closedBall (0 : R3) (2 * R))
      measurableSet_closedBall hfin
      hF_c hF'_c
      (fun σ _ x hx => by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        have hz := cutoffFun_eq_zero_of_le_norm hRpos hx.le
        exact ⟨by simp [F, hz], by simp [F', hz]⟩)
      hderiv_pt hτ
  have hint_eq : ∫ x : R3, F' τ x =
      (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
          pdc j (s.u τ) x).re) -
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
          (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re := by
    have hu_s := sol_contDiff_space s (Ioo_subset_Icc_self hτ)
    have hterm_int : ∀ j : Fin 3, Integrable (fun x : R3 =>
        (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) volume := fun j => by
      have hc : Continuous (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) :=
        Complex.continuous_re.comp ((continuous_const.mul hcut_φ_cd.continuous).mul
          (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu_s (e3 j)) (e3 j)).continuous)
      have hsupp : HasCompactSupport (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) :=
        ((hcut_φ_supp.mul_left).mul_right).comp_left rfl
      exact hc.integrable_of_hasCompactSupport hsupp
    have hnl_int : Integrable (fun x : R3 =>
        (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) volume := by
      have hc : Continuous (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) :=
        Complex.continuous_re.comp ((continuous_const.mul hcut_φ_cd.continuous).mul
          ((Complex.continuous_ofReal.comp (hu_s.continuous.norm.pow 4)).mul hu_s.continuous))
      have hsupp : HasCompactSupport (fun x : R3 =>
          (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) :=
        ((hcut_φ_supp.mul_left).mul_right).comp_left rfl
      exact hc.integrable_of_hasCompactSupport hsupp
    have hsplit : (fun x : R3 => F' τ x) = fun x =>
        (∑ j : Fin 3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re) -
        (Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re := by
      ext x
      dsimp only [F']
      have hring : (cutoffFun R x : ℂ) * φ x *
          (Complex.I * (∑ j : Fin 3, pdc j (pdc j (s.u τ)) x) -
            Complex.I * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)) =
          (∑ j : Fin 3, Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x) -
          Complex.I * ((cutoffFun R x : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x) := by
        rw [mul_sub, ← mul_assoc, mul_comm ((cutoffFun R x : ℂ) * φ x) Complex.I, Finset.mul_sum]
        congr 1; ring
      rw [hring, Complex.sub_re, Complex.re_sum]
    rw [hsplit, integral_sub (integrable_finsetSum _ fun j _ => hterm_int j) hnl_int,
      integral_finsetSum _ fun j _ => hterm_int j]
    have hibp : ∀ j : Fin 3,
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) * pdc j (pdc j (s.u τ)) x).re =
          - ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
              pdc j (s.u τ) x).re := fun j => by
      have hg_cd : ContDiff ℝ 1 (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) :=
        (contDiff_const.mul hcut_φ_cd).of_le (by simp)
      have hg_supp : HasCompactSupport (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) :=
        hcut_φ_supp.mul_left
      have hf_cd : ContDiff ℝ 1 (pdc j (s.u τ)) :=
        (contDiff_infty_fderiv_apply hu_s (e3 j)).of_le (by simp)
      have h1 := ibp_coord_complex_re hg_cd hg_supp hf_cd j
      have hpd_const : ∀ x : R3,
          pdc j (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) x =
            Complex.I * pdc j (fun y : R3 => (cutoffFun R y : ℂ) * φ y) x := fun x => by
        have hd := (hcut_φ_cd.differentiable (by simp) x).hasFDerivAt.const_mul Complex.I
        change fderiv ℝ (fun y : R3 => Complex.I * ((cutoffFun R y : ℂ) * φ y)) x (e3 j) = _
        rw [hd.fderiv]; rfl
      simpa only [hpd_const] using h1
    simp_rw [hibp, Finset.sum_neg_distrib]
  rwa [hint_eq] at hd_int

lemma cutoff_pairing_continuousOn {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ) {R : ℝ} (hRpos : 0 < R) :
    ContinuousOn (fun τ =>
      (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
          pdc j (s.u τ) x).re) -
        ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
          (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) (Icc (-l) l) := by
  have hcut_φ_cd : ContDiff ℝ ∞ (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun R)).mul hφ_cd
  have hcut_φ_supp : HasCompactSupport (fun y : R3 => (cutoffFun R y : ℂ) * φ y) :=
    ((hasCompactSupport_cutoffFun hRpos).comp_left Complex.ofReal_zero).mul_right
  have h1 : ContinuousOn (fun τ => - ∑ j : Fin 3,
      ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
        pdc j (s.u τ) x).re) (Icc (-l) l) := by
    refine (continuousOn_finsetSum Finset.univ fun j _ => ?_).neg
    have hψ_c : Continuous (fun x : R3 => Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x) :=
      continuous_const.mul (contDiff_infty_fderiv_apply hcut_φ_cd (e3 j)).continuous
    have hψ_supp : HasCompactSupport (fun x : R3 =>
        Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x) :=
      (hasCompactSupport_fderiv_apply hcut_φ_supp (e3 j)).mul_left
    have hψ2_c : Continuous (fun x : R3 => ‖Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x‖ ^ 2) :=
      (continuous_norm.pow 2).comp hψ_c
    have hψ2_s : HasCompactSupport (fun x : R3 => ‖Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x‖ ^ 2) :=
      hψ_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    have hψ2 : Integrable (fun x : R3 => ‖Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x‖ ^ 2) volume :=
      hψ2_c.integrable_of_hasCompactSupport hψ2_s
    exact continuousOn_grad_pairing s hψ_c hψ2 j
  have h2 : ContinuousOn (fun τ =>
      ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
        (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re) (Icc (-l) l) := by
    have hψ_c : Continuous (fun x : R3 => Complex.I * ((cutoffFun R x : ℂ) * φ x)) :=
      continuous_const.mul hcut_φ_cd.continuous
    have hψ_supp : HasCompactSupport (fun x : R3 => Complex.I * ((cutoffFun R x : ℂ) * φ x)) :=
      hcut_φ_supp.mul_left
    have hψ6_c : Continuous (fun x : R3 => ‖Complex.I * ((cutoffFun R x : ℂ) * φ x)‖ ^ 6) :=
      (continuous_norm.pow 6).comp hψ_c
    have hψ6_s : HasCompactSupport (fun x : R3 => ‖Complex.I * ((cutoffFun R x : ℂ) * φ x)‖ ^ 6) :=
      hψ_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 6) (by simp)
    have hψ6 : Integrable (fun x : R3 => ‖Complex.I * ((cutoffFun R x : ℂ) * φ x)‖ ^ 6) volume :=
      hψ6_c.integrable_of_hasCompactSupport hψ6_s
    exact continuousOn_nl_pairing s hψ_c hψ6
  exact h1.sub h2

lemma weak_pairing_hasDerivAt {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {φ : R3 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ2 : Integrable (fun x : R3 => ‖φ x‖ ^ 2) volume)
    (hφ6 : Integrable (fun x : R3 => ‖φ x‖ ^ 6) volume)
    (hdφ2 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j φ x‖ ^ 2) volume)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-l) l) :
    HasDerivAt (fun τ : ℝ => ∫ x : R3, (φ x * s.u τ x).re)
      ((- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u t₀) x).re) -
        ∫ x : R3, (Complex.I * φ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re) t₀ := by
  obtain ⟨v, hv⟩ := s.C0H1
  obtain ⟨Mχ, hMχ_pos, hMχ⟩ := cutoffFun_pd_bound
  obtain ⟨Kv, hKv⟩ := isCompact_Icc.exists_bound_of_continuousOn v.continuous.continuousOn
  set K1 : ℝ := max Kv 0
  have hK1_nn : 0 ≤ K1 := le_max_right _ _
  have hv_le : ∀ τ ∈ Icc (-l) l, ‖v τ‖ ≤ K1 := fun τ hτ => (hKv τ hτ).trans (le_max_left _ _)
  let h : ℝ → ℝ := fun τ =>
    (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u τ) x).re) -
      ∫ x : R3, (Complex.I * φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re
  have hh_cont : ContinuousOn h (Icc (-l) l) := by
    have h1 : ContinuousOn (fun τ => - ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u τ) x).re)
        (Icc (-l) l) := by
      refine (continuousOn_finsetSum Finset.univ fun j _ => ?_).neg
      have hψ_c : Continuous (fun x : R3 => Complex.I * pdc j φ x) :=
        continuous_const.mul (contDiff_infty_fderiv_apply hφ_cd (e3 j)).continuous
      have hψ2 : Integrable (fun x : R3 => ‖Complex.I * pdc j φ x‖ ^ 2) volume := by
        simpa [norm_mul] using hdφ2 j
      exact continuousOn_grad_pairing s hψ_c hψ2 j
    have h2 : ContinuousOn (fun τ => ∫ x : R3, (Complex.I * φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
        (Icc (-l) l) := by
      have hψ_c : Continuous (fun x : R3 => Complex.I * φ x) := continuous_const.mul hφ_cd.continuous
      have hψ6 : Integrable (fun x : R3 => ‖Complex.I * φ x‖ ^ 6) volume := by
        simpa [norm_mul] using hφ6
      exact continuousOn_nl_pairing s hψ_c hψ6
    exact h1.sub h2
  let gR : ℝ → ℝ → ℝ := fun R τ => ∫ x : R3, ((cutoffFun R x : ℂ) * φ x * s.u τ x).re
  let hR : ℝ → ℝ → ℝ := fun R τ =>
    (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun R y : ℂ) * φ y) x *
        pdc j (s.u τ) x).re) -
      ∫ x : R3, (Complex.I * ((cutoffFun R x : ℂ) * φ x) *
        (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re
  have hgR_deriv : ∀ R : ℝ, 1 ≤ R → ∀ τ ∈ Ioo (-l) l, HasDerivAt (gR R) (hR R τ) τ := fun R hR1 _ hτ =>
    cutoff_pairing_hasDerivAt hl s hφ_cd (by linarith) hτ
  have hhR_cont : ∀ R : ℝ, 1 ≤ R → ContinuousOn (hR R) (Icc (-l) l) := fun R hR1 =>
    cutoff_pairing_continuousOn s hφ_cd (by linarith)
  -- Step 2: For any t₁ ∈ Ioo (-l) l, pass R_n = n + 1 → ∞ in gR(t₁) - gR(t₀) = ∫_{t₀}^{t₁} hR(τ) dτ
  have hint_id : ∀ t₁ ∈ Ioo (-l) l,
      (∫ x : R3, (φ x * s.u t₁ x).re) - (∫ x : R3, (φ x * s.u t₀ x).re) =
        ∫ τ in t₀..t₁, h τ := by
    intro t₁ ht₁
    let Rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
    have hRpos : ∀ n : ℕ, 0 < Rseq n := fun n => by dsimp only [Rseq]; positivity
    have hRge1 : ∀ n : ℕ, 1 ≤ Rseq n := fun n => by dsimp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have huIcc_sub : uIcc t₀ t₁ ⊆ Ioo (-l) l := fun τ hτ =>
      ⟨lt_of_lt_of_le (lt_min ht₀.1 ht₁.1) hτ.1, lt_of_le_of_lt hτ.2 (max_lt ht₀.2 ht₁.2)⟩
    have hftc : ∀ n : ℕ, gR (Rseq n) t₁ - gR (Rseq n) t₀ = ∫ τ in t₀..t₁, hR (Rseq n) τ := fun n => by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ => hgR_deriv (Rseq n) (hRge1 n) τ (huIcc_sub hτ))
        ((hhR_cont (Rseq n) (hRge1 n)).mono (huIcc_sub.trans Ioo_subset_Icc_self)).intervalIntegrable
    have hcut_lim : ∀ x : R3, Tendsto (fun n : ℕ => cutoffFun (Rseq n) x) atTop (𝓝 1) := fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
      symm
      exact cutoffFun_eq_one_of_norm_le (hRpos n) (by
        have h1 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h2 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        dsimp only [Rseq]; linarith)
    have hpd_cut_lim : ∀ j : Fin 3, ∀ x : R3,
        Tendsto (fun n : ℕ => pd j (cutoffFun (Rseq n)) x) atTop (𝓝 0) := fun j x => by
      have hzero : Tendsto (fun n : ℕ => Mχ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact squeeze_zero_norm (fun n => by
        simpa [Real.norm_eq_abs] using hMχ (Rseq n) (hRpos n) j x) hzero
    have hg_lim : ∀ t ∈ Icc (-l) l,
        Tendsto (fun n : ℕ => gR (Rseq n) t) atTop (𝓝 (∫ x : R3, (φ x * s.u t x).re)) := fun t ht => by
      obtain ⟨f, hf⟩ := s.schwartz t ht
      have hu2 : Integrable (fun x : R3 => ‖s.u t x‖ ^ 2) volume := by
        rw [hf]; exact schwartz_integrable_pow f 2 (by norm_num)
      refine tendsto_integral_of_dominated_convergence
        (fun x => (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u t x‖ ^ 2)
        (fun n => (Complex.continuous_re.comp
          (((Complex.continuous_ofReal.comp (contDiff_cutoffFun (Rseq n)).continuous).mul hφ_cd.continuous).mul
            (sol_contDiff_space s ht).continuous)).aestronglyMeasurable)
        ((hφ2.const_mul _).add (hu2.const_mul _))
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |((cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x).re|
              ≤ ‖(cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x‖ := Complex.abs_re_le_norm _
            _ = cutoffFun (Rseq n) x * (‖φ x‖ * ‖s.u t x‖) := by
                rw [norm_mul, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (cutoffFun_nonneg _ _), mul_assoc]
            _ ≤ 1 * (‖φ x‖ * ‖s.u t x‖) :=
                mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (by positivity)
            _ ≤ (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u t x‖ ^ 2 := by
                nlinarith [sq_nonneg (‖φ x‖ - ‖s.u t x‖)])
        (Eventually.of_forall fun x => by
          have h1 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x))
              atTop (𝓝 ((1 : ℂ) * φ x * s.u t x)) :=
            (((Complex.continuous_ofReal.tendsto 1).comp (hcut_lim x)).mul_const (φ x)).mul_const (s.u t x)
          have h2 : Tendsto (fun n : ℕ => ((cutoffFun (Rseq n) x : ℂ) * φ x * s.u t x).re)
              atTop (𝓝 (((1 : ℂ) * φ x * s.u t x).re)) :=
            (Complex.continuous_re.tendsto _).comp h1
          simpa only [one_mul] using h2)
    have hh_pt_lim : ∀ τ ∈ Icc (-l) l, Tendsto (fun n : ℕ => hR (Rseq n) τ) atTop (𝓝 (h τ)) := by
      intro τ hτ
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hdu2 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := fun j => by
        have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
      have hu10 : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 10) volume := by
        rw [hf]; exact schwartz_integrable_pow f 10 (by norm_num)
      have hgrad_lim : ∀ j : Fin 3,
          Tendsto (fun n : ℕ => ∫ x : R3, (Complex.I *
              pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x * pdc j (s.u τ) x).re)
            atTop (𝓝 (∫ x : R3, (Complex.I * pdc j φ x * pdc j (s.u τ) x).re)) := fun j => by
        have hdom : Integrable (fun x : R3 =>
            Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) volume :=
          ((hφ2.const_mul (Mχ ^ 2)).add (hdφ2 j)).add ((hdu2 j).const_mul (1 / 2))
        refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hdom (fun n => ?_) ?_
        · have hcut_φ_cd : ContDiff ℝ ∞ (fun y : R3 => (cutoffFun (Rseq n) y : ℂ) * φ y) :=
            (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun (Rseq n))).mul hφ_cd
          exact (Complex.continuous_re.comp
            ((continuous_const.mul (contDiff_infty_fderiv_apply hcut_φ_cd (e3 j)).continuous).mul
              (contDiff_infty_fderiv_apply (sol_contDiff_space s hτ) (e3 j)).continuous)).aestronglyMeasurable
        · refine Eventually.of_forall fun x => ?_
          rw [pdc_ofReal_mul j ((contDiff_cutoffFun (Rseq n)).differentiable (by simp) x)
            (hφ_cd.differentiable (by simp) x), Real.norm_eq_abs]
          have hnorm_pdc : ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
              (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
            calc ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖
                ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x‖ + ‖(cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ :=
                  norm_add_le _ _
              _ = |pd j (cutoffFun (Rseq n)) x| * ‖φ x‖ + cutoffFun (Rseq n) x * ‖pdc j φ x‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
              _ ≤ (Mχ / Rseq n) * ‖φ x‖ + 1 * ‖pdc j φ x‖ :=
                  add_le_add (mul_le_mul_of_nonneg_right (hMχ (Rseq n) (hRpos n) j x) (norm_nonneg _))
                    (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _))
              _ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
                  have hdiv : Mχ / Rseq n ≤ Mχ := div_le_self hMχ_pos.le (hRge1 n)
                  nlinarith [norm_nonneg (φ x)]
          have hle1 : |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
              (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re| ≤
              (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ := by
            calc |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                    (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re|
                ≤ ‖Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                    (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x‖ :=
                  Complex.abs_re_le_norm _
              _ = ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                    (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ * ‖pdc j (s.u τ) x‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
              _ ≤ (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ :=
                  mul_le_mul_of_nonneg_right hnorm_pdc (norm_nonneg _)
          have hsq : (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ ≤
              Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2 := by
            nlinarith [sq_nonneg (Mχ * ‖φ x‖ + ‖pdc j φ x‖ - ‖pdc j (s.u τ) x‖),
              sq_nonneg (Mχ * ‖φ x‖ - ‖pdc j φ x‖)]
          linarith
        · refine Eventually.of_forall fun x => ?_
          have hpt : ∀ n : ℕ, pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x =
              (pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x := fun n =>
            pdc_ofReal_mul j ((contDiff_cutoffFun (Rseq n)).differentiable (by simp) x)
              (hφ_cd.differentiable (by simp) x)
          simp_rw [hpt]
          have h1 : Tendsto (fun n : ℕ =>
              (pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x)
              atTop (𝓝 (pdc j φ x)) := by
            have ha := ((Complex.continuous_ofReal.tendsto 0).comp (hpd_cut_lim j x)).mul_const (φ x)
            have hb := ((Complex.continuous_ofReal.tendsto 1).comp (hcut_lim x)).mul_const (pdc j φ x)
            simpa using ha.add hb
          exact (Complex.continuous_re.tendsto _).comp ((h1.const_mul Complex.I).mul_const (pdc j (s.u τ) x))
      have hnl_lim :
          Tendsto (fun n : ℕ => ∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
              (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
            atTop (𝓝 (∫ x : R3, (Complex.I * φ x * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun x => (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10)
          (fun n => (Complex.continuous_re.comp
            ((continuous_const.mul ((Complex.continuous_ofReal.comp
              (contDiff_cutoffFun (Rseq n)).continuous).mul hφ_cd.continuous)).mul
              ((Complex.continuous_ofReal.comp ((sol_contDiff_space s hτ).continuous.norm.pow 4)).mul
                (sol_contDiff_space s hτ).continuous))).aestronglyMeasurable)
          ((hφ2.const_mul _).add (hu10.const_mul _))
          (fun n => Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            calc |(Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                    (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
                ≤ ‖Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                    (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)‖ := Complex.abs_re_le_norm _
              _ = cutoffFun (Rseq n) x * (‖φ x‖ * ‖s.u τ x‖ ^ 5) := by
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul,
                    Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (cutoffFun_nonneg _ _),
                    Real.norm_of_nonneg (by positivity : 0 ≤ ‖s.u τ x‖ ^ 4)]; ring
              _ ≤ 1 * (‖φ x‖ * ‖s.u τ x‖ ^ 5) :=
                  mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (by positivity)
              _ ≤ (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10 := by
                  have h := sq_nonneg (‖φ x‖ - ‖s.u τ x‖ ^ 5)
                  have hp : (‖s.u τ x‖ ^ 5) ^ 2 = ‖s.u τ x‖ ^ 10 := by ring
                  nlinarith)
          (Eventually.of_forall fun x => by
            have h1 : Tendsto (fun n : ℕ => Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x))
                atTop (𝓝 (Complex.I * ((1 : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x))) :=
              ((((Complex.continuous_ofReal.tendsto 1).comp (hcut_lim x)).mul_const (φ x)).const_mul
                Complex.I).mul_const ((((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x))
            have h2 : Tendsto (fun n : ℕ => (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
                atTop (𝓝 ((Complex.I * ((1 : ℂ) * φ x) * (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)) :=
              (Complex.continuous_re.tendsto _).comp h1
            simpa only [one_mul] using h2)
      exact (tendsto_finset_sum Finset.univ fun j _ => hgrad_lim j).neg.sub hnl_lim
    -- Uniform L^1_t dominating bound on |hR (Rseq n) τ| over Icc (-l) l using C0H1 + L10_loc
    set Cφ : ℝ := (∑ j : Fin 3, (Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) +
        (1 / 2) * K1 ^ 2)) + (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2)
    let bound : ℝ → ℝ := fun τ => Cφ + (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10)
    have hbound_int : IntervalIntegrable bound volume t₀ t₁ := by
      have hsub : uIoc t₀ t₁ ⊆ Icc (-l) l :=
        uIoc_subset_uIcc.trans (huIcc_sub.trans Ioo_subset_Icc_self)
      have hL10 : IntervalIntegrable (fun τ => ∫ x : R3, ‖s.u τ x‖ ^ 10) volume t₀ t₁ := by
        rw [intervalIntegrable_iff]
        exact s.L10_loc.mono_set hsub
      exact intervalIntegrable_const.add (hL10.const_mul (1 / 2))
    have hbound_le : ∀ n : ℕ, ∀ τ ∈ Icc (-l) l, ‖hR (Rseq n) τ‖ ≤ bound τ := by
      intro n τ hτ
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hdu2 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := fun j => by
        have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
      have hu10 : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 10) volume := by
        rw [hf]; exact schwartz_integrable_pow f 10 (by norm_num)
      have hgrad_le : ∀ j : Fin 3,
          |∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
              pdc j (s.u τ) x).re| ≤
            Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) + (1 / 2) * K1 ^ 2 := fun j => by
        have hdom_x : Integrable (fun x : R3 =>
            Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) volume :=
          ((hφ2.const_mul (Mχ ^ 2)).add (hdφ2 j)).add ((hdu2 j).const_mul (1 / 2))
        calc |∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re|
            ≤ ∫ x : R3, |(Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun x : R3 => (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                  pdc j (s.u τ) x).re)
          _ ≤ ∫ x : R3, (Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2 + (1 / 2) * ‖pdc j (s.u τ) x‖ ^ 2) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hdom_x
                (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [pdc_ofReal_mul j ((contDiff_cutoffFun (Rseq n)).differentiable (by simp) x)
                (hφ_cd.differentiable (by simp) x)]
              have hnorm_pdc : ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                  (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
                calc ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x + (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖
                    ≤ ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x‖ + ‖(cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ :=
                      norm_add_le _ _
                  _ = |pd j (cutoffFun (Rseq n)) x| * ‖φ x‖ + cutoffFun (Rseq n) x * ‖pdc j φ x‖ := by
                      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                        Real.norm_eq_abs, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
                  _ ≤ (Mχ / Rseq n) * ‖φ x‖ + 1 * ‖pdc j φ x‖ :=
                      add_le_add (mul_le_mul_of_nonneg_right (hMχ (Rseq n) (hRpos n) j x) (norm_nonneg _))
                        (mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (norm_nonneg _))
                  _ ≤ Mχ * ‖φ x‖ + ‖pdc j φ x‖ := by
                      have hdiv : Mχ / Rseq n ≤ Mχ := div_le_self hMχ_pos.le (hRge1 n)
                      nlinarith [norm_nonneg (φ x)]
              have hle1 : |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                  (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re| ≤
                  (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ := by
                calc |(Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                        (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x).re|
                    ≤ ‖Complex.I * ((pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                        (cutoffFun (Rseq n) x : ℂ) * pdc j φ x) * pdc j (s.u τ) x‖ :=
                      Complex.abs_re_le_norm _
                  _ = ‖(pd j (cutoffFun (Rseq n)) x : ℂ) * φ x +
                        (cutoffFun (Rseq n) x : ℂ) * pdc j φ x‖ * ‖pdc j (s.u τ) x‖ := by
                      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
                  _ ≤ (Mχ * ‖φ x‖ + ‖pdc j φ x‖) * ‖pdc j (s.u τ) x‖ :=
                      mul_le_mul_of_nonneg_right hnorm_pdc (norm_nonneg _)
              nlinarith [sq_nonneg (Mχ * ‖φ x‖ + ‖pdc j φ x‖ - ‖pdc j (s.u τ) x‖),
                sq_nonneg (Mχ * ‖φ x‖ - ‖pdc j φ x‖)]
          _ = Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) +
              (1 / 2) * (∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) := by
              have hadd1 : Integrable (fun x : R3 => Mχ ^ 2 * ‖φ x‖ ^ 2 + ‖pdc j φ x‖ ^ 2) volume :=
                (hφ2.const_mul (Mχ ^ 2)).add (hdφ2 j)
              rw [integral_add hadd1 ((hdu2 j).const_mul (1 / 2)),
                integral_add (hφ2.const_mul (Mχ ^ 2)) (hdφ2 j),
                integral_const_mul, integral_const_mul]
          _ ≤ Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) + (1 / 2) * K1 ^ 2 := by
              have h1 := c0h1_grad_L2_self_le s hv hτ j
              have h2 : ‖v τ‖ ^ 2 ≤ K1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv_le τ hτ) 2
              linarith
      have hnl_le :
          |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
              (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| ≤
            (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2) + (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10) := by
        calc |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
            ≤ ∫ x : R3, |(Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun x : R3 => (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                  (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
          _ ≤ ∫ x : R3, ((1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                ((hφ2.const_mul _).add (hu10.const_mul _)) (Eventually.of_forall fun x => ?_)
              calc |(Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                      (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
                  ≤ ‖Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                      (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)‖ := Complex.abs_re_le_norm _
                _ = cutoffFun (Rseq n) x * (‖φ x‖ * ‖s.u τ x‖ ^ 5) := by
                    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul,
                      Complex.norm_real, Complex.norm_real,
                      Real.norm_of_nonneg (cutoffFun_nonneg _ _),
                      Real.norm_of_nonneg (by positivity : 0 ≤ ‖s.u τ x‖ ^ 4)]; ring
                _ ≤ 1 * (‖φ x‖ * ‖s.u τ x‖ ^ 5) :=
                    mul_le_mul_of_nonneg_right (cutoffFun_le_one _ _) (by positivity)
                _ ≤ (1 / 2) * ‖φ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 10 := by
                    have h := sq_nonneg (‖φ x‖ - ‖s.u τ x‖ ^ 5)
                    have hp : (‖s.u τ x‖ ^ 5) ^ 2 = ‖s.u τ x‖ ^ 10 := by ring
                    nlinarith
          _ = (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2) + (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10) := by
              rw [integral_add (hφ2.const_mul _) (hu10.const_mul _),
                integral_const_mul, integral_const_mul]
      rw [Real.norm_eq_abs]
      dsimp only [hR, bound, Cφ]
      calc |(- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re) -
              ∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re|
          ≤ |∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re| +
            |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| := by
            have := abs_sub (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re)
              (∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re)
            simpa only [abs_neg] using this
        _ ≤ (∑ j : Fin 3, |∫ x : R3, (Complex.I * pdc j (fun y => (cutoffFun (Rseq n) y : ℂ) * φ y) x *
                pdc j (s.u τ) x).re|) +
            |∫ x : R3, (Complex.I * ((cutoffFun (Rseq n) x : ℂ) * φ x) *
                (((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re| :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
        _ ≤ (∑ j : Fin 3, (Mχ ^ 2 * (∫ x : R3, ‖φ x‖ ^ 2) + (∫ x : R3, ‖pdc j φ x‖ ^ 2) +
                (1 / 2) * K1 ^ 2)) + (1 / 2) * (∫ x : R3, ‖φ x‖ ^ 2) +
              (1 / 2) * (∫ x : R3, ‖s.u τ x‖ ^ 10) := by
            have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hgrad_le j
            linarith
    have hint_lim : Tendsto (fun n : ℕ => ∫ τ in t₀..t₁, hR (Rseq n) τ) atTop
        (𝓝 (∫ τ in t₀..t₁, h τ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · exact Eventually.of_forall fun n =>
          (((hhR_cont (Rseq n) (hRge1 n)).mono
            (uIoc_subset_uIcc.trans (huIcc_sub.trans Ioo_subset_Icc_self))).aestronglyMeasurable
            measurableSet_uIoc)
      · exact Eventually.of_forall fun n => Eventually.of_forall fun τ hτ =>
          hbound_le n τ (huIcc_sub (uIoc_subset_uIcc hτ) |> Ioo_subset_Icc_self)
      · exact Eventually.of_forall fun τ hτ =>
          hh_pt_lim τ (huIcc_sub (uIoc_subset_uIcc hτ) |> Ioo_subset_Icc_self)
    have hdiff_lim : Tendsto (fun n : ℕ => gR (Rseq n) t₁ - gR (Rseq n) t₀) atTop
        (𝓝 ((∫ x : R3, (φ x * s.u t₁ x).re) - (∫ x : R3, (φ x * s.u t₀ x).re))) :=
      (hg_lim t₁ (Ioo_subset_Icc_self ht₁)).sub (hg_lim t₀ (Ioo_subset_Icc_self ht₀))
    exact tendsto_nhds_unique hdiff_lim (by simpa only [hftc] using hint_lim)
  -- Step 3: Apply FTC to ∫ τ in t₀..t, h τ since h is continuous at t₀
  have hIoo_nhds : Ioo (-l) l ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hftc_deriv : HasDerivAt (fun t => ∫ τ in t₀..t, h τ) (h t₀) t₀ := by
    have hcont_at : ContinuousAt h t₀ :=
      (hh_cont t₀ (Ioo_subset_Icc_self ht₀)).continuousAt
        (Filter.mem_of_superset hIoo_nhds Ioo_subset_Icc_self)
    have hint_loc : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable h volume t₀ t := by
      filter_upwards [hIoo_nhds] with t ht
      have hsub : uIcc t₀ t ⊆ Icc (-l) l := fun τ hτ =>
        ⟨(lt_of_lt_of_le (lt_min ht₀.1 ht.1) hτ.1).le, (lt_of_le_of_lt hτ.2 (max_lt ht₀.2 ht.2)).le⟩
      exact (hh_cont.mono hsub).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right (hint_loc.self_of_nhds)
      ((hh_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t₀ ht₀) hcont_at
  have hcongr : (fun t => ∫ x : R3, (φ x * s.u t x).re) =ᶠ[𝓝 t₀]
      fun t => (∫ τ in t₀..t, h τ) + (∫ x : R3, (φ x * s.u t₀ x).re) := by
    filter_upwards [hIoo_nhds] with t ht
    linarith [hint_id t ht]
  exact (hftc_deriv.add_const (∫ x : R3, (φ x * s.u t₀ x).re)).congr_of_eventuallyEq hcongr

/- Section 5: Convexity lower bound, Dini-derivative constancy, and final solution -/

lemma energy_convexity_tangent {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-l) l) :
    ∃ g : ℝ → ℝ, HasDerivAt g 0 t₀ ∧
      ∀ t₁ ∈ Icc (-l) l, g t₁ - g t₀ ≤ NLSCritical.energy (s.u t₁) - NLSCritical.energy (s.u t₀) := by
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ (Ioo_subset_Icc_self ht₀)
  have hu0_cd : ContDiff ℝ ∞ (s.u t₀) := sol_contDiff_space s (Ioo_subset_Icc_self ht₀)
  -- Define test function ψ(x) = |u(t₀,x)|^4 ū(t₀,x) - Δū(t₀,x)
  let ψ : R3 → ℂ := fun x =>
    (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) -
      starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    have hrho2 : ContDiff ℝ ∞ (fun x : R3 => ‖s.u t₀ x‖ ^ 4) := by
      have h1 : ContDiff ℝ ∞ (fun x : R3 => (s.u t₀ x).re ^ 2 + (s.u t₀ x).im ^ 2) :=
        ((Complex.reCLM.contDiff.comp hu0_cd).pow 2).add ((Complex.imCLM.contDiff.comp hu0_cd).pow 2)
      have heq : (fun x : R3 => ‖s.u t₀ x‖ ^ 4) =
          fun x => ((s.u t₀ x).re ^ 2 + (s.u t₀ x).im ^ 2) ^ 2 := by
        ext x
        have hns : ‖s.u t₀ x‖ ^ 2 = (s.u t₀ x).re ^ 2 + (s.u t₀ x).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        calc ‖s.u t₀ x‖ ^ 4 = (‖s.u t₀ x‖ ^ 2) ^ 2 := by ring
          _ = _ := by rw [hns]
      rw [heq]; exact h1.pow 2
    have hnl : ContDiff ℝ ∞ (fun x : R3 => ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) :=
      (Complex.ofRealCLM.contDiff.comp hrho2).mul (Complex.conjCLE.contDiff.comp hu0_cd)
    have hlap : ContDiff ℝ ∞ (fun x : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)) :=
      Complex.conjCLE.contDiff.comp (ContDiff.sum fun j _ =>
        contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j))
    exact hnl.sub hlap
  -- Schwartz integrability of ψ and pdc k ψ
  have hf0_d2 : ∀ j : Fin 3, pdc j (pdc j (s.u t₀)) = schwartzPdc j (schwartzPdc j f₀) := fun j => by
    ext x
    have h1 : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext y; rw [hf₀]; rfl
    change pdc j (pdc j (s.u t₀)) x = pdc j (schwartzPdc j f₀) x
    rw [h1]
  have hf0_d3 : ∀ j k : Fin 3,
      pdc k (pdc j (pdc j (s.u t₀))) = schwartzPdc k (schwartzPdc j (schwartzPdc j f₀)) := fun j k => by
    ext x; change pdc k (pdc j (pdc j (s.u t₀))) x = pdc k (schwartzPdc j (schwartzPdc j f₀)) x
    rw [hf0_d2 j]
  have hψ_pow_int : ∀ m : ℕ, 1 ≤ m → Integrable (fun x : R3 => ‖ψ x‖ ^ m) volume := fun m hm => by
    have hnl_int : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ (5 * m)) volume := by
      rw [hf₀]; exact schwartz_integrable_pow f₀ (5 * m) (by omega)
    have hd2_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ m) volume := fun j => by
      rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) m hm
    have hdom : Integrable (fun x : R3 =>
        (4 : ℝ) ^ m * (‖s.u t₀ x‖ ^ (5 * m) + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m)) volume :=
      (hnl_int.add (integrable_finsetSum _ fun j _ => hd2_int j)).const_mul ((4 : ℝ) ^ m)
    refine hdom.mono' (hψ_cd.continuous.norm.pow m).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]
    have hle1 : ‖ψ x‖ ≤ ‖s.u t₀ x‖ ^ 5 + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ := by
      dsimp only [ψ]
      calc ‖(((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) -
              starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)‖
          ≤ ‖(((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x))‖ +
            ‖starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x)‖ := norm_sub_le _ _
        _ = ‖s.u t₀ x‖ ^ 5 + ‖∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              Complex.norm_conj, Complex.norm_conj]; ring
        _ ≤ ‖s.u t₀ x‖ ^ 5 + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ :=
            add_le_add le_rfl (norm_sum_le _ _)
    have hmax : ∃ a ∈ ({‖s.u t₀ x‖ ^ 5, ‖pdc 0 (pdc 0 (s.u t₀)) x‖,
        ‖pdc 1 (pdc 1 (s.u t₀)) x‖, ‖pdc 2 (pdc 2 (s.u t₀)) x‖} : Finset ℝ),
        ‖ψ x‖ ≤ 4 * a := by
      set s4 : Finset ℝ := {‖s.u t₀ x‖ ^ 5, ‖pdc 0 (pdc 0 (s.u t₀)) x‖,
        ‖pdc 1 (pdc 1 (s.u t₀)) x‖, ‖pdc 2 (pdc 2 (s.u t₀)) x‖}
      have hne : s4.Nonempty := by simp [s4]
      obtain ⟨a, ha_mem, ha_max⟩ := s4.exists_max_image id hne
      refine ⟨a, ha_mem, ?_⟩
      have h0 : ‖s.u t₀ x‖ ^ 5 ≤ a := ha_max _ (by simp [s4])
      have h1 : ‖pdc 0 (pdc 0 (s.u t₀)) x‖ ≤ a := ha_max _ (by simp [s4])
      have h2 : ‖pdc 1 (pdc 1 (s.u t₀)) x‖ ≤ a := ha_max _ (by simp [s4])
      have h3 : ‖pdc 2 (pdc 2 (s.u t₀)) x‖ ≤ a := ha_max _ (by simp [s4])
      have hsum3 : ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ =
          ‖pdc 0 (pdc 0 (s.u t₀)) x‖ + ‖pdc 1 (pdc 1 (s.u t₀)) x‖ + ‖pdc 2 (pdc 2 (s.u t₀)) x‖ := by
        simp [Fin.sum_univ_three]
      linarith
    obtain ⟨a, ha_mem, hle4a⟩ := hmax
    have ha_nn : 0 ≤ a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl <;> positivity
    have ham_le : a ^ m ≤ ‖s.u t₀ x‖ ^ (5 * m) + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m := by
      have hsum3 : ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m =
          ‖pdc 0 (pdc 0 (s.u t₀)) x‖ ^ m + ‖pdc 1 (pdc 1 (s.u t₀)) x‖ ^ m +
          ‖pdc 2 (pdc 2 (s.u t₀)) x‖ ^ m := by simp [Fin.sum_univ_three]
      rw [hsum3]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl
      · rw [← pow_mul]; linarith [pow_nonneg (norm_nonneg (pdc 0 (pdc 0 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 1 (pdc 1 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 2 (pdc 2 (s.u t₀)) x)) m]
      · linarith [pow_nonneg (norm_nonneg (s.u t₀ x)) (5 * m),
          pow_nonneg (norm_nonneg (pdc 1 (pdc 1 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 2 (pdc 2 (s.u t₀)) x)) m]
      · linarith [pow_nonneg (norm_nonneg (s.u t₀ x)) (5 * m),
          pow_nonneg (norm_nonneg (pdc 0 (pdc 0 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 2 (pdc 2 (s.u t₀)) x)) m]
      · linarith [pow_nonneg (norm_nonneg (s.u t₀ x)) (5 * m),
          pow_nonneg (norm_nonneg (pdc 0 (pdc 0 (s.u t₀)) x)) m,
          pow_nonneg (norm_nonneg (pdc 1 (pdc 1 (s.u t₀)) x)) m]
    calc ‖ψ x‖ ^ m ≤ (4 * a) ^ m := pow_le_pow_left₀ (norm_nonneg _) hle4a m
      _ = 4 ^ m * a ^ m := mul_pow 4 a m
      _ ≤ 4 ^ m * (‖s.u t₀ x‖ ^ (5 * m) + ∑ j : Fin 3, ‖pdc j (pdc j (s.u t₀)) x‖ ^ m) :=
          mul_le_mul_of_nonneg_left ham_le (by positivity)
  have hdψ2 : ∀ k : Fin 3, Integrable (fun x : R3 => ‖pdc k ψ x‖ ^ 2) volume := fun k => by
    -- Compute pdc k ψ explicitly
    have hpd_nl : ∀ x : R3,
        pdc k (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y)) x =
          ((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
            starRingEnd ℂ (s.u t₀ x) +
          ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x) := fun x => by
      have hu_d := (hu0_cd.differentiable (by simp) x).hasFDerivAt
      have hre := Complex.reCLM.hasFDerivAt.comp x hu_d
      have him := Complex.imCLM.hasFDerivAt.comp x hu_d
      have hrho_d : HasFDerivAt (fun y : R3 => ‖s.u t₀ y‖ ^ 2)
          ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
           (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x))) x := by
        have h1 : HasFDerivAt (fun y : R3 => (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2)
            ((2 • (s.u t₀ x).re ^ (2 - 1)) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
             (2 • (s.u t₀ x).im ^ (2 - 1)) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x))) x :=
          (hre.pow 2).add (him.pow 2)
        have hfun : (fun y : R3 => ‖s.u t₀ y‖ ^ 2) = fun y => (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2 := by
          ext y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hfun]
        convert h1 using 1
        ext v; simp [two_smul]; ring
      have hrho2_d : HasFDerivAt (fun y : R3 => ‖s.u t₀ y‖ ^ 4)
          ((2 * ‖s.u t₀ x‖ ^ 2) •
            ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
             (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x)))) x := by
        have h1 : HasFDerivAt (fun y : R3 => (‖s.u t₀ y‖ ^ 2) ^ 2)
            ((2 • (‖s.u t₀ x‖ ^ 2) ^ (2 - 1)) •
              ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
               (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x)))) x :=
          hrho_d.pow 2
        have hfun : (fun y : R3 => ‖s.u t₀ y‖ ^ 4) = fun y => (‖s.u t₀ y‖ ^ 2) ^ 2 := by
          ext y; ring
        rw [hfun]
        convert h1 using 1
        ext v; simp [two_smul]; ring
      have hconj_d : HasFDerivAt (fun y : R3 => starRingEnd ℂ (s.u t₀ y))
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u t₀) x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x hu_d
      have hprod : HasFDerivAt (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y))
          (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u t₀) x)) +
           starRingEnd ℂ (s.u t₀ x) • (Complex.ofRealCLM.comp
             ((2 * ‖s.u t₀ x‖ ^ 2) •
               ((2 * (s.u t₀ x).re) • (Complex.reCLM.comp (fderiv ℝ (s.u t₀) x)) +
                (2 * (s.u t₀ x).im) • (Complex.imCLM.comp (fderiv ℝ (s.u t₀) x)))))) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp x hrho2_d).mul hconj_d
      change fderiv ℝ _ x (e3 k) = _
      rw [hprod.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, ContinuousLinearMap.coe_coe,
        Complex.conjCLE_apply, smul_eq_mul]
      have hre_eq : (2 * ‖s.u t₀ x‖ ^ 2) *
          (2 * (s.u t₀ x).re * (pdc k (s.u t₀) x).re + 2 * (s.u t₀ x).im * (pdc k (s.u t₀) x).im) =
          4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      change ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x) +
        starRingEnd ℂ (s.u t₀ x) * (((2 * ‖s.u t₀ x‖ ^ 2) *
          (2 * (s.u t₀ x).re * (pdc k (s.u t₀) x).re + 2 * (s.u t₀ x).im * (pdc k (s.u t₀) x).im) : ℝ) : ℂ) = _
      rw [hre_eq]; ring
    have hpd_lap : ∀ x : R3,
        pdc k (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x =
          starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x) := fun x => by
      have hsum_d : HasFDerivAt (fun y : R3 => ∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)
          (∑ j : Fin 3, fderiv ℝ (pdc j (pdc j (s.u t₀))) x) x :=
        HasFDerivAt.fun_sum fun j _ =>
          ((contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).differentiable
            (by simp) x).hasFDerivAt
      have hconj : HasFDerivAt (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y))
          (Complex.conjCLE.toContinuousLinearMap.comp (∑ j : Fin 3, fderiv ℝ (pdc j (pdc j (s.u t₀))) x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x hsum_d
      change fderiv ℝ _ x (e3 k) = _
      rw [hconj.fderiv]
      simp only [ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.coe_coe,
        Complex.conjCLE_apply]
      rfl
    have hpd_ψ : ∀ x : R3, ‖pdc k ψ x‖ ≤
        5 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ + ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := fun x => by
      have h1 : DifferentiableAt ℝ (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y)) x := by
        have hrho2 : ContDiff ℝ ∞ (fun y : R3 => ‖s.u t₀ y‖ ^ 4) := by
          have hc : ContDiff ℝ ∞ (fun y : R3 => (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2) :=
            ((Complex.reCLM.contDiff.comp hu0_cd).pow 2).add ((Complex.imCLM.contDiff.comp hu0_cd).pow 2)
          have heq : (fun y : R3 => ‖s.u t₀ y‖ ^ 4) =
              fun y => ((s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2) ^ 2 := by
            ext y
            have hns : ‖s.u t₀ y‖ ^ 2 = (s.u t₀ y).re ^ 2 + (s.u t₀ y).im ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            calc ‖s.u t₀ y‖ ^ 4 = (‖s.u t₀ y‖ ^ 2) ^ 2 := by ring
              _ = _ := by rw [hns]
          rw [heq]; exact hc.pow 2
        exact ((Complex.ofRealCLM.contDiff.comp hrho2).mul
          (Complex.conjCLE.contDiff.comp hu0_cd)).differentiable (by simp) x
      have h2 : DifferentiableAt ℝ (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x :=
        (Complex.conjCLE.contDiff.comp (ContDiff.sum fun j _ =>
          contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j))).differentiable
          (by simp) x
      have hsub : pdc k ψ x =
          pdc k (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y)) x -
          pdc k (fun y : R3 => starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x := by
        change fderiv ℝ (fun y : R3 => ((‖s.u t₀ y‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ y) -
          starRingEnd ℂ (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) y)) x (e3 k) = _
        rw [fderiv_fun_sub h1 h2]; rfl
      rw [hsub, hpd_nl x, hpd_lap x]
      calc ‖((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
              starRingEnd ℂ (s.u t₀ x) +
            ((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x) -
            starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x)‖
          ≤ ‖((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
              starRingEnd ℂ (s.u t₀ x)‖ +
            ‖((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x)‖ +
            ‖starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 4 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ + ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ +
            ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := by
            have ha : ‖((4 * ‖s.u t₀ x‖ ^ 2 * (starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re : ℝ) : ℂ) *
                starRingEnd ℂ (s.u t₀ x)‖ ≤ 4 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
                abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * ‖s.u t₀ x‖ ^ 2)]
              have hre : |(starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re| ≤
                  ‖s.u t₀ x‖ * ‖pdc k (s.u t₀) x‖ := by
                calc |(starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re|
                    ≤ ‖starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x‖ := Complex.abs_re_le_norm _
                  _ = ‖s.u t₀ x‖ * ‖pdc k (s.u t₀) x‖ := by rw [norm_mul, Complex.norm_conj]
              calc 4 * ‖s.u t₀ x‖ ^ 2 * |(starRingEnd ℂ (s.u t₀ x) * pdc k (s.u t₀) x).re| * ‖s.u t₀ x‖
                  ≤ 4 * ‖s.u t₀ x‖ ^ 2 * (‖s.u t₀ x‖ * ‖pdc k (s.u t₀) x‖) * ‖s.u t₀ x‖ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre (by positivity)) (norm_nonneg _)
                _ = 4 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ := by ring
            have hb : ‖((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (pdc k (s.u t₀) x)‖ =
                ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_conj]
            have hc : ‖starRingEnd ℂ (∑ j : Fin 3, pdc k (pdc j (pdc j (s.u t₀))) x)‖ ≤
                ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := by
              rw [Complex.norm_conj]; exact norm_sum_le _ _
            linarith
        _ = 5 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ + ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ := by
            ring
    obtain ⟨Cf, hCf⟩ := f₀.decay' 0 0
    have hf0_le : ∀ x : R3, ‖s.u t₀ x‖ ≤ Cf := fun x => by
      rw [hf₀]; change ‖f₀.toFun x‖ ≤ Cf; simpa using hCf x
    have hCf_nn : 0 ≤ Cf := (norm_nonneg (s.u t₀ 0)).trans (hf0_le 0)
    have hdk_int : Integrable (fun x : R3 => ‖pdc k (s.u t₀) x‖ ^ 2) volume := by
      have heq : pdc k (s.u t₀) = schwartzPdc k f₀ := by ext x; rw [hf₀]; rfl
      rw [heq]; exact schwartz_integrable_pow (schwartzPdc k f₀) 2 (by norm_num)
    have hd3_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ ^ 2) volume := fun j => by
      rw [hf0_d3 j k]; exact schwartz_integrable_pow (schwartzPdc k (schwartzPdc j (schwartzPdc j f₀))) 2 (by norm_num)
    have hdom : Integrable (fun x : R3 =>
        4 * (25 * Cf ^ 8 * ‖pdc k (s.u t₀) x‖ ^ 2 +
          ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ ^ 2)) volume :=
      ((hdk_int.const_mul (25 * Cf ^ 8)).add (integrable_finsetSum _ fun j _ => hd3_int j)).const_mul 4
    refine hdom.mono' ((contDiff_infty_fderiv_apply hψ_cd (e3 k)).continuous.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hpd_ψ x
    have h2 : 5 * ‖s.u t₀ x‖ ^ 4 * ‖pdc k (s.u t₀) x‖ ≤ 5 * Cf ^ 4 * ‖pdc k (s.u t₀) x‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf0_le x) 4) (by norm_num))
        (norm_nonneg _)
    set a0 := 5 * Cf ^ 4 * ‖pdc k (s.u t₀) x‖
    set a1 := ‖pdc k (pdc 0 (pdc 0 (s.u t₀))) x‖
    set a2 := ‖pdc k (pdc 1 (pdc 1 (s.u t₀))) x‖
    set a3 := ‖pdc k (pdc 2 (pdc 2 (s.u t₀))) x‖
    have hsum3 : ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ = a1 + a2 + a3 := by
      simp [Fin.sum_univ_three, a1, a2, a3]
    have hsum3sq : ∑ j : Fin 3, ‖pdc k (pdc j (pdc j (s.u t₀))) x‖ ^ 2 = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
      simp [Fin.sum_univ_three, a1, a2, a3]
    have hle4 : ‖pdc k ψ x‖ ≤ a0 + a1 + a2 + a3 := by rw [hsum3] at h1; linarith
    have hsq4 : (a0 + a1 + a2 + a3) ^ 2 ≤ 4 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
      nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
        sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
    have ha0sq : a0 ^ 2 = 25 * Cf ^ 8 * ‖pdc k (s.u t₀) x‖ ^ 2 := by dsimp only [a0]; ring
    rw [hsum3sq]
    calc ‖pdc k ψ x‖ ^ 2 ≤ (a0 + a1 + a2 + a3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle4 2
      _ ≤ 4 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := hsq4
      _ = 4 * (25 * Cf ^ 8 * ‖pdc k (s.u t₀) x‖ ^ 2 + (a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) := by rw [ha0sq]; ring
  -- Now set g(τ) = ∫ Re(ψ * u(τ))
  refine ⟨fun τ => ∫ x : R3, (ψ x * s.u τ x).re, ?_, ?_⟩
  · -- Prove HasDerivAt g 0 t₀ using weak_pairing_hasDerivAt + 1st-order IBP at t₀
    have hd := weak_pairing_hasDerivAt hl s hψ_cd (hψ_pow_int 2 (by norm_num))
      (hψ_pow_int 6 (by norm_num)) hdψ2 ht₀
    have hzero : (- ∑ j : Fin 3, ∫ x : R3, (Complex.I * pdc j ψ x * pdc j (s.u t₀) x).re) -
        ∫ x : R3, (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re = 0 := by
      have hibp : ∀ j : Fin 3,
          - ∫ x : R3, (Complex.I * pdc j ψ x * pdc j (s.u t₀) x).re =
            ∫ x : R3, (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re := fun j => by
        have hψ2 := hψ_pow_int 2 (by norm_num)
        have hdu2 : Integrable (fun x : R3 => ‖pdc j (s.u t₀) x‖ ^ 2) volume := by
          have heq : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
          rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₀) 2 (by norm_num)
        have hd2u2 : Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2) volume := by
          rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) 2 (by norm_num)
        have hpdI : ∀ x : R3, pdc j (fun y => Complex.I * ψ y) x = Complex.I * pdc j ψ x := fun x => by
          have h := (hψ_cd.differentiable (by simp) x).hasFDerivAt.const_mul Complex.I
          change fderiv ℝ (fun y => Complex.I * ψ y) x (e3 j) = _
          rw [h.fderiv]; rfl
        have hmul_int : ∀ (a b : R3 → ℂ), Continuous a → Continuous b →
            Integrable (fun x : R3 => ‖a x‖ ^ 2) volume →
            Integrable (fun x : R3 => ‖b x‖ ^ 2) volume →
            Integrable (fun x : R3 => ‖a x‖ * ‖b x‖) volume := fun a b ha hb ha2 hb2 =>
          ((ha2.const_mul (1 / 2)).add (hb2.const_mul (1 / 2))).mono'
            (ha.norm.aestronglyMeasurable.mul hb.norm.aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (‖a x‖ - ‖b x‖)])
        have hIψ_c : Continuous (fun x => Complex.I * ψ x) := continuous_const.mul hψ_cd.continuous
        have hIψ2 : Integrable (fun x : R3 => ‖Complex.I * ψ x‖ ^ 2) volume := by simpa [norm_mul] using hψ2
        have hIdψ_c : Continuous (fun x => pdc j (fun y => Complex.I * ψ y) x) := by
          simp_rw [hpdI]; exact continuous_const.mul (contDiff_infty_fderiv_apply hψ_cd (e3 j)).continuous
        have hIdψ2 : Integrable (fun x : R3 => ‖pdc j (fun y => Complex.I * ψ y) x‖ ^ 2) volume := by
          simp_rw [hpdI]; simpa [norm_mul] using hdψ2 j
        have h1 := ibp_decay_complex_re
          ((contDiff_const.mul hψ_cd).of_le (by simp))
          ((contDiff_infty_fderiv_apply hu0_cd (e3 j)).of_le (by simp)) j
          (hmul_int _ _ hIψ_c (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).continuous hIψ2 hd2u2)
          (hmul_int _ _ hIdψ_c (contDiff_infty_fderiv_apply hu0_cd (e3 j)).continuous hIdψ2 hdu2)
          (hmul_int _ _ hIψ_c (contDiff_infty_fderiv_apply hu0_cd (e3 j)).continuous hIψ2 hdu2)
        simp_rw [hpdI] at h1
        exact h1.symm
      rw [← Finset.sum_neg_distrib]
      simp_rw [hibp]
      have hterm_int : ∀ j : Fin 3,
          Integrable (fun x : R3 => (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) volume := fun j => by
        have hψ2 := hψ_pow_int 2 (by norm_num)
        have hd2u2 : Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2) volume := by
          rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) 2 (by norm_num)
        have hc : Continuous (fun x : R3 => (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) :=
          Complex.continuous_re.comp ((continuous_const.mul hψ_cd.continuous).mul
            (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).continuous)
        exact ((hψ2.const_mul (1 / 2)).add (hd2u2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            calc |(Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re|
                ≤ ‖Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x‖ := Complex.abs_re_le_norm _
              _ = ‖ψ x‖ * ‖pdc j (pdc j (s.u t₀)) x‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
              _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2 := by
                  nlinarith [sq_nonneg (‖ψ x‖ - ‖pdc j (pdc j (s.u t₀)) x‖)])
      have hnl_int : Integrable (fun x : R3 =>
          (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re) volume := by
        have hψ2 := hψ_pow_int 2 (by norm_num)
        have hu10 : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 10) volume := by
          rw [hf₀]; exact schwartz_integrable_pow f₀ 10 (by norm_num)
        have hc : Continuous (fun x : R3 => (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re) :=
          Complex.continuous_re.comp ((continuous_const.mul hψ_cd.continuous).mul
            ((Complex.continuous_ofReal.comp (hu0_cd.continuous.norm.pow 4)).mul hu0_cd.continuous))
        exact ((hψ2.const_mul (1 / 2)).add (hu10.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            calc |(Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re|
                ≤ ‖Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)‖ := Complex.abs_re_le_norm _
              _ = ‖ψ x‖ * ‖s.u t₀ x‖ ^ 5 := by
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul,
                    Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
              _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖s.u t₀ x‖ ^ 10 := by
                  have h := sq_nonneg (‖ψ x‖ - ‖s.u t₀ x‖ ^ 5)
                  have hp : (‖s.u t₀ x‖ ^ 5) ^ 2 = ‖s.u t₀ x‖ ^ 10 := by ring
                  nlinarith)
      rw [← integral_finsetSum _ fun j _ => hterm_int j,
        ← integral_sub (integrable_finsetSum _ fun j _ => hterm_int j) hnl_int]
      have hzero_pt : ∀ x : R3,
          (∑ j : Fin 3, (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) -
            (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re = 0 := fun x => by
        have hconj_ψ : starRingEnd ℂ (ψ x) =
            (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x) - (∑ j : Fin 3, pdc j (pdc j (s.u t₀)) x) := by
          dsimp only [ψ]
          rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.conj_conj]
        have hsum_eq : (∑ j : Fin 3, (Complex.I * ψ x * pdc j (pdc j (s.u t₀)) x).re) -
            (Complex.I * ψ x * (((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * s.u t₀ x)).re =
            ((-Complex.I) * (ψ x * starRingEnd ℂ (ψ x))).re := by
          rw [← Complex.re_sum, ← Finset.mul_sum, ← Complex.sub_re, ← mul_sub, hconj_ψ]
          congr 1; ring
        rw [hsum_eq, Complex.mul_conj]
        simp [Complex.mul_re]
      simp_rw [hzero_pt, integral_zero]
    rwa [hzero] at hd
  · -- Prove convexity lower bound g(t₁) - g(t₀) ≤ E(t₁) - E(t₀) for all t₁ ∈ Icc (-l) l
    intro t₁ ht₁
    obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
    have hu1_cd : ContDiff ℝ ∞ (s.u t₁) := sol_contDiff_space s ht₁
    -- Split energy E(t₁) and E(t₀)
    have he_split : ∀ τ ∈ Icc (-l) l, NLSCritical.energy (s.u τ) =
        (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) +
        (1 / 6) * (∫ x : R3, ‖s.u τ x‖ ^ 6) := fun τ hτ => by
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hdu_i : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := fun j => by
        have heq : pdc j (s.u τ) = schwartzPdc j f := by ext x; rw [hf]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
      have hu6_i : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 6) volume := by
        rw [hf]; exact schwartz_integrable_pow f 6 (by norm_num)
      unfold NLSCritical.energy
      change ∫ x : R3, (1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u τ) x‖ ^ 2) + (1 / 6) * ‖s.u τ x‖ ^ 6 = _
      rw [integral_add ((integrable_finsetSum _ fun j _ => hdu_i j).const_mul _) (hu6_i.const_mul _),
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hdu_i j]
    -- Integrability of g(t₁) and g(t₀)
    have hg_int : ∀ τ ∈ Icc (-l) l, Integrable (fun x : R3 => (ψ x * s.u τ x).re) volume := fun τ hτ => by
      obtain ⟨f, hf⟩ := s.schwartz τ hτ
      have hu2 : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 2) volume := by
        rw [hf]; exact schwartz_integrable_pow f 2 (by norm_num)
      have hψ2 := hψ_pow_int 2 (by norm_num)
      have hc : Continuous (fun x : R3 => (ψ x * s.u τ x).re) :=
        Complex.continuous_re.comp (hψ_cd.continuous.mul (sol_contDiff_space s hτ).continuous)
      exact ((hψ2.const_mul (1 / 2)).add (hu2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |(ψ x * s.u τ x).re| ≤ ‖ψ x‖ * ‖s.u τ x‖ := by
                rw [← norm_mul]; exact Complex.abs_re_le_norm _
            _ ≤ (1 / 2) * ‖ψ x‖ ^ 2 + (1 / 2) * ‖s.u τ x‖ ^ 2 := by
                nlinarith [sq_nonneg (‖ψ x‖ - ‖s.u τ x‖)])
    -- Rewrite g(t₁) - g(t₀) as potential linear part + kinetic linear part (via IBP)
    let w : R3 → ℂ := fun x => s.u t₁ x - s.u t₀ x
    have hw_eq : w = fun x => (f₁ - f₀) x := by ext x; dsimp only [w]; change s.u t₁ x - s.u t₀ x = f₁ x - f₀ x; rw [hf₁, hf₀]
    have hw_cd : ContDiff ℝ ∞ w := hu1_cd.sub hu0_cd
    have hpot_lin_int : Integrable (fun x : R3 =>
        ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re) volume := by
      have hu10 : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 10) volume := by
        rw [hf₀]; exact schwartz_integrable_pow f₀ 10 (by norm_num)
      have hw2 : Integrable (fun x : R3 => ‖w x‖ ^ 2) volume := by
        rw [hw_eq]; exact schwartz_integrable_pow (f₁ - f₀) 2 (by norm_num)
      have hc : Continuous (fun x : R3 => ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re) :=
        Complex.continuous_re.comp (((Complex.continuous_ofReal.comp (hu0_cd.continuous.norm.pow 4)).mul
          (Complex.conjCLE.continuous.comp hu0_cd.continuous)).mul hw_cd.continuous)
      exact ((hu10.const_mul (1 / 2)).add (hw2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re|
              ≤ ‖(((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x‖ := Complex.abs_re_le_norm _
            _ = ‖s.u t₀ x‖ ^ 5 * ‖w x‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                  Complex.norm_conj]; ring
            _ ≤ (1 / 2) * ‖s.u t₀ x‖ ^ 10 + (1 / 2) * ‖w x‖ ^ 2 := by
                have h := sq_nonneg (‖s.u t₀ x‖ ^ 5 - ‖w x‖)
                have hp : (‖s.u t₀ x‖ ^ 5) ^ 2 = ‖s.u t₀ x‖ ^ 10 := by ring
                nlinarith)
    have hlap_lin_int : ∀ j : Fin 3, Integrable (fun x : R3 =>
        (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re) volume := fun j => by
      have hd2u2 : Integrable (fun x : R3 => ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2) volume := by
        rw [hf0_d2 j]; exact schwartz_integrable_pow (schwartzPdc j (schwartzPdc j f₀)) 2 (by norm_num)
      have hw2 : Integrable (fun x : R3 => ‖w x‖ ^ 2) volume := by
        rw [hw_eq]; exact schwartz_integrable_pow (f₁ - f₀) 2 (by norm_num)
      have hc : Continuous (fun x : R3 => (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re) :=
        Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp
          (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hu0_cd (e3 j)) (e3 j)).continuous).mul
          hw_cd.continuous)
      exact ((hd2u2.const_mul (1 / 2)).add (hw2.const_mul (1 / 2))).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          calc |(starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re|
              ≤ ‖pdc j (pdc j (s.u t₀)) x‖ * ‖w x‖ := by
                calc |(starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re|
                    ≤ ‖starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x‖ := Complex.abs_re_le_norm _
                  _ = ‖pdc j (pdc j (s.u t₀)) x‖ * ‖w x‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ (1 / 2) * ‖pdc j (pdc j (s.u t₀)) x‖ ^ 2 + (1 / 2) * ‖w x‖ ^ 2 := by
                nlinarith [sq_nonneg (‖pdc j (pdc j (s.u t₀)) x‖ - ‖w x‖)])
    have hkin_ibp : ∀ j : Fin 3,
        - ∫ x : R3, (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re =
          ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re := fun j => by
      have hconj_pd : ∀ x : R3,
          pdc j (fun y => starRingEnd ℂ (pdc j (s.u t₀) y)) x =
            starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) := fun x => by
        have h : HasFDerivAt (fun y => starRingEnd ℂ (pdc j (s.u t₀) y))
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (pdc j (s.u t₀)) x)) x :=
          Complex.conjCLE.hasFDerivAt.comp x
            (((contDiff_infty_fderiv_apply hu0_cd (e3 j)).differentiable (by simp) x).hasFDerivAt)
        change fderiv ℝ _ x (e3 j) = _
        rw [h.fderiv]; rfl
      have h1 : Integrable (fun x : R3 => ‖starRingEnd ℂ (pdc j (s.u t₀) x)‖ * ‖pdc j w x‖) volume := by
        have ha : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        have hb : pdc j w = schwartzPdc j (f₁ - f₀) := by ext x; rw [hw_eq]; rfl
        simp_rw [Complex.norm_conj, ha, hb]
        exact schwartz_integrable_mul_norm (schwartzPdc j f₀) (schwartzPdc j (f₁ - f₀))
      have h2 : Integrable (fun x : R3 => ‖pdc j (fun y => starRingEnd ℂ (pdc j (s.u t₀) y)) x‖ * ‖w x‖) volume := by
        simp_rw [hconj_pd, Complex.norm_conj, hf0_d2 j, hw_eq]
        exact schwartz_integrable_mul_norm (schwartzPdc j (schwartzPdc j f₀)) (f₁ - f₀)
      have h3 : Integrable (fun x : R3 => ‖starRingEnd ℂ (pdc j (s.u t₀) x)‖ * ‖w x‖) volume := by
        have ha : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        simp_rw [Complex.norm_conj, ha, hw_eq]
        exact schwartz_integrable_mul_norm (schwartzPdc j f₀) (f₁ - f₀)
      have hconj_cd : ContDiff ℝ 1 (fun y : R3 => starRingEnd ℂ (pdc j (s.u t₀) y)) :=
        (Complex.conjCLE.contDiff.comp (contDiff_infty_fderiv_apply hu0_cd (e3 j))).of_le (by simp)
      have hibp := ibp_decay_complex_re hconj_cd (hw_cd.of_le (by simp)) j h1 h2 h3
      simp_rw [hconj_pd] at hibp
      exact hibp.symm
    have hg_diff_eq :
        (∫ x : R3, (ψ x * s.u t₁ x).re) - (∫ x : R3, (ψ x * s.u t₀ x).re) =
          (∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) +
          ∫ x : R3, ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re := by
      rw [← integral_sub (hg_int t₁ ht₁) (hg_int t₀ (Ioo_subset_Icc_self ht₀))]
      have hpt : (fun x : R3 => (ψ x * s.u t₁ x).re - (ψ x * s.u t₀ x).re) =
          fun x => ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re -
            ∑ j : Fin 3, (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re := by
        ext x
        rw [← Complex.sub_re, ← mul_sub]
        dsimp only [ψ, w]
        rw [sub_mul, Complex.sub_re, map_sum, Finset.sum_mul, Complex.re_sum]
      rw [hpt, integral_sub hpot_lin_int (integrable_finsetSum _ fun j _ => hlap_lin_int j),
        integral_finsetSum _ fun j _ => hlap_lin_int j]
      have hsum_neg : - ∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (pdc j (s.u t₀)) x) * w x).re =
          ∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => hkin_ibp j
      linarith
    -- Kinetic convexity: Re(conj b * (a - b)) ≤ (1/2) |a|^2 - (1/2) |b|^2
    have hkin_conv : (∑ j : Fin 3, ∫ x : R3, (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) ≤
        (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x‖ ^ 2) -
        (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₀) x‖ ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hdu1 : Integrable (fun x : R3 => ‖pdc j (s.u t₁) x‖ ^ 2) volume := by
        have heq : pdc j (s.u t₁) = schwartzPdc j f₁ := by ext x; rw [hf₁]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₁) 2 (by norm_num)
      have hdu0 : Integrable (fun x : R3 => ‖pdc j (s.u t₀) x‖ ^ 2) volume := by
        have heq : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        rw [heq]; exact schwartz_integrable_pow (schwartzPdc j f₀) 2 (by norm_num)
      have hlin : Integrable (fun x : R3 => (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) volume := by
        have ha : pdc j (s.u t₀) = schwartzPdc j f₀ := by ext x; rw [hf₀]; rfl
        have hb : pdc j w = schwartzPdc j (f₁ - f₀) := by ext x; rw [hw_eq]; rfl
        have hc : Continuous (fun x : R3 => (starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re) :=
          Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp
            (contDiff_infty_fderiv_apply hu0_cd (e3 j)).continuous).mul
            (contDiff_infty_fderiv_apply hw_cd (e3 j)).continuous)
        have hdom : Integrable (fun x : R3 => ‖schwartzPdc j f₀ x‖ * ‖schwartzPdc j (f₁ - f₀) x‖) volume :=
          schwartz_integrable_mul_norm (schwartzPdc j f₀) (schwartzPdc j (f₁ - f₀))
        exact hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, ← ha, ← hb]
          calc |(starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x).re|
              ≤ ‖starRingEnd ℂ (pdc j (s.u t₀) x) * pdc j w x‖ := Complex.abs_re_le_norm _
            _ = ‖pdc j (s.u t₀) x‖ * ‖pdc j w x‖ := by rw [norm_mul, Complex.norm_conj])
      rw [← integral_sub hdu1 hdu0, ← integral_const_mul]
      refine integral_mono hlin ((hdu1.sub hdu0).const_mul (1 / 2)) fun x => ?_
      have hpw_pd : pdc j w x = pdc j (s.u t₁) x - pdc j (s.u t₀) x := by
        dsimp only [pdc, w]
        rw [fderiv_fun_sub (hu1_cd.differentiable (by simp) x) (hu0_cd.differentiable (by simp) x)]; rfl
      rw [hpw_pd]
      set a := pdc j (s.u t₁) x
      set b := pdc j (s.u t₀) x
      have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnsq a, hnsq b]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]
    -- Potential convexity: Re(|b|^4 conj b * (a - b)) ≤ (1/6) |a|^6 - (1/6) |b|^6
    have hpot_conv : (∫ x : R3, ((((‖s.u t₀ x‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ (s.u t₀ x)) * w x).re) ≤
        (1 / 6) * (∫ x : R3, ‖s.u t₁ x‖ ^ 6) - (1 / 6) * (∫ x : R3, ‖s.u t₀ x‖ ^ 6) := by
      have hu1_6 : Integrable (fun x : R3 => ‖s.u t₁ x‖ ^ 6) volume := by
        rw [hf₁]; exact schwartz_integrable_pow f₁ 6 (by norm_num)
      have hu0_6 : Integrable (fun x : R3 => ‖s.u t₀ x‖ ^ 6) volume := by
        rw [hf₀]; exact schwartz_integrable_pow f₀ 6 (by norm_num)
      rw [← mul_sub, ← integral_sub hu1_6 hu0_6, ← integral_const_mul]
      refine integral_mono hpot_lin_int ((hu1_6.sub hu0_6).const_mul (1 / 6)) fun x => ?_
      dsimp only [w]
      set a := s.u t₁ x
      set b := s.u t₀ x
      have hre_le : ((((‖b‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ b) * (a - b)).re ≤ ‖b‖ ^ 5 * ‖a‖ - ‖b‖ ^ 6 := by
        have h1 : (((‖b‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ b) * (a - b) =
            ((‖b‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ b * a) - ((‖b‖ ^ 6 : ℝ) : ℂ) := by
          have hbb : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc (((‖b‖ ^ 4 : ℝ) : ℂ) * starRingEnd ℂ b) * (a - b)
              = ((‖b‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ b * a) -
                ((‖b‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ b * b) := by ring
            _ = _ := by rw [hbb]; push_cast; ring
        rw [h1, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
        have hba : (starRingEnd ℂ b * a).re ≤ ‖b‖ * ‖a‖ := by
          calc (starRingEnd ℂ b * a).re ≤ ‖starRingEnd ℂ b * a‖ :=
                (le_abs_self _).trans (Complex.abs_re_le_norm _)
            _ = ‖b‖ * ‖a‖ := by rw [norm_mul, Complex.norm_conj]
        nlinarith [pow_nonneg (norm_nonneg b) 4]
      have hy := young_pow5_mul (norm_nonneg b) (norm_nonneg a)
      linarith
    rw [he_split t₁ ht₁, he_split t₀ (Ioo_subset_Icc_self ht₀), hg_diff_eq]
    linarith

lemma const_of_continuous_and_lower_deriv_zero {l : ℝ} (hl : 0 < l) {E : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Icc (-l) l))
    (hlow : ∀ t₀ ∈ Ioo (-l) l, ∃ g : ℝ → ℝ, HasDerivAt g 0 t₀ ∧
      ∀ t₁ ∈ Icc (-l) l, g t₁ - g t₀ ≤ E t₁ - E t₀) :
    ∀ t ∈ Icc (-l) l, E t = E 0 := by
  -- First prove E a = E b for all -l < a < b < l via one-sided Dini derivatives
  have hle_open : ∀ a b : ℝ, -l < a → a < b → b < l → E a ≤ E b := by
    intro a b ha hab hb
    suffices ∀ ε : ℝ, 0 < ε → E a + ε * a ≤ E b + ε * b by
      by_contra hlt; push Not at hlt
      have hpos : 0 < (E a - E b) / (2 * (b - a)) := div_pos (by linarith) (by linarith)
      have h := this ((E a - E b) / (2 * (b - a))) hpos
      have hmul : (E a - E b) / (2 * (b - a)) * (b - a) = (E a - E b) / 2 := by
        have hne : b - a ≠ 0 := by linarith
        field_simp
      linarith
    intro ε hε
    by_contra hlt; push Not at hlt
    let G : ℝ → ℝ := fun t => E t + ε * t
    have hG_cont : ContinuousOn G (Icc a b) :=
      (hE_cont.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).add
        (continuousOn_const.mul continuousOn_id)
    let S : Set ℝ := {t ∈ Icc a b | G a ≤ G t}
    have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab.le⟩, le_rfl⟩
    have hS_bdd : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
    have hS_closed : IsClosed S := by
      have heq : S = Icc a b ∩ G ⁻¹' Ici (G a) := by ext t; rfl
      rw [heq]
      exact hG_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set tstar : ℝ := sSup S
    have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have htstar_lt_b : tstar < b := by
      rcases eq_or_lt_of_le htstar_mem.1.2 with heq | hlt'
      · have hGa : G a ≤ G b := heq ▸ htstar_mem.2
        dsimp only [G] at hGa; linarith
      · exact hlt'
    have htstar_Ioo : tstar ∈ Ioo (-l) l := ⟨by linarith [htstar_mem.1.1], by linarith⟩
    obtain ⟨g, hg_deriv, hg_le⟩ := hlow tstar htstar_Ioo
    have hslope := hg_deriv.tendsto_slope_zero_right
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, -ε < h⁻¹ * (g (tstar + h) - g tstar) :=
      hslope.eventually (Ioi_mem_nhds (by linarith))
    have hev2 : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 (b - tstar) :=
      Ioo_mem_nhdsGT (by linarith)
    obtain ⟨h, hh1, hh2⟩ := (hev.and hev2).exists
    have ht_mem : tstar + h ∈ Icc a b := ⟨by linarith [htstar_mem.1.1, hh2.1], by linarith [hh2.2]⟩
    have ht_notS : tstar + h ∉ S := fun hmem => by
      have hle : tstar + h ≤ tstar := le_csSup hS_bdd hmem
      linarith [hh2.1]
    have hGt_lt : G (tstar + h) < G a := by
      by_contra hge; push Not at hge; exact ht_notS ⟨ht_mem, hge⟩
    have hGt_lt_star : G (tstar + h) < G tstar := hGt_lt.trans_le htstar_mem.2
    have hE_lt : E (tstar + h) - E tstar < -ε * h := by
      dsimp only [G] at hGt_lt_star; linarith
    have hg_lt : g (tstar + h) - g tstar < -ε * h :=
      (hg_le (tstar + h) ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩).trans_lt hE_lt
    have hmul : h⁻¹ * (g (tstar + h) - g tstar) < -ε := by
      have hpos : 0 < h := hh2.1
      have hinv : h⁻¹ * (-ε * h) = -ε := by field_simp
      rw [← hinv]
      exact mul_lt_mul_of_pos_left hg_lt (inv_pos.mpr hpos)
    linarith
  have hge_open : ∀ a b : ℝ, -l < a → a < b → b < l → E b ≤ E a := by
    intro a b ha hab hb
    suffices ∀ ε : ℝ, 0 < ε → E b - ε * b ≤ E a - ε * a by
      by_contra hlt; push Not at hlt
      have hpos : 0 < (E b - E a) / (2 * (b - a)) := div_pos (by linarith) (by linarith)
      have h := this ((E b - E a) / (2 * (b - a))) hpos
      have hmul : (E b - E a) / (2 * (b - a)) * (b - a) = (E b - E a) / 2 := by
        have hne : b - a ≠ 0 := by linarith
        field_simp
      linarith
    intro ε hε
    by_contra hlt; push Not at hlt
    let H : ℝ → ℝ := fun t => E t - ε * t
    have hH_cont : ContinuousOn H (Icc a b) :=
      (hE_cont.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub
        (continuousOn_const.mul continuousOn_id)
    let T : Set ℝ := {t ∈ Icc a b | H b ≤ H t}
    have hT_ne : T.Nonempty := ⟨b, ⟨hab.le, le_rfl⟩, le_rfl⟩
    have hT_bdd : BddBelow T := ⟨a, fun _ ht => ht.1.1⟩
    have hT_closed : IsClosed T := by
      have heq : T = Icc a b ∩ H ⁻¹' Ici (H b) := by ext t; rfl
      rw [heq]
      exact hH_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set tstar : ℝ := sInf T
    have htstar_mem : tstar ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
    have ha_lt_tstar : a < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1.1 with heq | hlt'
      · have hHb : H b ≤ H a := heq ▸ htstar_mem.2
        dsimp only [H] at hHb; linarith
      · exact hlt'
    have htstar_Ioo : tstar ∈ Ioo (-l) l := ⟨by linarith, by linarith [htstar_mem.1.2]⟩
    obtain ⟨g, hg_deriv, hg_le⟩ := hlow tstar htstar_Ioo
    have hslope := hg_deriv.tendsto_slope_zero_left
    have hev : ∀ᶠ h : ℝ in 𝓝[<] 0, h⁻¹ * (g (tstar + h) - g tstar) < ε :=
      hslope.eventually (Iio_mem_nhds hε)
    have hev2 : ∀ᶠ h : ℝ in 𝓝[<] 0, h ∈ Ioo (a - tstar) 0 :=
      Ioo_mem_nhdsLT (by linarith)
    obtain ⟨h, hh1, hh2⟩ := (hev.and hev2).exists
    have ht_mem : tstar + h ∈ Icc a b := ⟨by linarith [hh2.1], by linarith [htstar_mem.1.2, hh2.2]⟩
    have ht_notT : tstar + h ∉ T := fun hmem => by
      have hge : tstar ≤ tstar + h := csInf_le hT_bdd hmem
      linarith [hh2.2]
    have hHt_lt : H (tstar + h) < H b := by
      by_contra hge; push Not at hge; exact ht_notT ⟨ht_mem, hge⟩
    have hHt_lt_star : H (tstar + h) < H tstar := hHt_lt.trans_le htstar_mem.2
    have hE_lt : E (tstar + h) - E tstar < ε * h := by
      dsimp only [H] at hHt_lt_star; linarith
    have hg_lt : g (tstar + h) - g tstar < ε * h :=
      (hg_le (tstar + h) ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩).trans_lt hE_lt
    have hmul : ε < h⁻¹ * (g (tstar + h) - g tstar) := by
      have hneg : h < 0 := hh2.2
      have hne : h ≠ 0 := hneg.ne
      have hinv : h⁻¹ * (ε * h) = ε := by field_simp
      rw [← hinv]
      exact mul_lt_mul_of_neg_left hg_lt (inv_lt_zero.mpr hneg)
    linarith
  have heq_open : ∀ t ∈ Ioo (-l) l, E t = E 0 := fun t ht => by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact le_antisymm (hle_open t 0 ht.1 hlt hl) (hge_open t 0 ht.1 hlt hl)
    · rfl
    · exact le_antisymm (hge_open 0 t (by linarith) hgt ht.2) (hle_open 0 t (by linarith) hgt ht.2)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with htneg | hgt_neg
  · -- t = -l: extend by continuity from Ioo (-l) l
    rw [← htneg]
    let seq : ℕ → ℝ := fun n => -l + l / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (-l) l := fun n => by
      dsimp only [seq]
      have h1 : 0 < l / ((n : ℝ) + 2) := div_pos hl (by positivity)
      have h2 : l / ((n : ℝ) + 2) < l := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨by linarith, by linarith⟩
    have hseq_lim : Tendsto seq atTop (𝓝[Icc (-l) l] (-l)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => Ioo_subset_Icc_self (hseq_mem n)⟩
      have h0 : Tendsto (fun n : ℕ => l / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add h0
    have hElim : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E (-l))) :=
      (hE_cont (-l) (htneg ▸ ht)).tendsto.comp hseq_lim
    have hEconst : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E 0)) := by
      have h : (fun n : ℕ => E (seq n)) = fun _ => E 0 := funext fun n => heq_open (seq n) (hseq_mem n)
      rw [h]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hElim hEconst
  · rcases eq_or_lt_of_le ht.2 with htl | hlt_pos
    · -- t = l: extend by continuity from Ioo (-l) l
      rw [htl]
      let seq : ℕ → ℝ := fun n => l - l / ((n : ℝ) + 2)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (-l) l := fun n => by
        dsimp only [seq]
        have h1 : 0 < l / ((n : ℝ) + 2) := div_pos hl (by positivity)
        have h2 : l / ((n : ℝ) + 2) < l := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨by linarith, by linarith⟩
      have hseq_lim : Tendsto seq atTop (𝓝[Icc (-l) l] l) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => Ioo_subset_Icc_self (hseq_mem n)⟩
        have h0 : Tendsto (fun n : ℕ => l / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub h0
      have hElim : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E l)) :=
        (hE_cont l (htl ▸ ht)).tendsto.comp hseq_lim
      have hEconst : Tendsto (fun n : ℕ => E (seq n)) atTop (𝓝 (E 0)) := by
        have h : (fun n : ℕ => E (seq n)) = fun _ => E 0 := funext fun n => heq_open (seq n) (hseq_mem n)
        rw [h]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hElim hEconst
    · exact heq_open t ⟨hgt_neg, hlt_pos⟩

lemma energy_conservation {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Icc (-l) l) :
    NLSCritical.energy (s.u t) = NLSCritical.energy (s.u 0) :=
  const_of_continuous_and_lower_deriv_zero hl (continuousOn_energy s)
    (fun _ ht₀ => energy_convexity_tangent hl s ht₀) t ht

end OMA.Energy3D


namespace OMA.ScaleRescale3D

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian FourierTransform Pointwise RealInnerProductSpace

abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)

noncomputable def pdc (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)

lemma finrank_R3 : Module.finrank ℝ R3 = 3 := by
  simp [R3]

lemma laplacian_eq_sum_pdc {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    Δ u x = ∑ j : Fin 3, pdc j (pdc j u) x := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  have hfd_u : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x := hfd_u.differentiable one_ne_zero x
  have h1 : HasFDerivAt (pdc j u)
      ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x hdiff.hasFDerivAt
  exact (congrFun (congrArg DFunLike.coe h1.fderiv) (e3 j)).symm

/- ### Section 6: Fourier Derivative, Plancherel Kinetic Identity & Energy Lower Bound -/

noncomputable def schwartzFourier (ψ : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  FourierTransform.fourier ψ

lemma schwartzFourier_apply (ψ : SchwartzMap R3 ℂ) (ξ : R3) :
    (schwartzFourier ψ : R3 → ℂ) ξ = FourierTransform.fourier (ψ : R3 → ℂ) ξ :=
  congrFun (SchwartzMap.fourier_coe ψ) ξ

noncomputable def schwartzPdc (j : Fin 3) (ψ : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ ψ)

lemma schwartzPdc_apply (j : Fin 3) (ψ : SchwartzMap R3 ℂ) (x : R3) :
    (schwartzPdc j ψ : R3 → ℂ) x = pdc j (ψ : R3 → ℂ) x := rfl

lemma fourier_pdc_schwartz (j : Fin 3) (ψ : SchwartzMap R3 ℂ) (ξ : R3) :
    FourierTransform.fourier (fun x => pdc j (ψ : R3 → ℂ) x) ξ =
      (2 * Real.pi * Complex.I * (ξ j : ℂ)) * FourierTransform.fourier (ψ : R3 → ℂ) ξ := by
  have hline : LineDeriv.lineDerivOp (e3 j) ψ = schwartzPdc j ψ := rfl
  have h := congr_arg (fun f : SchwartzMap R3 ℂ => f ξ) (SchwartzMap.fourier_lineDerivOp_eq ψ (e3 j))
  rw [hline] at h
  have h1 : (schwartzFourier (schwartzPdc j ψ) : R3 → ℂ) ξ =
      FourierTransform.fourier (fun x => pdc j (ψ : R3 → ℂ) x) ξ := by
    rw [schwartzFourier_apply]; rfl
  have h2 : (inner ℝ ξ (e3 j) : ℝ) = ξ j := by
    simp [e3, EuclideanSpace.inner_single_right]
  have htemp : Function.HasTemperateGrowth (fun y : R3 => inner ℝ y (e3 j)) :=
    ((innerSL ℝ).flip (e3 j)).hasTemperateGrowth
  change (schwartzFourier (schwartzPdc j ψ) : R3 → ℂ) ξ = _ at h
  rw [h1] at h
  rw [h]
  simp only [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp,
    SchwartzMap.fourier_coe, h2, Complex.real_smul, smul_eq_mul]
  ring

lemma integral_norm_sq_eq_toLp_norm_sq (ψ : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖(ψ : R3 → ℂ) x‖ ^ 2 = ‖ψ.toLp 2 volume‖ ^ 2 := by
  have hmem : MemLp (ψ : R3 → ℂ) 2 volume := ψ.memLp 2 volume
  have h_ae : (ψ.toLp 2 volume : R3 → ℂ) =ᵐ[volume] (ψ : R3 → ℂ) := hmem.coeFn_toLp
  have hnorm : ‖ψ.toLp 2 volume‖ = (eLpNorm (ψ : R3 → ℂ) 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae h_ae]
  rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hint : Integrable (fun x : R3 => ‖(ψ : R3 → ℂ) x‖ ^ 2) volume := by
    simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hint.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

lemma plancherel_schwartz (ψ : SchwartzMap R3 ℂ) :
    ∫ ξ : R3, ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 = ∫ x : R3, ‖(ψ : R3 → ℂ) x‖ ^ 2 := by
  have hF : (fun ξ => ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) =
      fun ξ => ‖(schwartzFourier ψ : R3 → ℂ) ξ‖ ^ 2 := by
    ext ξ; rw [schwartzFourier_apply]
  rw [hF, integral_norm_sq_eq_toLp_norm_sq (schwartzFourier ψ), integral_norm_sq_eq_toLp_norm_sq ψ]
  unfold schwartzFourier
  rw [← SchwartzMap.toLp_fourier_eq ψ]
  change ‖Lp.fourierTransformₗᵢ R3 ℂ (ψ.toLp 2 volume)‖ ^ 2 = ‖ψ.toLp 2 volume‖ ^ 2
  rw [(Lp.fourierTransformₗᵢ R3 ℂ).norm_map]

lemma integrable_norm_sq_mul_fourier_sq (ψ : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) volume := by
  set Fψ : SchwartzMap R3 ℂ := schwartzFourier ψ
  have h1 : Integrable (fun ξ : R3 => (1 + ‖ξ‖) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) volume := by
    have hpow2 := Fψ.integrable_pow_mul volume 2
    have h2 := Fψ.integrable (μ := volume)
    have hpow1 := Fψ.integrable_pow_mul volume 1
    have hfun : (fun ξ : R3 => (1 + ‖ξ‖) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) =
        fun ξ => ‖(Fψ : R3 → ℂ) ξ‖ + 2 * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖) +
          ‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ := by
      ext ξ; ring
    rw [hfun]
    exact (h2.norm.add (hpow1.const_mul 2)).add hpow2
  obtain ⟨C, hC⟩ := Fψ.decay' 0 0
  have hCnn : 0 ≤ C := by
    have h0 := hC 0
    simp only [pow_zero, one_mul, iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_map,
      Function.comp_apply] at h0
    exact le_trans (norm_nonneg _) h0
  refine (h1.const_mul C).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · have hcont : Continuous (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := by
      simp_rw [← schwartzFourier_apply]
      exact (continuous_norm.pow 2).mul (Fψ.continuous.norm.pow 2)
    exact hcont.aestronglyMeasurable
  · have hFcoe : FourierTransform.fourier (ψ : R3 → ℂ) ξ = (Fψ : R3 → ℂ) ξ :=
      (schwartzFourier_apply ψ ξ).symm
    rw [hFcoe, Real.norm_of_nonneg (by positivity)]
    have hb : ‖(Fψ : R3 → ℂ) ξ‖ ≤ C := by
      have hξ := hC ξ
      simp only [pow_zero, one_mul, iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_map,
        Function.comp_apply] at hξ
      exact hξ
    have hxi : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
    calc ‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2
        = ‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖ := by ring
      _ ≤ (1 + ‖ξ‖) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ * C := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hxi (norm_nonneg _)) hb
            (norm_nonneg _) (by positivity)
      _ = C * ((1 + ‖ξ‖) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by ring

lemma integrable_coord_sq_mul_fourier_sq (j : Fin 3) (ψ : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => (ξ j) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) volume := by
  refine (integrable_norm_sq_mul_fourier_sq ψ).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · simp_rw [← schwartzFourier_apply]
    exact (((EuclideanSpace.proj j).continuous.pow 2).mul ((schwartzFourier ψ).continuous.norm.pow 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hcoord : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hle := Finset.single_le_sum (f := fun i : Fin 3 => ‖ξ i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      simpa [Real.norm_eq_abs, sq_abs] using hle
    exact mul_le_mul_of_nonneg_right hcoord (sq_nonneg _)

lemma plancherel_kinetic_schwartz (ψ : SchwartzMap R3 ℂ) :
    ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 =
      (1 / (4 * Real.pi ^ 2)) * ∑ j : Fin 3, ∫ x : R3, ‖pdc j (ψ : R3 → ℂ) x‖ ^ 2 := by
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖pdc j (ψ : R3 → ℂ) x‖ ^ 2 =
        (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 := by
    intro j
    have hp := plancherel_schwartz (schwartzPdc j ψ)
    have hcoe : (schwartzPdc j ψ : R3 → ℂ) = fun x => pdc j (ψ : R3 → ℂ) x := rfl
    rw [hcoe] at hp
    rw [← hp]
    have hfun : (fun ξ : R3 => ‖FourierTransform.fourier (fun x => pdc j (ψ : R3 → ℂ) x) ξ‖ ^ 2) =
        fun ξ => (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := by
      ext ξ
      rw [fourier_pdc_schwartz j ψ ξ, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * Real.pi * |ξ j|) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2
          = (4 * Real.pi ^ 2) * (|ξ j| ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  have hsum : ∑ j : Fin 3, ∫ x : R3, ‖pdc j (ψ : R3 → ℂ) x‖ ^ 2 =
      (4 * Real.pi ^ 2) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 := by
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [← integral_finset_sum Finset.univ (fun j _ => integrable_coord_sq_mul_fourier_sq j ψ)]
    congr 1; ext ξ
    rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    congr 1; apply Finset.sum_congr rfl; intro j _
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsum]
  have hpi : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp

lemma kinetic_lower_bound_of_energy
    (hSob : ∀ ψ : SchwartzMap R3 ℂ,
      ∫ x : R3, ‖(ψ : R3 → ℂ) x‖ ^ 6 ≤ 4096 * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (ψ : R3 → ℂ) x‖ ^ 2) ^ 3)
    {E : ℝ} (hE : 0 < E) (ψ : SchwartzMap R3 ℂ)
    (hEge : E / 2 ≤ NLSCritical.energy (ψ : R3 → ℂ)) :
    (1 / (4 * Real.pi ^ 2)) * min (E / 2) (1 / 100) ≤
      ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 := by
  rw [plancherel_kinetic_schwartz ψ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set G : ℝ := ∑ j : Fin 3, ∫ x : R3, ‖pdc j (ψ : R3 → ℂ) x‖ ^ 2
  have hGnn : 0 ≤ G := Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _
  have hkin_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j (ψ : R3 → ℂ) x‖ ^ 2) volume := fun j => by
    have hmem := (schwartzPdc j ψ).memLp 2 volume
    simpa [schwartzPdc_apply, Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hpot_int : Integrable (fun x : R3 => ‖(ψ : R3 → ℂ) x‖ ^ 6) volume := by
    have hmem := ψ.memLp 6 volume
    have h := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by simp [Real.rpow_ofNat])
  have hEeq : NLSCritical.energy (ψ : R3 → ℂ) = (1 / 2) * G + (1 / 6) * ∫ x : R3, ‖(ψ : R3 → ℂ) x‖ ^ 6 := by
    unfold NLSCritical.energy
    have h1 : Integrable (fun x : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) x‖ ^ 2) volume :=
      (integrable_finset_sum Finset.univ (fun j _ => hkin_int j)).const_mul _
    have h2 : Integrable (fun x : R3 => (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) x‖ ^ 6) volume :=
      hpot_int.const_mul _
    change ∫ x : R3, ((1 / 2 : ℝ) * ∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) x‖ ^ 2) +
        (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) x‖ ^ 6 = _
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_finset_sum Finset.univ (fun j _ => hkin_int j)]
  have hEub : E / 2 ≤ (1 / 2) * G + (4096 / 6) * G ^ 3 := by
    have hS := hSob ψ
    linarith
  by_contra hlt
  push Not at hlt
  have hG_E : G < E / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hG_100 : G < 1 / 100 := lt_of_lt_of_le hlt (min_le_right _ _)
  have hG2 : G ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
  have hG3 : (4096 / 6) * G ^ 3 ≤ (1 / 2) * G := by nlinarith
  linarith

/- ### Section 7: Smooth Gaussian Median Frequency Scale -/


/- ### Section 7: Pointwise High-Frequency L^4 Lower Bound (`NoUnboundedInvScale.R1.H2`) -/

lemma hasCompactSupport_toSchwartz_ub (g : R3 → ℂ)
    (hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hcs : HasCompactSupport g) :
    ∃ ψ : SchwartzMap R3 ℂ, ∀ x, (ψ : R3 → ℂ) x = g x := by
  have hzero : ∀ (n : ℕ) (x : R3), x ∉ tsupport g → iteratedFDeriv ℝ n g x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx; ext v; simp [iteratedFDeriv_zero_apply, image_eq_zero_of_notMem_tsupport hx]
    | succ k ih =>
      intro x hx
      have hev : iteratedFDeriv ℝ k g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
        exact ih y hy
      have hfd : fderiv ℝ (iteratedFDeriv ℝ k g) x = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq hev]
        exact (hasFDerivAt_const (0 : _) x).fderiv
      ext v; rw [iteratedFDeriv_succ_apply_left, hfd]; simp
  have hdec : ∀ k n : ℕ, ∃ C : ℝ, ∀ x : R3, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
    intro k n
    have hcont : Continuous (fun x : R3 => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖) :=
      (continuous_norm.pow k).mul (hcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨C, hC⟩ := hcs.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport g
    · have h1 := hC x hx
      rw [Real.norm_of_nonneg (by positivity)] at h1
      exact h1.trans (le_max_left _ _)
    · rw [hzero n x hx, norm_zero, mul_zero]; exact le_max_right _ _
  exact ⟨⟨g, hcd, hdec⟩, fun _ => rfl⟩

lemma volume_cube_R3_ub (r : ℝ) (hr : 0 ≤ r) :
    volume {y : R3 | ∀ i : Fin 3, |y i| ≤ r} = ENNReal.ofReal ((2 * r) ^ 3) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hpre : e ⁻¹' (Set.univ.pi (fun _ : Fin 3 => Icc (-r) r)) =
      {y : R3 | ∀ i : Fin 3, |y i| ≤ r} := by
    ext y; simp only [mem_preimage, mem_univ_pi, mem_Icc, mem_setOf_eq, abs_le]; rfl
  rw [← hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) (Set.univ.pi (fun _ : Fin 3 => Icc (-r) r)) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

lemma volume_closedBall_R3_le (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    (volume {y : R3 | ‖y - x‖ ≤ r}).toReal ≤ (2 * r) ^ 3 := by
  have hshift : volume {y : R3 | ‖y - x‖ ≤ r} = volume {z : R3 | ‖z‖ ≤ r} := by
    have hpre : (fun z : R3 => z + x) ⁻¹' {y : R3 | ‖y - x‖ ≤ r} = {z : R3 | ‖z‖ ≤ r} := by
      ext z; simp only [mem_preimage, mem_setOf_eq, add_sub_cancel_right]
    rw [← hpre, measure_preimage_add_right]
  rw [hshift]
  have hsub : {z : R3 | ‖z‖ ≤ r} ⊆ {z : R3 | ∀ i : Fin 3, |z i| ≤ r} := fun z hz i => by
    have hi : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    exact hi.trans hz
  have hle : volume {z : R3 | ‖z‖ ≤ r} ≤ ENNReal.ofReal ((2 * r) ^ 3) :=
    (measure_mono hsub).trans (le_of_eq (volume_cube_R3_ub r hr))
  have hfin : ENNReal.ofReal ((2 * r) ^ 3) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.toReal_mono hfin hle).trans_eq (ENNReal.toReal_ofReal (by positivity))

lemma volume_closedBall_R3_ne_top (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume {y : R3 | ‖y - x‖ ≤ r} ≠ ⊤ := by
  have hshift : volume {y : R3 | ‖y - x‖ ≤ r} = volume {z : R3 | ‖z‖ ≤ r} := by
    have hpre : (fun z : R3 => z + x) ⁻¹' {y : R3 | ‖y - x‖ ≤ r} = {z : R3 | ‖z‖ ≤ r} := by
      ext z; simp only [mem_preimage, mem_setOf_eq, add_sub_cancel_right]
    rw [← hpre, measure_preimage_add_right]
  rw [hshift]
  have hsub : {z : R3 | ‖z‖ ≤ r} ⊆ {z : R3 | ∀ i : Fin 3, |z i| ≤ r} := fun z hz i => by
    have hi : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    exact hi.trans hz
  exact ne_top_of_le_ne_top (by rw [volume_cube_R3_ub r hr]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)

lemma sq_le_of_amgm_ub {v A K : ℝ} (hv : 0 ≤ v) (hA : 0 < A) (hK : 0 ≤ K)
    (h : ∀ c : ℝ, 0 < c → v ≤ A / c + (c / 2) * K) : v ^ 2 ≤ 2 * A * K := by
  by_cases hK0 : K = 0
  · have h0 : v = 0 := by
      by_contra hne
      have hpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hne)
      have hbig := h ((2 * A) / v) (by positivity)
      rw [hK0, mul_zero, add_zero] at hbig
      have hsimp : A / ((2 * A) / v) = v / 2 := by field_simp [hpos.ne', hA.ne']
      linarith
    rw [h0, zero_pow (by norm_num)]; positivity
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    set c := Real.sqrt (2 * A / K)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hc_sq : c ^ 2 = 2 * A / K := Real.sq_sqrt (by positivity)
    have hsq := pow_le_pow_left₀ hv (h c hc_pos) 2
    refine hsq.trans_eq ?_
    have h1 : (A / c + c / 2 * K) ^ 2 = A ^ 2 / c ^ 2 + A * K + c ^ 2 * K ^ 2 / 4 := by
      field_simp [hc_pos.ne']; ring
    rw [h1, hc_sq]; field_simp [hA.ne', hK_pos.ne']; ring

lemma gauss_1d_inv_rpow_integrable :
    Integrable (fun u : ℝ => Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ))) volume ∧
    ∫ u : ℝ, Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ)) ≤ 8 := by
  let g : ℝ → ℝ := fun u => Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ))
  have hg_nn : ∀ u : ℝ, 0 ≤ g u := fun u => by dsimp only [g]; positivity
  have hg_meas : AEStronglyMeasurable g volume := by
    have hm1 : Measurable (fun u : ℝ => Real.exp (-(2 * u ^ 2))) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)).neg).measurable
    have hm2 : Measurable (fun u : ℝ => |u| ^ (-(2 / 3 : ℝ))) :=
      continuous_abs.measurable.pow_const _
    exact (hm1.mul hm2).aestronglyMeasurable
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u => by dsimp only [g]; simp [abs_neg]
  have hint_01 : IntegrableOn (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) (Ioc 0 1) volume := by
    have hi : IntervalIntegrable (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact hi.1
  have hval_01 : ∫ u in Ioc (0 : ℝ) 1, u ^ (-(2 / 3 : ℝ)) = 3 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 / 3)))]
    norm_num
  have hint_1inf : IntegrableOn (fun u : ℝ => u ^ (-(2 : ℝ))) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hval_1inf : ∫ u in Ioi (1 : ℝ), u ^ (-(2 : ℝ)) = 1 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  have hg_01 : IntegrableOn g (Ioc 0 1) volume ∧ ∫ u in Ioc (0 : ℝ) 1, g u ≤ 3 := by
    have hdom : ∀ u ∈ Ioc (0 : ℝ) 1, g u ≤ u ^ (-(2 / 3 : ℝ)) := fun u hu => by
      have hu_pos : 0 < u := hu.1
      dsimp only [g]
      rw [abs_of_pos hu_pos]
      have hexp : Real.exp (-(2 * u ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
      calc Real.exp (-(2 * u ^ 2)) * u ^ (-(2 / 3 : ℝ)) ≤ 1 * u ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hu_pos.le _)
        _ = u ^ (-(2 / 3 : ℝ)) := one_mul _
    have hint : IntegrableOn g (Ioc 0 1) volume :=
      hint_01.mono' hg_meas.restrict ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun u hu => by rw [Real.norm_of_nonneg (hg_nn u)]; exact hdom u hu))
    exact ⟨hint, (setIntegral_mono_on hint hint_01 measurableSet_Ioc hdom).trans_eq hval_01⟩
  have hg_1inf : IntegrableOn g (Ioi 1) volume ∧ ∫ u in Ioi (1 : ℝ), g u ≤ 1 := by
    have hdom : ∀ u ∈ Ioi (1 : ℝ), g u ≤ u ^ (-(2 : ℝ)) := fun u hu => by
      have hu_pos : 0 < u := by linarith [mem_Ioi.mp hu]
      have hu1 : 1 ≤ u := le_of_lt (mem_Ioi.mp hu)
      dsimp only [g]
      rw [abs_of_pos hu_pos]
      have hpow1 : u ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
      have hexp : Real.exp (-(2 * u ^ 2)) ≤ u ^ (-(2 : ℝ)) := by
        rw [Real.exp_neg, Real.rpow_neg hu_pos.le, Real.rpow_two]
        have h1 : u ^ 2 ≤ Real.exp (2 * u ^ 2) := by
          have := Real.add_one_le_exp (2 * u ^ 2); nlinarith [sq_nonneg u]
        exact inv_anti₀ (by positivity) h1
      calc Real.exp (-(2 * u ^ 2)) * u ^ (-(2 / 3 : ℝ)) ≤ Real.exp (-(2 * u ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = Real.exp (-(2 * u ^ 2)) := mul_one _
        _ ≤ u ^ (-(2 : ℝ)) := hexp
    have hint : IntegrableOn g (Ioi 1) volume :=
      hint_1inf.mono' hg_meas.restrict ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun u hu => by rw [Real.norm_of_nonneg (hg_nn u)]; exact hdom u hu))
    exact ⟨hint, (setIntegral_mono_on hint hint_1inf measurableSet_Ioi hdom).trans_eq hval_1inf⟩
  have hIoi_eq : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := Ioc_disjoint_Ioi_same
  have hg_pos : IntegrableOn g (Ioi 0) volume ∧ ∫ u in Ioi (0 : ℝ), g u ≤ 4 := by
    rw [hIoi_eq]
    refine ⟨hg_01.1.union hg_1inf.1, ?_⟩
    rw [setIntegral_union hdisj measurableSet_Ioi hg_01.1 hg_1inf.1]
    linarith [hg_01.2, hg_1inf.2]
  have hg_neg : IntegrableOn g (Iio 0) volume ∧ ∫ u in Iio (0 : ℝ), g u = ∫ u in Ioi (0 : ℝ), g u := by
    have hneg_set : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext u; change 0 < -u ↔ u < 0; constructor <;> intro h <;> linarith
    have hint : IntegrableOn g (Iio 0) volume := by
      have h1 := hg_pos.1.comp_neg
      have hcomp : (fun u : ℝ => g (-u)) = g := funext hg_even
      rwa [hcomp, hneg_set] at h1
    have heq : ∫ u in Iio (0 : ℝ), g u = ∫ u in Ioi (0 : ℝ), g u := by
      have h1 := integral_comp_neg_Ioi (f := g) (c := (0 : ℝ))
      simp only [neg_zero, hg_even] at h1
      rw [integral_Iic_eq_integral_Iio] at h1
      exact h1.symm
    exact ⟨hint, heq⟩
  have hsplit : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
    ext u; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff, ne_iff_lt_or_gt]
  have hae_compl : (({0} : Set ℝ)ᶜ : Set ℝ) =ᵐ[volume] univ :=
    ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
  have hint_all : Integrable g volume := by
    have h1 : IntegrableOn g (({0} : Set ℝ)ᶜ) volume := by
      rw [← hsplit]; exact hg_neg.1.union hg_pos.1
    exact integrableOn_univ.mp (h1.congr_set_ae hae_compl.symm)
  refine ⟨hint_all, ?_⟩
  have hcompl_eq : ∫ u : ℝ, g u = ∫ u in ({0} : Set ℝ)ᶜ, g u :=
    setIntegral_univ.symm.trans (setIntegral_congr_set hae_compl).symm
  have hdisj2 : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun u hu1 hu2 => by linarith [mem_Iio.mp hu1, mem_Ioi.mp hu2]
  rw [hcompl_eq, ← hsplit, setIntegral_union hdisj2 measurableSet_Ioi hg_neg.1 hg_pos.1, hg_neg.2]
  linarith [hg_pos.2]

lemma gauss_3d_inv_norm_sq_bound {M : ℝ} (hM : 0 < M) :
    Integrable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹) volume ∧
    ∫ ξ : R3, Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹ ≤ 172 * M := by
  let g1 : ℝ → ℝ := fun u => Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ))
  let h1 : ℝ → ℝ := fun t => Real.exp (-(2 * t ^ 2 / M ^ 2)) * |t| ^ (-(2 / 3 : ℝ))
  obtain ⟨hg1_int, hg1_le⟩ := gauss_1d_inv_rpow_integrable
  have hh1_eq : ∀ t : ℝ, h1 t = M ^ (-(2 / 3 : ℝ)) * g1 (M⁻¹ * t) := fun t => by
    dsimp only [h1, g1]
    have hsq : 2 * (M⁻¹ * t) ^ 2 = 2 * t ^ 2 / M ^ 2 := by field_simp [hM.ne']
    have habs : |M⁻¹ * t| ^ (-(2 / 3 : ℝ)) = M ^ (2 / 3 : ℝ) * |t| ^ (-(2 / 3 : ℝ)) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM), Real.mul_rpow (inv_pos.mpr hM).le (abs_nonneg t),
        Real.inv_rpow hM.le, ← Real.rpow_neg hM.le, neg_neg]
    rw [hsq, habs]
    have hmul : M ^ (-(2 / 3 : ℝ)) * M ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero]
    calc Real.exp (-(2 * t ^ 2 / M ^ 2)) * |t| ^ (-(2 / 3 : ℝ))
        = (M ^ (-(2 / 3 : ℝ)) * M ^ (2 / 3 : ℝ)) * (Real.exp (-(2 * t ^ 2 / M ^ 2)) * |t| ^ (-(2 / 3 : ℝ))) := by
            rw [hmul, one_mul]
      _ = M ^ (-(2 / 3 : ℝ)) * (Real.exp (-(2 * t ^ 2 / M ^ 2)) * (M ^ (2 / 3 : ℝ) * |t| ^ (-(2 / 3 : ℝ)))) := by ring
  have hh1_int : Integrable h1 volume := by
    have hcomp : Integrable (fun t : ℝ => g1 (M⁻¹ * t)) volume :=
      hg1_int.comp_mul_left' (inv_ne_zero hM.ne')
    exact (hcomp.const_mul (M ^ (-(2 / 3 : ℝ)))).congr (Eventually.of_forall fun t => (hh1_eq t).symm)
  have hh1_val : ∫ t : ℝ, h1 t ≤ 8 * M ^ (1 / 3 : ℝ) := by
    have hfun : h1 = fun t => M ^ (-(2 / 3 : ℝ)) * g1 (M⁻¹ • t) := by
      ext t; rw [hh1_eq t, smul_eq_mul]
    rw [hfun, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ)) (f := g1) M⁻¹ (hR := by positivity),
      Module.finrank_self, pow_one, inv_inv, smul_eq_mul]
    have hMpow : M ^ (-(2 / 3 : ℝ)) * M = M ^ (1 / 3 : ℝ) := by
      calc M ^ (-(2 / 3 : ℝ)) * M = M ^ (-(2 / 3 : ℝ)) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = M ^ (-(2 / 3 : ℝ) + 1) := (Real.rpow_add hM _ _).symm
        _ = M ^ (1 / 3 : ℝ) := by norm_num
    calc M ^ (-(2 / 3 : ℝ)) * (M * ∫ u : ℝ, g1 u)
        = M ^ (1 / 3 : ℝ) * ∫ u : ℝ, g1 u := by rw [← mul_assoc, hMpow]
      _ ≤ M ^ (1 / 3 : ℝ) * 8 := mul_le_mul_of_nonneg_left hg1_le (by positivity)
      _ = 8 * M ^ (1 / 3 : ℝ) := by ring
  have hh1_nn : ∀ t : ℝ, 0 ≤ h1 t := fun t => by dsimp only [h1]; positivity
  have hr3_eval : ∀ ξ : R3, OMA.Energy3D.r3EquivProd ξ = (ξ 0, (ξ 1, ξ 2)) := fun ξ => by
    have h := OMA.Energy3D.mkR3_coord (ξ 0) (ξ 1) (ξ 2)
    have hξ : OMA.Energy3D.mkR3 (ξ 0) (ξ 1) (ξ 2) = ξ := by
      ext i; fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    rw [← hξ]; dsimp only [OMA.Energy3D.mkR3]; exact OMA.Energy3D.r3EquivProd.apply_symm_apply _
  let H3 : R3 → ℝ := fun ξ => (1 / 3 : ℝ) * (h1 (ξ 0) * h1 (ξ 1) * h1 (ξ 2))
  let Fprod : ℝ × (ℝ × ℝ) → ℝ := fun p => (1 / 3 : ℝ) * (h1 p.1 * (h1 p.2.1 * h1 p.2.2))
  have hH3_eq_comp : H3 = Fprod ∘ OMA.Energy3D.r3EquivProd := by
    ext ξ; dsimp only [H3, Fprod, Function.comp_apply]; rw [hr3_eval ξ]; ring
  have hH3_prod : Integrable Fprod ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    (hh1_int.mul_prod (hh1_int.mul_prod hh1_int)).const_mul _
  have hH3_int : Integrable H3 volume := by
    rw [hH3_eq_comp]
    exact (OMA.Energy3D.r3EquivProd_mp.integrable_comp_emb OMA.Energy3D.r3EquivProd.measurableEmbedding).mpr hH3_prod
  have hH3_val : ∫ ξ : R3, H3 ξ ≤ 172 * M := by
    have heq : ∫ ξ : R3, H3 ξ =
        ∫ p : ℝ × (ℝ × ℝ), Fprod p ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) := by
      rw [hH3_eq_comp]
      exact OMA.Energy3D.r3EquivProd_mp.integral_comp OMA.Energy3D.r3EquivProd.measurableEmbedding Fprod
    rw [heq]
    dsimp only [Fprod]
    rw [integral_const_mul, integral_prod_mul (f := h1) (g := fun q : ℝ × ℝ => h1 q.1 * h1 q.2),
      integral_prod_mul (f := h1) (g := h1)]
    have hnn : 0 ≤ ∫ t : ℝ, h1 t := integral_nonneg hh1_nn
    have hcube : (∫ t : ℝ, h1 t) * ((∫ t : ℝ, h1 t) * ∫ t : ℝ, h1 t) ≤ (8 * M ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [show (∫ t : ℝ, h1 t) * ((∫ t : ℝ, h1 t) * ∫ t : ℝ, h1 t) = (∫ t : ℝ, h1 t) ^ 3 by ring]
      exact pow_le_pow_left₀ hnn hh1_val 3
    have hM3 : (8 * M ^ (1 / 3 : ℝ)) ^ 3 = 512 * M := by
      rw [mul_pow, ← Real.rpow_natCast (M ^ (1 / 3 : ℝ)), ← Real.rpow_mul hM.le]
      norm_num
    linarith
  have hae_nz : ∀ᵐ ξ : R3 ∂volume, ξ 0 ≠ 0 ∧ ξ 1 ≠ 0 ∧ ξ 2 ≠ 0 := by
    have hplane : ∀ j : Fin 3, volume {ξ : R3 | ξ j = 0} = 0 := fun j => by
      have hpre : OMA.Energy3D.r3EquivProd ⁻¹'
          (match j with
            | ⟨0, _⟩ => ({0} : Set ℝ) ×ˢ (univ ×ˢ univ)
            | ⟨1, _⟩ => univ ×ˢ (({0} : Set ℝ) ×ˢ univ)
            | ⟨2, _⟩ => univ ×ˢ (univ ×ˢ ({0} : Set ℝ))) = {ξ : R3 | ξ j = 0} := by
        fin_cases j <;> (ext ξ; simp only [mem_preimage, hr3_eval, mem_prod, mem_singleton_iff, mem_univ,
          mem_setOf_eq, and_true, true_and]; rfl)
      rw [← hpre]
      fin_cases j
      · rw [OMA.Energy3D.r3EquivProd_mp.measure_preimage
          ((measurableSet_singleton 0).prod (MeasurableSet.univ.prod MeasurableSet.univ)).nullMeasurableSet]
        simp [Measure.prod_prod]
      · rw [OMA.Energy3D.r3EquivProd_mp.measure_preimage
          (MeasurableSet.univ.prod ((measurableSet_singleton 0).prod MeasurableSet.univ)).nullMeasurableSet]
        simp [Measure.prod_prod]
      · rw [OMA.Energy3D.r3EquivProd_mp.measure_preimage
          (MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_singleton 0))).nullMeasurableSet]
        simp [Measure.prod_prod]
    have h0 : ∀ᵐ ξ : R3 ∂volume, ξ 0 ≠ 0 := by
      rw [ae_iff]; simpa only [Classical.not_not] using hplane 0
    have h1 : ∀ᵐ ξ : R3 ∂volume, ξ 1 ≠ 0 := by
      rw [ae_iff]; simpa only [Classical.not_not] using hplane 1
    have h2 : ∀ᵐ ξ : R3 ∂volume, ξ 2 ≠ 0 := by
      rw [ae_iff]; simpa only [Classical.not_not] using hplane 2
    filter_upwards [h0, h1, h2] with ξ hξ0 hξ1 hξ2 using ⟨hξ0, hξ1, hξ2⟩
  have hdom_ae : ∀ᵐ ξ : R3 ∂volume, Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹ ≤ H3 ξ := by
    filter_upwards [hae_nz] with ξ ⟨h0, h1, h2⟩
    have hnorm_eq : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have ha : 0 < |ξ 0| := abs_pos.mpr h0
    have hb : 0 < |ξ 1| := abs_pos.mpr h1
    have hc : 0 < |ξ 2| := abs_pos.mpr h2
    set A : ℝ := |ξ 0| ^ (2 / 3 : ℝ)
    set B : ℝ := |ξ 1| ^ (2 / 3 : ℝ)
    set C : ℝ := |ξ 2| ^ (2 / 3 : ℝ)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos ha _
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hb _
    have hC_pos : 0 < C := Real.rpow_pos_of_pos hc _
    have hA3 : A ^ 3 = (ξ 0) ^ 2 := by
      dsimp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
    have hB3 : B ^ 3 = (ξ 1) ^ 2 := by
      dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
    have hC3 : C ^ 3 = (ξ 2) ^ 2 := by
      dsimp only [C]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
    have hamgm : 3 * (A * B * C) ≤ ‖ξ‖ ^ 2 := by
      rw [hnorm_eq, ← hA3, ← hB3, ← hC3]
      nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A),
        mul_nonneg (by linarith : 0 ≤ A + B + C) (by positivity : 0 ≤ (A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2)]
    have hinv : (‖ξ‖ ^ 2)⁻¹ ≤ (1 / 3 : ℝ) * (|ξ 0| ^ (-(2 / 3 : ℝ)) * |ξ 1| ^ (-(2 / 3 : ℝ)) * |ξ 2| ^ (-(2 / 3 : ℝ))) := by
      have h1 : (‖ξ‖ ^ 2)⁻¹ ≤ (3 * (A * B * C))⁻¹ := inv_anti₀ (by positivity) hamgm
      refine h1.trans_eq ?_
      rw [mul_inv, mul_inv, mul_inv, one_div]
      dsimp only [A, B, C]
      rw [← Real.rpow_neg ha.le, ← Real.rpow_neg hb.le, ← Real.rpow_neg hc.le]
    have hexp : Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) =
        Real.exp (-(2 * (ξ 0) ^ 2 / M ^ 2)) * Real.exp (-(2 * (ξ 1) ^ 2 / M ^ 2)) *
          Real.exp (-(2 * (ξ 2) ^ 2 / M ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, hnorm_eq]; congr 1; ring
    dsimp only [H3, h1]
    rw [hexp]
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity :
      0 ≤ Real.exp (-(2 * (ξ 0) ^ 2 / M ^ 2)) * Real.exp (-(2 * (ξ 1) ^ 2 / M ^ 2)) *
        Real.exp (-(2 * (ξ 2) ^ 2 / M ^ 2)))
    linarith
  have hmeas : AEStronglyMeasurable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹) volume := by
    have hm1 : Measurable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2))) :=
      (Real.continuous_exp.comp (((continuous_const.mul (continuous_norm.pow 2)).div_const _).neg)).measurable
    have hm2 : Measurable (fun ξ : R3 => (‖ξ‖ ^ 2)⁻¹) := (continuous_norm.pow 2).measurable.inv
    exact (hm1.mul hm2).aestronglyMeasurable
  have hint : Integrable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹) volume :=
    hH3_int.mono' hmeas (by
      filter_upwards [hdom_ae] with ξ hξ
      rw [Real.norm_of_nonneg (by positivity)]; exact hξ)
  exact ⟨hint, (integral_mono_ae hint hH3_int hdom_ae).trans hH3_val⟩

lemma gauss_low_Linf_sq (ψ : SchwartzMap R3 ℂ) {M : ℝ} (hM : 0 < M) (y : R3) :
    ‖FourierTransform.fourierInv (fun ξ : R3 =>
      ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 2 ≤
    172 * M * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 := by
  obtain ⟨hG_int, hG_le⟩ := gauss_3d_inv_norm_sq_bound hM
  have hK_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) volume :=
    integrable_norm_sq_mul_fourier_sq ψ
  have hK_nn : 0 ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 :=
    integral_nonneg fun _ => by positivity
  have hF_int : Integrable (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖) volume := by
    refine (schwartzFourier ψ).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have hcont : Continuous (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖(schwartzFourier ψ : R3 → ℂ) ξ‖) :=
        (Real.continuous_exp.comp (((continuous_norm.pow 2).div_const _).neg)).mul (schwartzFourier ψ).continuous.norm
      have heq : (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖) =
          fun ξ => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖(schwartzFourier ψ : R3 → ℂ) ξ‖ := by
        ext ξ; rw [schwartzFourier_apply]
      rw [heq]; exact hcont.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), schwartzFourier_apply]
      have hexp : Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖(schwartzFourier ψ : R3 → ℂ) ξ‖
          ≤ 1 * ‖(schwartzFourier ψ : R3 → ℂ) ξ‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ = ‖(schwartzFourier ψ : R3 → ℂ) ξ‖ := one_mul _
  have hv_le : ‖FourierTransform.fourierInv (fun ξ : R3 =>
      ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ≤
      ∫ ξ : R3, Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ := by
    rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_mul, Real.fourierChar_apply,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hzero_ae : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    have hset : {ξ : R3 | ¬ ξ ≠ 0} = {(0 : R3)} := by ext ξ; simp
    rw [hset]; exact measure_singleton 0
  have hamgm : ∀ c : ℝ, 0 < c →
      ‖FourierTransform.fourierInv (fun ξ : R3 =>
        ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ≤
      (86 * M) / c + (c / 2) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 := fun c hc => by
    refine hv_le.trans ?_
    have hpt : ∀ᵐ ξ : R3 ∂volume, Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ≤
        (1 / (2 * c)) * (Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹) +
        (c / 2) * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := by
      filter_upwards [hzero_ae] with ξ hξ
      have hn_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hsq : Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ^ 2 = Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      set a := Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) / ‖ξ‖
      set b := ‖ξ‖ * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖
      have hab : a * b = Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ := by
        dsimp only [a, b]; field_simp [hn_pos.ne']
      have ha2 : a ^ 2 = Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹ := by
        dsimp only [a]; rw [div_pow, hsq, div_eq_mul_inv]
      have hb2 : b ^ 2 = ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 := by
        dsimp only [b]; ring
      rw [← hab, ← ha2, ← hb2]
      have hquad : 0 ≤ (a / Real.sqrt c - Real.sqrt c * b) ^ 2 := sq_nonneg _
      have hcsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      have h1 : (a / Real.sqrt c - Real.sqrt c * b) ^ 2 = 2 * (1 / (2 * c) * a ^ 2) - 2 * (a * b) + c * b ^ 2 := by
        have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
        field_simp [hsc, hc.ne']; rw [hcsq]; ring
      linarith
    have hint_rhs : Integrable (fun ξ : R3 =>
        (1 / (2 * c)) * (Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹) +
        (c / 2) * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2)) volume :=
      (hG_int.const_mul (1 / (2 * c))).add (hK_int.const_mul (c / 2))
    have hmono := integral_mono_ae hF_int hint_rhs hpt
    rw [integral_add (hG_int.const_mul _) (hK_int.const_mul _), integral_const_mul, integral_const_mul] at hmono
    have h1 : (1 / (2 * c)) * ∫ ξ : R3, Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹ ≤ (86 * M) / c := by
      have hm := mul_le_mul_of_nonneg_left hG_le (by positivity : 0 ≤ 1 / (2 * c))
      refine hm.trans_eq ?_; ring
    linarith
  have hfinal := sq_le_of_amgm_ub (norm_nonneg _) (by positivity : 0 < 86 * M) hK_nn hamgm
  linarith

lemma phi_eq_sub_low (ψ : SchwartzMap R3 ℂ) {M : ℝ} (hM : 0 < M) (y : R3) :
    FourierTransform.fourierInv (fun ξ : R3 =>
      ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y =
    (ψ : R3 → ℂ) y - FourierTransform.fourierInv (fun ξ : R3 =>
      ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y := by
  have hint1 : Integrable (fun ξ : R3 => Real.fourierChar (inner ℝ ξ y) • FourierTransform.fourier (ψ : R3 → ℂ) ξ) volume := by
    refine (schwartzFourier ψ).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have heq : (fun ξ : R3 => Real.fourierChar (inner ℝ ξ y) • FourierTransform.fourier (ψ : R3 → ℂ) ξ) =
          fun ξ => Real.fourierChar (inner ℝ ξ y) • (schwartzFourier ψ : R3 → ℂ) ξ := by
        ext ξ; rw [schwartzFourier_apply]
      rw [heq]
      exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (schwartzFourier ψ).continuous).aestronglyMeasurable
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I,
        one_mul, schwartzFourier_apply]
  have hint2 : Integrable (fun ξ : R3 => Real.fourierChar (inner ℝ ξ y) •
      (((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ)) volume := by
    refine (schwartzFourier ψ).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have heq : (fun ξ : R3 => Real.fourierChar (inner ℝ ξ y) •
            (((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ)) =
          fun ξ => Real.fourierChar (inner ℝ ξ y) •
            (((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * (schwartzFourier ψ : R3 → ℂ) ξ) := by
        ext ξ; rw [schwartzFourier_apply]
      rw [heq]
      exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (((continuous_norm.pow 2).div_const _).neg))).mul (schwartzFourier ψ).continuous)).aestronglyMeasurable
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_mul, Real.fourierChar_apply,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), schwartzFourier_apply]
      have hexp : Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖(schwartzFourier ψ : R3 → ℂ) ξ‖
          ≤ 1 * ‖(schwartzFourier ψ : R3 → ℂ) ξ‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ = ‖(schwartzFourier ψ : R3 → ℂ) ξ‖ := one_mul _
  have hinv_self : FourierTransform.fourierInv (FourierTransform.fourier (ψ : R3 → ℂ)) y = (ψ : R3 → ℂ) y := by
    have hF : FourierTransform.fourier (ψ : R3 → ℂ) = (schwartzFourier ψ : R3 → ℂ) := funext (schwartzFourier_apply ψ)
    rw [hF, ← congrFun (SchwartzMap.fourierInv_coe (schwartzFourier ψ)) y]
    exact congrFun (congrArg DFunLike.coe (FourierPair.fourierInv_fourier_eq ψ)) y
  rw [← hinv_self, Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_sub hint1 hint2]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, smul_sub]

lemma gaussian_hasTemperateGrowth_ub {M : ℝ} (hM : 0 < M) :
    Function.HasTemperateGrowth (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) := by
  let c : ℝ := (M ^ 2)⁻¹
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let g : ℝ → ℝ := fun u => Real.exp (-(c * u))
  have hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
  have hiter : ∀ (n : ℕ) (u : ℝ), iteratedDeriv n g u = (-c) ^ n * Real.exp (-(c * u)) := by
    intro n
    induction n with
    | zero => intro u; simp [g]
    | succ k ih =>
      intro u
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv k g = fun v => (-c) ^ k * Real.exp (-(c * v)) := funext ih
      rw [hfun]
      have hd : HasDerivAt (fun v : ℝ => (-c) ^ k * Real.exp (-(c * v))) ((-c) ^ (k + 1) * Real.exp (-(c * u))) u := by
        have h1 : HasDerivAt (fun v : ℝ => -(c * v)) (-c) u := by
          have h := (hasDerivAt_id' u).const_mul (-c)
          rw [mul_one] at h
          simpa only [neg_mul] using h
        have h2 := (Real.hasDerivAt_exp (-(c * u))).comp u h1
        have h3 := h2.const_mul ((-c) ^ k)
        have hval : (-c) ^ (k + 1) * Real.exp (-(c * u)) = (-c) ^ k * (Real.exp (-(c * u)) * -c) := by ring
        rw [hval]; exact h3
      exact hd.deriv
  have hcomp : Function.HasTemperateGrowth (g ∘ fun ξ : R3 => ‖ξ‖ ^ 2) := by
    refine Function.HasTemperateGrowth.comp' (t := Set.Ici (0 : ℝ))
      (fun u hu => by rcases hu with ⟨ξ, rfl⟩; exact show 0 ≤ ‖ξ‖ ^ 2 from sq_nonneg _)
      (uniqueDiffOn_Ici 0) hg_cd.contDiffOn (fun N => ?_) (Function.hasTemperateGrowth_norm_sq R3)
    refine ⟨0, (max 1 c) ^ N, by positivity, fun n hn u hu => ?_⟩
    have hu_nn : 0 ≤ u := hu
    have heq_w : iteratedFDerivWithin ℝ n g (Ici 0) u = iteratedFDeriv ℝ n g u :=
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici 0)
        (hg_cd.contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))) hu
    rw [heq_w, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter n u, Real.norm_eq_abs, abs_mul,
      abs_pow, abs_neg, abs_of_pos hc_pos, abs_of_pos (Real.exp_pos _), pow_zero, mul_one]
    have hexp : Real.exp (-(c * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpow : c ^ n ≤ (max 1 c) ^ N :=
      (pow_le_pow_left₀ hc_pos.le (le_max_right 1 c) n).trans (pow_le_pow_right₀ (le_max_left 1 c) hn)
    calc c ^ n * Real.exp (-(c * u)) ≤ c ^ n * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = c ^ n := mul_one _
      _ ≤ (max 1 c) ^ N := hpow
  have hfun_eq : (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) = (g ∘ fun ξ : R3 => ‖ξ‖ ^ 2) := by
    ext ξ; dsimp only [g, c, Function.comp_apply]; congr 1; ring
  rwa [hfun_eq]

lemma phi_schwartz_exists (ψ : SchwartzMap R3 ℂ) {M : ℝ} (hM : 0 < M) :
    ∃ φ : SchwartzMap R3 ℂ,
      (∀ y : R3, (φ : R3 → ℂ) y = FourierTransform.fourierInv (fun ξ : R3 =>
        ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y) ∧
      (∀ ξ : R3, FourierTransform.fourier (φ : R3 → ℂ) ξ =
        ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) := by
  have hmul_temp : Function.HasTemperateGrowth (fun ξ : R3 => (1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ)) :=
    (Function.HasTemperateGrowth.const (1 : ℝ)).sub (gaussian_hasTemperateGrowth_ub hM)
  let g_hat : SchwartzMap R3 ℂ := SchwartzMap.smulLeftCLM ℂ (fun ξ : R3 => (1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ))
    (schwartzFourier ψ)
  let φ : SchwartzMap R3 ℂ := FourierTransform.fourierInv g_hat
  have hg_hat : ∀ ξ : R3, (g_hat : R3 → ℂ) ξ =
      ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ := fun ξ => by
    dsimp only [g_hat]
    rw [SchwartzMap.smulLeftCLM_apply_apply hmul_temp, Complex.real_smul, schwartzFourier_apply]
  refine ⟨φ, fun y => ?_, fun ξ => ?_⟩
  · dsimp only [φ]
    rw [congrFun (SchwartzMap.fourierInv_coe g_hat) y]
    exact congrFun (congrArg FourierTransform.fourierInv (funext hg_hat)) y
  · rw [← congrFun (SchwartzMap.fourier_coe φ) ξ]
    dsimp only [φ]
    rw [FourierInvPair.fourier_fourierInv_eq g_hat, hg_hat ξ]

lemma phi_L2_and_H1_bounds (ψ : SchwartzMap R3 ℂ) {M : ℝ} (hM : 0 < M) :
    ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ : R3 =>
      ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 2 ≤
      M⁻¹ ^ 2 * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 ∧
    (∃ φ : SchwartzMap R3 ℂ,
      (∀ y : R3, (φ : R3 → ℂ) y = FourierTransform.fourierInv (fun ξ : R3 =>
        ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y) ∧
      ∑ j : Fin 3, ∫ y : R3, ‖pdc j (φ : R3 → ℂ) y‖ ^ 2 ≤
        ∑ j : Fin 3, ∫ y : R3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) := by
  obtain ⟨φ, hφ_y, hφ_F⟩ := phi_schwartz_exists ψ hM
  have h1m_le_1 : ∀ ξ : R3, 0 ≤ 1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ∧ 1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ≤ 1 := fun ξ => by
    have hpos : 0 < Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) := Real.exp_pos _
    have hle1 : Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact ⟨by linarith, by linarith⟩
  have h1m_le_sq : ∀ ξ : R3, (1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 ≤ M⁻¹ ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
    have hlin : 1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ≤ ‖ξ‖ ^ 2 / M ^ 2 := by
      have h := Real.add_one_le_exp (-(‖ξ‖ ^ 2 / M ^ 2))
      linarith
    have hnn := (h1m_le_1 ξ).1
    have hle1 := (h1m_le_1 ξ).2
    calc (1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2
        ≤ (1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) * 1 := by nlinarith
      _ = 1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) := mul_one _
      _ ≤ ‖ξ‖ ^ 2 / M ^ 2 := hlin
      _ = M⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by rw [div_eq_mul_inv, inv_pow]; ring
  constructor
  · have heq : (fun y : R3 => ‖FourierTransform.fourierInv (fun ξ : R3 =>
        ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 2) =
        fun y => ‖(φ : R3 → ℂ) y‖ ^ 2 := by ext y; rw [hφ_y y]
    rw [heq, ← plancherel_schwartz φ]
    have hint_l : Integrable (fun ξ : R3 => ‖FourierTransform.fourier (φ : R3 → ℂ) ξ‖ ^ 2) volume := by
      have hF : (fun ξ : R3 => ‖FourierTransform.fourier (φ : R3 → ℂ) ξ‖ ^ 2) =
          fun ξ => ‖(schwartzFourier φ : R3 → ℂ) ξ‖ ^ 2 := by ext ξ; rw [schwartzFourier_apply]
      rw [hF]; simpa [Real.rpow_two] using ((schwartzFourier φ).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
    have hint_r : Integrable (fun ξ : R3 => M⁻¹ ^ 2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2)) volume :=
      (integrable_norm_sq_mul_fourier_sq ψ).const_mul _
    rw [← integral_const_mul]
    refine integral_mono hint_l hint_r fun ξ => ?_
    rw [hφ_F ξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h1m_le_1 ξ).1]
    have hm := mul_le_mul_of_nonneg_right (h1m_le_sq ξ) (sq_nonneg ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖)
    linarith
  · refine ⟨φ, hφ_y, ?_⟩
    have hK_le : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) ξ‖ ^ 2 ≤
        ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 := by
      refine integral_mono (integrable_norm_sq_mul_fourier_sq φ) (integrable_norm_sq_mul_fourier_sq ψ) fun ξ => ?_
      rw [hφ_F ξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h1m_le_1 ξ).1]
      have hsq1 : (1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 ≤ 1 := by nlinarith [(h1m_le_1 ξ).1, (h1m_le_1 ξ).2]
      calc ‖ξ‖ ^ 2 * ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2)
          ≤ ‖ξ‖ ^ 2 * (1 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)) (sq_nonneg _)
        _ = ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 := by rw [one_mul]
    have hp1 := plancherel_kinetic_schwartz φ
    have hp2 := plancherel_kinetic_schwartz ψ
    have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hK_le hpi.le
    rw [hp1, hp2] at hm
    field_simp [hpi.ne'] at hm
    exact hm

lemma continuousOn_phi_L4 {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {M : ℝ} (hM : 0 < M)
    (hSob : ∀ ψ : SchwartzMap R3 ℂ,
      ∫ x : R3, ‖(ψ : R3 → ℂ) x‖ ^ 6 ≤ 4096 * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (ψ : R3 → ℂ) x‖ ^ 2) ^ 3) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, ‖FourierTransform.fourierInv (fun ξ : R3 =>
      ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (s.u t) ξ) x‖ ^ 4) (Icc (-l) l) := by
  let Phi : (R3 → ℂ) → R3 → ℂ := fun g => FourierTransform.fourierInv (fun ξ : R3 =>
    ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier g ξ)
  obtain ⟨v, hv⟩ := s.C0H1
  have hG_cont : ContinuousOn (fun t : ℝ => ∑ j : Fin 3, ∫ x : R3, ‖OMA.Energy3D.pdc j (s.u t) x‖ ^ 2) (Icc (-l) l) :=
    continuousOn_finset_sum Finset.univ fun j _ => OMA.Energy3D.continuousOn_kinetic_coord s j
  obtain ⟨B_G, hB_G⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
  set BG : ℝ := max B_G 1
  have hBG_pos : 0 < BG := by dsimp only [BG]; positivity
  have hG_le : ∀ t ∈ Icc (-l) l, ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x‖ ^ 2 ≤ BG := fun t ht => by
    have h1 := hB_G t ht
    have hnn : 0 ≤ ∑ j : Fin 3, ∫ x : R3, ‖OMA.Energy3D.pdc j (s.u t) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    rw [Real.norm_of_nonneg hnn] at h1
    exact h1.trans (le_max_left _ _)
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set L6B : ℝ := 4096 * BG ^ 3
  have hL6B_pos : 0 < L6B := by dsimp only [L6B]; positivity
  set α : ℝ := ε / (32 * L6B)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set η_grad : ℝ := Real.sqrt (ε * α * M ^ 2 / 16)
  have hη_pos : 0 < η_grad := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀)) (η_grad / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
  obtain ⟨ψ₁, hψ₁⟩ := s.schwartz t ht
  obtain ⟨ψ₀, hψ₀⟩ := s.schwartz t₀ ht₀
  obtain ⟨φ₁, hφ₁_y, hφ₁_H1⟩ := (phi_L2_and_H1_bounds ψ₁ hM).2
  obtain ⟨φ₀, hφ₀_y, hφ₀_H1⟩ := (phi_L2_and_H1_bounds ψ₀ hM).2
  have hL4_1 : (fun x : R3 => ‖Phi (s.u t) x‖ ^ 4) = fun x => ‖(φ₁ : R3 → ℂ) x‖ ^ 4 := by
    ext x; dsimp only [Phi]; rw [hψ₁, ← hφ₁_y x]
  have hL4_0 : (fun x : R3 => ‖Phi (s.u t₀) x‖ ^ 4) = fun x => ‖(φ₀ : R3 → ℂ) x‖ ^ 4 := by
    ext x; dsimp only [Phi]; rw [hψ₀, ← hφ₀_y x]
  have hint4 : ∀ φ : SchwartzMap R3 ℂ, Integrable (fun x : R3 => ‖(φ : R3 → ℂ) x‖ ^ 4) volume := fun φ => by
    have h := (φ.memLp 4 volume).integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by simp [Real.rpow_ofNat])
  have hint6 : ∀ φ : SchwartzMap R3 ℂ, Integrable (fun x : R3 => ‖(φ : R3 → ℂ) x‖ ^ 6) volume := fun φ => by
    have h := (φ.memLp 6 volume).integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by simp [Real.rpow_ofNat])
  have hint2 : Integrable (fun x : R3 => ‖(φ₁ : R3 → ℂ) x - (φ₀ : R3 → ℂ) x‖ ^ 2) volume := by
    have h := ((φ₁ - φ₀).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
    exact h.congr (Eventually.of_forall fun x => by simp [Real.rpow_two])
  have hdiff_y : ∀ x : R3, (φ₁ : R3 → ℂ) x - (φ₀ : R3 → ℂ) x = Phi ((ψ₁ - ψ₀ : SchwartzMap R3 ℂ) : R3 → ℂ) x := fun x => by
    rw [hφ₁_y x, hφ₀_y x]; dsimp only [Phi]
    have hF_sub : ∀ ξ : R3, FourierTransform.fourier (((ψ₁ - ψ₀ : SchwartzMap R3 ℂ) : R3 → ℂ)) ξ =
        FourierTransform.fourier (ψ₁ : R3 → ℂ) ξ - FourierTransform.fourier (ψ₀ : R3 → ℂ) ξ := fun ξ => by
      rw [← congrFun (SchwartzMap.fourier_coe (ψ₁ - ψ₀)) ξ, ← congrFun (SchwartzMap.fourier_coe ψ₁) ξ,
        ← congrFun (SchwartzMap.fourier_coe ψ₀) ξ]
      have hlin := map_sub (SchwartzMap.fourierTransformCLM ℝ : SchwartzMap R3 ℂ →L[ℝ] SchwartzMap R3 ℂ) ψ₁ ψ₀
      exact congrFun (congrArg DFunLike.coe hlin) ξ
    have hint_s : ∀ ψ : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 => Real.fourierChar (inner ℝ ξ x) •
        (((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ)) volume := fun ψ => by
      refine (schwartzFourier ψ).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · have heq : (fun ξ : R3 => Real.fourierChar (inner ℝ ξ x) •
              (((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ)) =
            fun ξ => Real.fourierChar (inner ℝ ξ x) •
              (((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * (schwartzFourier ψ : R3 → ℂ) ξ) := by
          ext ξ; rw [schwartzFourier_apply]
        rw [heq]
        exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
          ((Complex.continuous_ofReal.comp (continuous_const.sub (Real.continuous_exp.comp
            (((continuous_norm.pow 2).div_const _).neg)))).mul (schwartzFourier ψ).continuous)).aestronglyMeasurable
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_mul, Real.fourierChar_apply,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, schwartzFourier_apply]
        have hle1 : |1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))| ≤ 1 := by
          have hp := Real.exp_pos (-(‖ξ‖ ^ 2 / M ^ 2))
          have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ ‖ξ‖ ^ 2 / M ^ 2))
          rw [abs_of_nonneg (by linarith)]; linarith
        calc |1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))| * ‖(schwartzFourier ψ : R3 → ℂ) ξ‖
            ≤ 1 * ‖(schwartzFourier ψ : R3 → ℂ) ξ‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
          _ = ‖(schwartzFourier ψ : R3 → ℂ) ξ‖ := one_mul _
    rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_sub (hint_s ψ₁) (hint_s ψ₀)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [hF_sub ξ, mul_sub, smul_sub]
  have hL2_diff : ∫ x : R3, ‖(φ₁ : R3 → ℂ) x - (φ₀ : R3 → ℂ) x‖ ^ 2 ≤
      M⁻¹ ^ 2 * (1 / (4 * Real.pi ^ 2)) * ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 := by
    have h1 := (phi_L2_and_H1_bounds (ψ₁ - ψ₀) hM).1
    have heq : (fun x : R3 => ‖(φ₁ : R3 → ℂ) x - (φ₀ : R3 → ℂ) x‖ ^ 2) =
        fun x => ‖Phi ((ψ₁ - ψ₀ : SchwartzMap R3 ℂ) : R3 → ℂ) x‖ ^ 2 := by ext x; rw [hdiff_y x]
    rw [heq]
    refine h1.trans_eq ?_
    rw [plancherel_kinetic_schwartz (ψ₁ - ψ₀), ← mul_assoc]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hpd : pdc j (((ψ₁ - ψ₀ : SchwartzMap R3 ℂ) : R3 → ℂ)) x = pdc j (s.u t) x - pdc j (s.u t₀) x := by
      have hfun : (((ψ₁ - ψ₀ : SchwartzMap R3 ℂ) : R3 → ℂ)) = (ψ₁ : R3 → ℂ) - (ψ₀ : R3 → ℂ) := rfl
      rw [hψ₁, hψ₀]; dsimp only [pdc]
      rw [hfun, fderiv_sub ψ₁.differentiableAt ψ₀.differentiableAt]; rfl
    dsimp only; rw [hpd]
  have hgrad_small : ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 < η_grad ^ 2 := by
    have hd_lt : ‖v t - v t₀‖ < η_grad / 3 := by simpa only [dist_eq_norm] using hδ hdist
    have hterm : ∀ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 ≤ (η_grad / 3) ^ 2 := fun j => by
      have h1 : ∫ x : R3, ‖OMA.Energy3D.pdc j (s.u t) x - OMA.Energy3D.pdc j (s.u t₀) x‖ ^ 2 ≤ ‖v t - v t₀‖ ^ 2 :=
        OMA.Energy3D.c0h1_grad_L2_le s hv ht ht₀ j
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hd_lt.le 2)
    have hsum : ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 ≤ 3 * (η_grad / 3) ^ 2 := by
      rw [Fin.sum_univ_three]; linarith [hterm 0, hterm 1, hterm 2]
    nlinarith [hη_pos]
  have hL6_1 : ∫ x : R3, ‖(φ₁ : R3 → ℂ) x‖ ^ 6 ≤ L6B := by
    refine (hSob φ₁).trans ?_
    dsimp only [L6B]
    have hG1 : ∑ j : Fin 3, ∫ x : R3, ‖pdc j (φ₁ : R3 → ℂ) x‖ ^ 2 ≤ BG := by
      refine hφ₁_H1.trans ?_; rw [← hψ₁]; exact hG_le t ht
    have hnn : 0 ≤ ∑ j : Fin 3, ∫ x : R3, ‖pdc j (φ₁ : R3 → ℂ) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hG1 3) (by norm_num)
  have hL6_0 : ∫ x : R3, ‖(φ₀ : R3 → ℂ) x‖ ^ 6 ≤ L6B := by
    refine (hSob φ₀).trans ?_
    dsimp only [L6B]
    have hG0 : ∑ j : Fin 3, ∫ x : R3, ‖pdc j (φ₀ : R3 → ℂ) x‖ ^ 2 ≤ BG := by
      refine hφ₀_H1.trans ?_; rw [← hψ₀]; exact hG_le t₀ ht₀
    have hnn : 0 ≤ ∑ j : Fin 3, ∫ x : R3, ‖pdc j (φ₀ : R3 → ℂ) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hG0 3) (by norm_num)
  have hpt : ∀ x : R3, |‖(φ₁ : R3 → ℂ) x‖ ^ 4 - ‖(φ₀ : R3 → ℂ) x‖ ^ 4| ≤
      (4 * α⁻¹) * ‖(φ₁ : R3 → ℂ) x - (φ₀ : R3 → ℂ) x‖ ^ 2 +
      (4 * α) * (‖(φ₁ : R3 → ℂ) x‖ ^ 6 + ‖(φ₀ : R3 → ℂ) x‖ ^ 6) := fun x => by
    set u := ‖(φ₁ : R3 → ℂ) x‖
    set w0 := ‖(φ₀ : R3 → ℂ) x‖
    set d := ‖(φ₁ : R3 → ℂ) x - (φ₀ : R3 → ℂ) x‖
    have hu : 0 ≤ u := norm_nonneg _
    have hw0 : 0 ≤ w0 := norm_nonneg _
    have hd : |u - w0| ≤ d := abs_norm_sub_norm_le _ _
    have hdiff4 : |u ^ 4 - w0 ^ 4| ≤ 4 * d * (u ^ 3 + w0 ^ 3) := by
      have hfac : u ^ 4 - w0 ^ 4 = (u - w0) * (u ^ 3 + u ^ 2 * w0 + u * w0 ^ 2 + w0 ^ 3) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 3 + u ^ 2 * w0 + u * w0 ^ 2 + w0 ^ 3)]
      have hsum : u ^ 3 + u ^ 2 * w0 + u * w0 ^ 2 + w0 ^ 3 ≤ 4 * (u ^ 3 + w0 ^ 3) := by
        nlinarith [mul_nonneg (add_nonneg hu hw0) (sq_nonneg (u - w0))]
      calc |u - w0| * (u ^ 3 + u ^ 2 * w0 + u * w0 ^ 2 + w0 ^ 3)
          ≤ d * (4 * (u ^ 3 + w0 ^ 3)) := mul_le_mul hd hsum (by positivity) (norm_nonneg _)
        _ = 4 * d * (u ^ 3 + w0 ^ 3) := by ring
    have hquad1 : d * u ^ 3 ≤ (1 / 2) * α⁻¹ * d ^ 2 + (1 / 2) * α * u ^ 6 := by
      have h := sq_nonneg (d / Real.sqrt α - Real.sqrt α * u ^ 3)
      have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
      have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα_pos).ne'
      have hexp : (d / Real.sqrt α - Real.sqrt α * u ^ 3) ^ 2 = α⁻¹ * d ^ 2 - 2 * (d * u ^ 3) + α * u ^ 6 := by
        field_simp [hne, hα_pos.ne']; rw [hsq]; ring
      linarith
    have hquad2 : d * w0 ^ 3 ≤ (1 / 2) * α⁻¹ * d ^ 2 + (1 / 2) * α * w0 ^ 6 := by
      have h := sq_nonneg (d / Real.sqrt α - Real.sqrt α * w0 ^ 3)
      have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
      have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα_pos).ne'
      have hexp : (d / Real.sqrt α - Real.sqrt α * w0 ^ 3) ^ 2 = α⁻¹ * d ^ 2 - 2 * (d * w0 ^ 3) + α * w0 ^ 6 := by
        field_simp [hne, hα_pos.ne']; rw [hsq]; ring
      linarith
    have hmul4 : 4 * d * (u ^ 3 + w0 ^ 3) = 4 * (d * u ^ 3) + 4 * (d * w0 ^ 3) := by ring
    have hnn_u6 : 0 ≤ α * (u ^ 6 + w0 ^ 6) := by positivity
    linarith only [hdiff4, hmul4, hquad1, hquad2, hnn_u6]
  rw [Real.dist_eq]
  change |(∫ x : R3, ‖Phi (s.u t) x‖ ^ 4) - (∫ x : R3, ‖Phi (s.u t₀) x‖ ^ 4)| < ε
  rw [hL4_1, hL4_0, ← integral_sub (hint4 φ₁) (hint4 φ₀)]
  have habs_le : |∫ x : R3, (‖(φ₁ : R3 → ℂ) x‖ ^ 4 - ‖(φ₀ : R3 → ℂ) x‖ ^ 4)| ≤
      (4 * α⁻¹) * (∫ x : R3, ‖(φ₁ : R3 → ℂ) x - (φ₀ : R3 → ℂ) x‖ ^ 2) +
      (4 * α) * ((∫ x : R3, ‖(φ₁ : R3 → ℂ) x‖ ^ 6) + (∫ x : R3, ‖(φ₀ : R3 → ℂ) x‖ ^ 6)) := by
    have h1 : |∫ x : R3, (‖(φ₁ : R3 → ℂ) x‖ ^ 4 - ‖(φ₀ : R3 → ℂ) x‖ ^ 4)| ≤
        ∫ x : R3, |‖(φ₁ : R3 → ℂ) x‖ ^ 4 - ‖(φ₀ : R3 → ℂ) x‖ ^ 4| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x : R3 => ‖(φ₁ : R3 → ℂ) x‖ ^ 4 - ‖(φ₀ : R3 → ℂ) x‖ ^ 4)
    have hint_l : Integrable (fun x : R3 => |‖(φ₁ : R3 → ℂ) x‖ ^ 4 - ‖(φ₀ : R3 → ℂ) x‖ ^ 4|) volume :=
      ((hint4 φ₁).sub (hint4 φ₀)).abs
    have hint_r : Integrable (fun x : R3 =>
        (4 * α⁻¹) * ‖(φ₁ : R3 → ℂ) x - (φ₀ : R3 → ℂ) x‖ ^ 2 +
        (4 * α) * (‖(φ₁ : R3 → ℂ) x‖ ^ 6 + ‖(φ₀ : R3 → ℂ) x‖ ^ 6)) volume :=
      (hint2.const_mul (4 * α⁻¹)).add (((hint6 φ₁).add (hint6 φ₀)).const_mul (4 * α))
    have h2 := integral_mono hint_l hint_r hpt
    have hint_s6 : Integrable (fun x : R3 => ‖(φ₁ : R3 → ℂ) x‖ ^ 6 + ‖(φ₀ : R3 → ℂ) x‖ ^ 6) volume :=
      (hint6 φ₁).add (hint6 φ₀)
    rw [integral_add (hint2.const_mul _) (hint_s6.const_mul _),
      integral_const_mul, integral_const_mul, integral_add (hint6 φ₁) (hint6 φ₀)] at h2
    exact h1.trans h2
  have hterm1 : (4 * α⁻¹) * (∫ x : R3, ‖(φ₁ : R3 → ℂ) x - (φ₀ : R3 → ℂ) x‖ ^ 2) < ε / 4 := by
    have hpi : (1 / (4 * Real.pi ^ 2) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have hL2' : ∫ x : R3, ‖(φ₁ : R3 → ℂ) x - (φ₀ : R3 → ℂ) x‖ ^ 2 < M⁻¹ ^ 2 * η_grad ^ 2 := by
      have hnn : 0 ≤ ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have h1 : M⁻¹ ^ 2 * (1 / (4 * Real.pi ^ 2)) * ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 ≤
          M⁻¹ ^ 2 * ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t) x - pdc j (s.u t₀) x‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by positivity : 0 ≤ M⁻¹ ^ 2)) hnn
        linarith
      exact hL2_diff.trans_lt (h1.trans_lt (mul_lt_mul_of_pos_left hgrad_small (by positivity)))
    have hη_sq : η_grad ^ 2 = ε * α * M ^ 2 / 16 := Real.sq_sqrt (by positivity)
    have hval : (4 * α⁻¹) * (M⁻¹ ^ 2 * η_grad ^ 2) = ε / 4 := by
      rw [hη_sq]; field_simp [hα_pos.ne', hM.ne']; ring
    have hlt := mul_lt_mul_of_pos_left hL2' (by positivity : 0 < 4 * α⁻¹)
    linarith
  have hterm2 : (4 * α) * ((∫ x : R3, ‖(φ₁ : R3 → ℂ) x‖ ^ 6) + (∫ x : R3, ‖(φ₀ : R3 → ℂ) x‖ ^ 6)) ≤ ε / 4 := by
    have h1 : (4 * α) * ((∫ x : R3, ‖(φ₁ : R3 → ℂ) x‖ ^ 6) + (∫ x : R3, ‖(φ₀ : R3 → ℂ) x‖ ^ 6)) ≤
        (4 * α) * (2 * L6B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (4 * α) * (2 * L6B) = ε / 4 := by dsimp only [α]; field_simp [hL6B_pos.ne']; ring
    linarith
  linarith

lemma cutoff_kinetic_remainder_le
    (bump : ContDiffBump (0 : R3)) (hbrIn : bump.rIn = 1) (hbrOut : bump.rOut = 2)
    {C_b c_kin α R₁ Nt : ℝ} (hCb_ge1 : 1 ≤ C_b)
    (hCb : ∀ (j : Fin 3) (z : R3), |fderiv ℝ bump z (e3 j)| ≤ C_b)
    (hckin_pos : 0 < c_kin) (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hα_le_c : α ≤ c_kin / (256 * C_b ^ 2))
    (hR₁_ge1 : 1 ≤ R₁) (hNt_pos : 0 < Nt)
    (ψ : SchwartzMap R3 ℂ) (x : R3)
    (hphys : ∫ y in {y : R3 | R₁ / Nt ≤ ‖y - x‖},
      ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (ψ : R3 → ℂ) y (e3 j)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6) ≤ α ^ 3) :
    ∃ w : SchwartzMap R3 ℂ,
      (∀ y : R3, ‖(w : R3 → ℂ) y‖ ≤ ‖(ψ : R3 → ℂ) y‖) ∧
      (∀ y : R3, 2 * R₁ / Nt ≤ ‖y - x‖ → (w : R3 → ℂ) y = 0) ∧
      ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (((ψ - w : SchwartzMap R3 ℂ) : R3 → ℂ)) ξ‖ ^ 2 ≤ c_kin / 16 := by
  have hR₁_pos : 0 < R₁ := by linarith
  set η₁ : ℝ := α ^ 3
  have hη1_le : η₁ ≤ c_kin / 256 := by
    have hCb_sq : 1 ≤ C_b ^ 2 := by nlinarith
    have h1 : α ^ 3 ≤ α := by nlinarith [sq_nonneg α]
    have h2 : α ≤ c_kin / 256 := by
      have : c_kin / (256 * C_b ^ 2) ≤ c_kin / 256 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact hα_le_c.trans this
    dsimp only [η₁]; linarith
  let L : R3 →L[ℝ] R3 := (Nt / R₁) • ContinuousLinearMap.id ℝ R3
  let χ : R3 → ℝ := fun y => bump (L (y - x))
  have hχ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ :=
    bump.contDiff.comp (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hχ_01 : ∀ y : R3, 0 ≤ χ y ∧ χ y ≤ 1 := fun y => ⟨bump.nonneg, bump.le_one⟩
  have hχ_one : ∀ y : R3, ‖y - x‖ ≤ R₁ / Nt → χ y = 1 := fun y hy => by
    dsimp only [χ, L]; apply bump.one_of_mem_closedBall
    rw [hbrIn, mem_closedBall_zero_iff, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : Nt / R₁ * (R₁ / Nt) = 1 := by field_simp [hR₁_pos.ne', hNt_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ Nt / R₁)]
  have hχ_zero : ∀ y : R3, 2 * R₁ / Nt ≤ ‖y - x‖ → χ y = 0 := fun y hy => by
    dsimp only [χ, L]; apply bump.zero_of_le_dist
    rw [hbrOut, dist_zero_right, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : Nt / R₁ * (2 * R₁ / Nt) = 2 := by field_simp [hR₁_pos.ne', hNt_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ Nt / R₁)]
  have hχ_cs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (2 * R₁ / Nt)) fun y hy => by
      rw [Metric.mem_closedBall, dist_eq_norm]; by_contra hgt; push Not at hgt
      exact hy (hχ_zero y hgt.le)
  have hcd_bump : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bump := bump.contDiff
  have hχ_pd : ∀ (j : Fin 3) (y : R3), |fderiv ℝ χ y (e3 j)| ≤ C_b * (Nt / R₁) := fun j y => by
    have haff : HasFDerivAt (fun z : R3 => L (z - x)) L y := by
      have h1 : (fun z : R3 => L (z - x)) = fun z => L z + (-L x) := by ext z; simp [sub_eq_add_neg]
      rw [h1]; exact L.hasFDerivAt.add_const _
    have hcomp : HasFDerivAt χ ((fderiv ℝ bump (L (y - x))).comp L) y :=
      (hcd_bump.differentiable (by simp) _).hasFDerivAt.comp y haff
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change |fderiv ℝ bump (L (y - x)) ((Nt / R₁) • e3 j)| ≤ _
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
    have h1 := hCb j (L (y - x))
    have hpos : 0 ≤ Nt / R₁ := by positivity
    nlinarith only [h1, hpos]
  have hχ_pd_in : ∀ (j : Fin 3) (y : R3), ‖y - x‖ < R₁ / Nt → fderiv ℝ χ y (e3 j) = 0 := fun j y hy => by
    have hev : χ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hy] with z hz
      exact hχ_one z (le_of_lt hz)
    rw [Filter.EventuallyEq.fderiv_eq hev, (hasFDerivAt_const (1 : ℝ) y).fderiv]; rfl
  have hχ_pd_out : ∀ (j : Fin 3) (y : R3), 2 * R₁ / Nt < ‖y - x‖ → fderiv ℝ χ y (e3 j) = 0 := fun j y hy => by
    have hev : χ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hy] with z hz
      exact hχ_zero z (le_of_lt hz)
    rw [Filter.EventuallyEq.fderiv_eq hev, (hasFDerivAt_const (0 : ℝ) y).fderiv]; rfl
  have hw_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : R3 => (χ y : ℂ) * (ψ : R3 → ℂ) y) :=
    (Complex.ofRealCLM.contDiff.comp hχ_cd).mul ψ.smooth'
  have hw_cs : HasCompactSupport (fun y : R3 => (χ y : ℂ) * (ψ : R3 → ℂ) y) :=
    (hχ_cs.comp_left Complex.ofReal_zero).mul_right
  obtain ⟨w, hw_eq⟩ := hasCompactSupport_toSchwartz_ub _ hw_cd hw_cs
  refine ⟨w, fun y => ?_, fun y hy => ?_, ?_⟩
  · rw [hw_eq y, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_01 y).1]
    calc χ y * ‖(ψ : R3 → ℂ) y‖ ≤ 1 * ‖(ψ : R3 → ℂ) y‖ := mul_le_mul_of_nonneg_right (hχ_01 y).2 (norm_nonneg _)
      _ = ‖(ψ : R3 → ℂ) y‖ := one_mul _
  · rw [hw_eq y, hχ_zero y hy, Complex.ofReal_zero, zero_mul]
  let r : SchwartzMap R3 ℂ := ψ - w
  have hr_eq : ∀ y : R3, (r : R3 → ℂ) y = ((1 - χ y : ℝ) : ℂ) * (ψ : R3 → ℂ) y := fun y => by
    change (ψ : R3 → ℂ) y - (w : R3 → ℂ) y = _
    rw [hw_eq y, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hr_pd : ∀ (j : Fin 3) (y : R3), pdc j (r : R3 → ℂ) y =
      ((-fderiv ℝ χ y (e3 j) : ℝ) : ℂ) * (ψ : R3 → ℂ) y + ((1 - χ y : ℝ) : ℂ) * pdc j (ψ : R3 → ℂ) y := fun j y => by
    have hfun : (r : R3 → ℂ) = fun z => ((1 - χ z : ℝ) : ℂ) * (ψ : R3 → ℂ) z := funext hr_eq
    rw [hfun]
    have hsub_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : R3 => 1 - χ z) := contDiff_const.sub hχ_cd
    have h1 := OMA.Energy3D.pdc_ofReal_mul j (hsub_cd.differentiable (by simp) y) ψ.differentiableAt
    have hpd_sub : OMA.Energy3D.pd j (fun z => 1 - χ z) y = -fderiv ℝ χ y (e3 j) := by
      dsimp only [OMA.Energy3D.pd]
      have hf : HasFDerivAt (fun z => (1 : ℝ) - χ z) ((0 : R3 →L[ℝ] ℝ) - fderiv ℝ χ y) y :=
        (hasFDerivAt_const (1 : ℝ) y).sub (hχ_cd.differentiable (by simp) y).hasFDerivAt
      rw [hf.fderiv]; simp; rfl
    rw [hpd_sub] at h1; exact h1
  let S_out : Set R3 := {y : R3 | R₁ / Nt ≤ ‖y - x‖}
  let B : Set R3 := {y : R3 | ‖y - x‖ ≤ 2 * R₁ / Nt}
  let Ann : Set R3 := S_out ∩ B
  have hSout_meas : MeasurableSet S_out :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  have hB_meas : MeasurableSet B :=
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hAnn_meas : MeasurableSet Ann := hSout_meas.inter hB_meas
  have hB_fin : volume B ≠ ⊤ := volume_closedBall_R3_ne_top x (by positivity)
  have hAnn_fin : volume Ann ≠ ⊤ := ne_top_of_le_ne_top hB_fin (measure_mono inter_subset_right)
  have hB_vol : (volume B).toReal ≤ 64 * (R₁ / Nt) ^ 3 := by
    have h1 := volume_closedBall_R3_le x (r := 2 * R₁ / Nt) (by positivity)
    have h2 : (2 * (2 * R₁ / Nt)) ^ 3 = 64 * (R₁ / Nt) ^ 3 := by ring
    linarith
  have hAnn_vol : (volume Ann).toReal ≤ 64 * (R₁ / Nt) ^ 3 :=
    (ENNReal.toReal_mono hB_fin (measure_mono inter_subset_right)).trans hB_vol
  have hpsi6_int : Integrable (fun y : R3 => ‖(ψ : R3 → ℂ) y‖ ^ 6) volume :=
    ((ψ.memLp 6 volume).integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun _ => by simp [Real.rpow_ofNat])
  have hpd_int : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) volume := fun j => by
    simpa [schwartzPdc_apply, Real.rpow_two] using ((schwartzPdc j ψ).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
  have hE_int : Integrable (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) +
      (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6) volume :=
    ((integrable_finset_sum Finset.univ fun j _ => hpd_int j).const_mul _).add (hpsi6_int.const_mul _)
  have hphys' : ∫ y in S_out, ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) +
      (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6) ≤ η₁ := hphys
  have hpsi6_out : ∫ y in S_out, ‖(ψ : R3 → ℂ) y‖ ^ 6 ≤ 6 * η₁ := by
    have h1 : ∫ y in S_out, (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6 ≤
        ∫ y in S_out, ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) + (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6) :=
      setIntegral_mono_on (hpsi6_int.const_mul _).integrableOn hE_int.integrableOn hSout_meas
        fun y _ => by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * ∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 by positivity]
    rw [integral_const_mul] at h1; linarith only [h1, hphys']
  have hgrad_out : ∑ j : Fin 3, ∫ y in S_out, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 ≤ 2 * η₁ := by
    have h1 : ∫ y in S_out, (1 / 2 : ℝ) * (∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) ≤
        ∫ y in S_out, ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) + (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6) :=
      setIntegral_mono_on ((integrable_finset_sum Finset.univ fun j _ => hpd_int j).const_mul _).integrableOn
        hE_int.integrableOn hSout_meas fun y _ => by linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6 by positivity]
    rw [integral_const_mul, integral_finset_sum Finset.univ fun j _ => (hpd_int j).integrableOn] at h1
    linarith only [h1, hphys']
  have hann_L2 : ∀ j : Fin 3, ∫ y : R3, |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2 ≤ 45 * C_b ^ 2 * α := fun j => by
    have hint_lhs : Integrable (fun y : R3 => |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2) volume := by
      have hcont : Continuous (fun y : R3 => |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2) :=
        (((hχ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).abs.pow 2).mul (ψ.continuous.norm.pow 2)
      have hcs : HasCompactSupport (fun y : R3 => |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2) :=
        (((OMA.Energy3D.hasCompactSupport_fderiv_apply hχ_cs (e3 j)).comp_left abs_zero).comp_left (zero_pow (by norm_num))).mul_right
      exact hcont.integrable_of_hasCompactSupport hcs
    have hsupp : ∀ y : R3, y ∉ Ann → |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2 = 0 := fun y hy => by
      simp only [Ann, S_out, B, mem_inter_iff, mem_setOf_eq, not_and_or, not_le] at hy
      rcases hy with h1 | h2
      · rw [hχ_pd_in j y h1, abs_zero, zero_pow (by norm_num), zero_mul]
      · rw [hχ_pd_out j y h2, abs_zero, zero_pow (by norm_num), zero_mul]
    have heq_ann : ∫ y : R3, |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2 =
        ∫ y in Ann, |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2 := by
      rw [← integral_indicator hAnn_meas]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Ann
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]; exact hsupp y hy
    rw [heq_ann]
    have hint_const : IntegrableOn (fun _ : R3 => C_b ^ 2 * ((2 * α / 3) * (Nt / R₁) ^ 3)) Ann volume :=
      integrableOn_const (hs := hAnn_fin)
    have hint_rhs : IntegrableOn (fun y : R3 =>
        C_b ^ 2 * ((1 / (3 * α ^ 2)) * ‖(ψ : R3 → ℂ) y‖ ^ 6) +
        C_b ^ 2 * ((2 * α / 3) * (Nt / R₁) ^ 3)) Ann volume :=
      ((hpsi6_int.const_mul _).const_mul _).integrableOn.add hint_const
    have hpt_ann : ∀ y ∈ Ann, |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2 ≤
        C_b ^ 2 * ((1 / (3 * α ^ 2)) * ‖(ψ : R3 → ℂ) y‖ ^ 6) +
        C_b ^ 2 * ((2 * α / 3) * (Nt / R₁) ^ 3) := fun y _ => by
      have hgrad : |fderiv ℝ χ y (e3 j)| ^ 2 ≤ C_b ^ 2 * (Nt / R₁) ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hχ_pd j y) 2
        rwa [mul_pow] at h1
      set u : ℝ := ‖(ψ : R3 → ℂ) y‖ ^ 2
      set s0 : ℝ := α * (Nt / R₁)
      have hu_nn : 0 ≤ u := sq_nonneg _
      have hs0_nn : 0 ≤ s0 := by positivity
      have hcub : 3 * u * s0 ^ 2 ≤ u ^ 3 + 2 * s0 ^ 3 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ u + 2 * s0) (sq_nonneg (u - s0))]
      have h1 : (Nt / R₁) ^ 2 * u ≤ (1 / (3 * α ^ 2)) * u ^ 3 + (2 * α / 3) * (Nt / R₁) ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_left hcub (by positivity : 0 ≤ 1 / (3 * α ^ 2))
        have hL : (1 / (3 * α ^ 2)) * (3 * u * s0 ^ 2) = (Nt / R₁) ^ 2 * u := by
          dsimp only [s0]; field_simp [hα_pos.ne']
        have hR : (1 / (3 * α ^ 2)) * (u ^ 3 + 2 * s0 ^ 3) =
            (1 / (3 * α ^ 2)) * u ^ 3 + (2 * α / 3) * (Nt / R₁) ^ 3 := by
          dsimp only [s0]; field_simp [hα_pos.ne']
        linarith
      have hu3 : u ^ 3 = ‖(ψ : R3 → ℂ) y‖ ^ 6 := by dsimp only [u]; ring
      rw [hu3] at h1
      calc |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2
          ≤ (C_b ^ 2 * (Nt / R₁) ^ 2) * u := mul_le_mul_of_nonneg_right hgrad hu_nn
        _ = C_b ^ 2 * ((Nt / R₁) ^ 2 * u) := by ring
        _ ≤ C_b ^ 2 * ((1 / (3 * α ^ 2)) * ‖(ψ : R3 → ℂ) y‖ ^ 6 + (2 * α / 3) * (Nt / R₁) ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg C_b)
        _ = _ := by ring
    have hmono := setIntegral_mono_on hint_lhs.integrableOn hint_rhs hAnn_meas hpt_ann
    rw [integral_add (((hpsi6_int.const_mul _).const_mul _).integrableOn) hint_const,
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
    have hpsi6_ann : ∫ y in Ann, ‖(ψ : R3 → ℂ) y‖ ^ 6 ≤ 6 * η₁ :=
      (setIntegral_mono_set hpsi6_int.integrableOn (Eventually.of_forall fun _ => by positivity)
        (LE.le.eventuallyLE (inter_subset_left : Ann ⊆ S_out))).trans hpsi6_out
    have hterm1 : C_b ^ 2 * ((1 / (3 * α ^ 2)) * ∫ y in Ann, ‖(ψ : R3 → ℂ) y‖ ^ 6) ≤ 2 * C_b ^ 2 * α := by
      have h1 : (1 / (3 * α ^ 2)) * ∫ y in Ann, ‖(ψ : R3 → ℂ) y‖ ^ 6 ≤ 2 * α := by
        have hm := mul_le_mul_of_nonneg_left hpsi6_ann (by positivity : 0 ≤ 1 / (3 * α ^ 2))
        refine hm.trans_eq ?_; dsimp only [η₁]; field_simp [hα_pos.ne']; ring
      nlinarith only [h1, sq_nonneg C_b]
    have hterm2 : (volume Ann).toReal * (C_b ^ 2 * ((2 * α / 3) * (Nt / R₁) ^ 3)) ≤ 43 * C_b ^ 2 * α := by
      have h1 : (volume Ann).toReal * (C_b ^ 2 * ((2 * α / 3) * (Nt / R₁) ^ 3)) ≤
          (64 * (R₁ / Nt) ^ 3) * (C_b ^ 2 * ((2 * α / 3) * (Nt / R₁) ^ 3)) :=
        mul_le_mul_of_nonneg_right hAnn_vol (by positivity)
      have h2 : (64 * (R₁ / Nt) ^ 3) * (C_b ^ 2 * ((2 * α / 3) * (Nt / R₁) ^ 3)) = (128 / 3) * C_b ^ 2 * α := by
        field_simp [hR₁_pos.ne', hNt_pos.ne']; ring
      linarith [show (0 : ℝ) ≤ C_b ^ 2 * α by positivity]
    linarith
  have hterm_r : ∀ j : Fin 3, ∫ y : R3, ‖pdc j (r : R3 → ℂ) y‖ ^ 2 ≤
      90 * C_b ^ 2 * α + 2 * ∫ y in S_out, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 := fun j => by
    have hint_r : Integrable (fun y : R3 => ‖pdc j (r : R3 → ℂ) y‖ ^ 2) volume := by
      simpa [schwartzPdc_apply, Real.rpow_two] using ((schwartzPdc j r).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
    have hint_1 : Integrable (fun y : R3 => 2 * (|fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2)) volume := by
      have hcont : Continuous (fun y : R3 => |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2) :=
        (((hχ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).abs.pow 2).mul (ψ.continuous.norm.pow 2)
      have hcs : HasCompactSupport (fun y : R3 => |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2) :=
        (((OMA.Energy3D.hasCompactSupport_fderiv_apply hχ_cs (e3 j)).comp_left abs_zero).comp_left (zero_pow (by norm_num))).mul_right
      exact (hcont.integrable_of_hasCompactSupport hcs).const_mul 2
    have hint_2 : Integrable (fun y : R3 => 2 * S_out.indicator (fun y => ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) y) volume :=
      ((hpd_int j).indicator hSout_meas).const_mul 2
    have hpt_r : ∀ y : R3, ‖pdc j (r : R3 → ℂ) y‖ ^ 2 ≤
        2 * (|fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2) +
        2 * S_out.indicator (fun y => ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) y := fun y => by
      rw [hr_pd j y]
      set z1 : ℂ := ((-fderiv ℝ χ y (e3 j) : ℝ) : ℂ) * (ψ : R3 → ℂ) y
      set z2 : ℂ := ((1 - χ y : ℝ) : ℂ) * pdc j (ψ : R3 → ℂ) y
      have h2 : ‖z1 + z2‖ ^ 2 ≤ 2 * ‖z1‖ ^ 2 + 2 * ‖z2‖ ^ 2 := by
        have htri := norm_add_le z1 z2
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖z1‖ - ‖z2‖)]
      have ht1 : ‖z1‖ ^ 2 = |fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2 := by
        dsimp only [z1]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      have ht2 : ‖z2‖ ^ 2 ≤ S_out.indicator (fun y => ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) y := by
        dsimp only [z2]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        by_cases hy : y ∈ S_out
        · rw [indicator_of_mem hy]
          have hle1 : |1 - χ y| ^ 2 ≤ 1 := by
            rw [abs_of_nonneg (by linarith [(hχ_01 y).2])]
            nlinarith [(hχ_01 y).1, (hχ_01 y).2]
          calc |1 - χ y| ^ 2 * ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 ≤ 1 * ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
            _ = ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 := one_mul _
        · rw [indicator_of_notMem hy]
          have hlt : ‖y - x‖ < R₁ / Nt := by simpa only [S_out, mem_setOf_eq, not_le] using hy
          rw [hχ_one y hlt.le, sub_self, abs_zero, zero_pow (by norm_num), zero_mul]
      linarith
    have hint_rhs_r : Integrable (fun y : R3 =>
        2 * (|fderiv ℝ χ y (e3 j)| ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2) +
        2 * S_out.indicator (fun y => ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) y) volume :=
      hint_1.add hint_2
    have hmono := integral_mono hint_r hint_rhs_r hpt_r
    rw [integral_add hint_1 hint_2, integral_const_mul, integral_const_mul, integral_indicator hSout_meas] at hmono
    linarith only [hmono, hann_L2 j]
  have hsum_r : ∑ j : Fin 3, ∫ y : R3, ‖pdc j (r : R3 → ℂ) y‖ ^ 2 ≤ 270 * C_b ^ 2 * α + 4 * η₁ := by
    have h1 : ∑ j : Fin 3, ∫ y : R3, ‖pdc j (r : R3 → ℂ) y‖ ^ 2 ≤
        ∑ j : Fin 3, (90 * C_b ^ 2 * α + 2 * ∫ y in S_out, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) :=
      Finset.sum_le_sum fun j _ => hterm_r j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    norm_num at h1; linarith
  change ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ ^ 2 ≤ c_kin / 16
  rw [plancherel_kinetic_schwartz r]
  have hpi : (1 / (4 * Real.pi ^ 2) : ℝ) ≤ 1 / 36 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_three]
  have hnn : 0 ≤ ∑ j : Fin 3, ∫ y : R3, ‖pdc j (r : R3 → ℂ) y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hstep : (1 / (4 * Real.pi ^ 2)) * ∑ j : Fin 3, ∫ y : R3, ‖pdc j (r : R3 → ℂ) y‖ ^ 2 ≤
      (1 / 36) * (270 * C_b ^ 2 * α + 4 * η₁) := by
    calc _ ≤ (1 / 36) * ∑ j : Fin 3, ∫ y : R3, ‖pdc j (r : R3 → ℂ) y‖ ^ 2 := mul_le_mul_of_nonneg_right hpi hnn
      _ ≤ (1 / 36) * (270 * C_b ^ 2 * α + 4 * η₁) := mul_le_mul_of_nonneg_left hsum_r (by norm_num)
  have hα_cb : 256 * C_b ^ 2 * α ≤ c_kin := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * C_b ^ 2)).mp hα_le_c
    linarith
  linarith

lemma pointwise_phi_L4_lower_bound
    (bump : ContDiffBump (0 : R3)) (hbrIn : bump.rIn = 1) (hbrOut : bump.rOut = 2)
    {C_b E c_kin α R₁ Nt M : ℝ} (hCb_ge1 : 1 ≤ C_b)
    (hCb : ∀ (j : Fin 3) (z : R3), |fderiv ℝ bump z (e3 j)| ≤ C_b)
    (hE : 0 < E) (hckin_pos : 0 < c_kin)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hα_le_c : α ≤ c_kin / (256 * C_b ^ 2))
    (hR₁_ge1 : 1 ≤ R₁) (hNt_pos : 0 < Nt) (hM_pos : 0 < M)
    (hM_le : M ≤ (c_kin / (200000 * R₁ ^ 5 * E)) * Nt)
    (ψ : SchwartzMap R3 ℂ) (x : R3)
    (hK_lb : c_kin ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2)
    (hK_ub : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 ≤ E)
    (hphys : ∫ y in {y : R3 | R₁ / Nt ≤ ‖y - x‖},
      ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (ψ : R3 → ℂ) y (e3 j)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6) ≤ α ^ 3)
    (hfreq : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ Nt / R₁ ∨ R₁ * Nt ≤ ‖ξ‖},
      ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 ≤ α ^ 3) :
    (c_kin ^ 2 / (16384 * R₁ ^ 7)) * Nt⁻¹ ≤
      ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ : R3 =>
        ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 4 := by
  have hR₁_pos : 0 < R₁ := by linarith
  set η₁ : ℝ := α ^ 3
  have hη1_le : η₁ ≤ c_kin / 256 := by
    have hCb_sq : 1 ≤ C_b ^ 2 := by nlinarith
    have h1 : α ^ 3 ≤ α := by nlinarith [sq_nonneg α]
    have h2 : α ≤ c_kin / 256 := by
      have : c_kin / (256 * C_b ^ 2) ≤ c_kin / 256 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact hα_le_c.trans this
    dsimp only [η₁]; linarith
  obtain ⟨w, hw_le, hw_zero, hKr_le⟩ := cutoff_kinetic_remainder_le bump hbrIn hbrOut
    hCb_ge1 hCb hckin_pos hα_pos hα_le1 hα_le_c hR₁_ge1 hNt_pos ψ x hphys
  let r : SchwartzMap R3 ℂ := ψ - w
  let B : Set R3 := {y : R3 | ‖y - x‖ ≤ 2 * R₁ / Nt}
  have hB_meas : MeasurableSet B :=
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hB_fin : volume B ≠ ⊤ := volume_closedBall_R3_ne_top x (by positivity)
  have hB_vol : (volume B).toReal ≤ 64 * (R₁ / Nt) ^ 3 := by
    have h1 := volume_closedBall_R3_le x (r := 2 * R₁ / Nt) (by positivity)
    have h2 : (2 * (2 * R₁ / Nt)) ^ 3 = 64 * (R₁ / Nt) ^ 3 := by ring
    linarith
  have hF_split : ∀ ξ : R3, FourierTransform.fourier (ψ : R3 → ℂ) ξ =
      FourierTransform.fourier (w : R3 → ℂ) ξ + FourierTransform.fourier (r : R3 → ℂ) ξ := fun ξ => by
    have hwr : ψ = w + r := by dsimp only [r]; abel
    rw [← congrFun (SchwartzMap.fourier_coe ψ) ξ, ← congrFun (SchwartzMap.fourier_coe w) ξ,
      ← congrFun (SchwartzMap.fourier_coe r) ξ, hwr]
    have hlin := map_add (SchwartzMap.fourierTransformCLM ℝ : SchwartzMap R3 ℂ →L[ℝ] SchwartzMap R3 ℂ) w r
    exact congrFun (congrArg DFunLike.coe hlin) ξ
  have hKw_lb : 7 * c_kin / 16 ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 := by
    have h1 : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 ≤
        2 * (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) +
        2 * (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ ^ 2) := by
      have hpt : ∀ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 ≤
          2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) +
          2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ ^ 2) := fun ξ => by
        rw [hF_split ξ]
        have htri := norm_add_le (FourierTransform.fourier (w : R3 → ℂ) ξ) (FourierTransform.fourier (r : R3 → ℂ) ξ)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖),
          sq_nonneg ‖ξ‖]
      have hint_w_rhs : Integrable (fun ξ : R3 =>
          2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) +
          2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ ^ 2)) volume :=
        ((integrable_norm_sq_mul_fourier_sq w).const_mul 2).add ((integrable_norm_sq_mul_fourier_sq r).const_mul 2)
      have hm := integral_mono (integrable_norm_sq_mul_fourier_sq ψ) hint_w_rhs hpt
      rwa [integral_add ((integrable_norm_sq_mul_fourier_sq w).const_mul 2)
        ((integrable_norm_sq_mul_fourier_sq r).const_mul 2), integral_const_mul, integral_const_mul] at hm
    linarith only [h1, hK_lb, hKr_le]
  let F_hi : Set R3 := {ξ : R3 | R₁ * Nt ≤ ‖ξ‖}
  have hFhi_meas : MeasurableSet F_hi := (isClosed_le continuous_const continuous_norm).measurableSet
  have hKw_hi : ∫ ξ in F_hi, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 ≤ 3 * c_kin / 16 := by
    have hpt : ∀ ξ ∈ F_hi, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 ≤
        2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) +
        2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ ^ 2) := fun ξ _ => by
      have hwF : FourierTransform.fourier (w : R3 → ℂ) ξ =
          FourierTransform.fourier (ψ : R3 → ℂ) ξ - FourierTransform.fourier (r : R3 → ℂ) ξ := by
        rw [hF_split ξ]; ring
      rw [hwF]
      have htri := norm_sub_le (FourierTransform.fourier (ψ : R3 → ℂ) ξ) (FourierTransform.fourier (r : R3 → ℂ) ξ)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖),
        sq_nonneg ‖ξ‖]
    have hint_hi_rhs : IntegrableOn (fun ξ : R3 =>
        2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) +
        2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ ^ 2)) F_hi volume :=
      (((integrable_norm_sq_mul_fourier_sq ψ).const_mul 2).add ((integrable_norm_sq_mul_fourier_sq r).const_mul 2)).integrableOn
    have hm := setIntegral_mono_on (integrable_norm_sq_mul_fourier_sq w).integrableOn hint_hi_rhs hFhi_meas hpt
    rw [integral_add ((integrable_norm_sq_mul_fourier_sq ψ).const_mul 2).integrableOn
      ((integrable_norm_sq_mul_fourier_sq r).const_mul 2).integrableOn, integral_const_mul, integral_const_mul] at hm
    have hpsi_hi : ∫ ξ in F_hi, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 ≤ η₁ := by
      have hsub : F_hi ⊆ {ξ : R3 | ‖ξ‖ ≤ Nt / R₁ ∨ R₁ * Nt ≤ ‖ξ‖} := fun ξ hξ => Or.inr hξ
      exact (setIntegral_mono_set (integrable_norm_sq_mul_fourier_sq ψ).integrableOn
        (Eventually.of_forall fun _ => by positivity) (LE.le.eventuallyLE hsub)).trans hfreq
    have hr_hi : ∫ ξ in F_hi, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ ^ 2 ≤
        ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ ^ 2 := by
      have h1 := setIntegral_mono_set (integrable_norm_sq_mul_fourier_sq r).integrableOn
        (Eventually.of_forall fun _ => by positivity) (LE.le.eventuallyLE (subset_univ F_hi))
      rwa [Measure.restrict_univ] at h1
    linarith
  have hw_L2_lb : (c_kin / (4 * R₁ ^ 2)) * Nt⁻¹ ^ 2 ≤ ∫ y in B, ‖(ψ : R3 → ℂ) y‖ ^ 2 := by
    have hadd := integral_add_compl hFhi_meas (integrable_norm_sq_mul_fourier_sq w)
    have hlo_lb : c_kin / 4 ≤ ∫ ξ in F_hiᶜ, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 := by linarith
    have hint_Fw : Integrable (fun ξ : R3 => ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) volume := by
      have hF : (fun ξ : R3 => ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) =
          fun ξ => ‖(schwartzFourier w : R3 → ℂ) ξ‖ ^ 2 := by ext ξ; rw [schwartzFourier_apply]
      rw [hF]; simpa [Real.rpow_two] using ((schwartzFourier w).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
    have hlo_ub : ∫ ξ in F_hiᶜ, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 ≤
        (R₁ * Nt) ^ 2 * ∫ ξ : R3, ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 := by
      have h1 : ∫ ξ in F_hiᶜ, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 ≤
          ∫ ξ in F_hiᶜ, (R₁ * Nt) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 :=
        setIntegral_mono_on (integrable_norm_sq_mul_fourier_sq w).integrableOn
          (hint_Fw.const_mul _).integrableOn hFhi_meas.compl fun ξ hξ => by
            have hlt : ‖ξ‖ < R₁ * Nt := by simpa only [F_hi, mem_compl_iff, mem_setOf_eq, not_le] using hξ
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2) (sq_nonneg _)
      rw [integral_const_mul] at h1
      have h2 := setIntegral_mono_set hint_Fw.integrableOn
        (Eventually.of_forall fun _ => sq_nonneg _) (LE.le.eventuallyLE (subset_univ F_hiᶜ))
      rw [Measure.restrict_univ] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    rw [plancherel_schwartz w] at hlo_ub
    have hw_le_B : ∫ y : R3, ‖(w : R3 → ℂ) y‖ ^ 2 ≤ ∫ y in B, ‖(ψ : R3 → ℂ) y‖ ^ 2 := by
      have hint_w2 : Integrable (fun y : R3 => ‖(w : R3 → ℂ) y‖ ^ 2) volume := by
        simpa [Real.rpow_two] using (w.memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
      have hint_p2 : Integrable (fun y : R3 => ‖(ψ : R3 → ℂ) y‖ ^ 2) volume := by
        simpa [Real.rpow_two] using (ψ.memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
      rw [← integral_indicator hB_meas]
      refine integral_mono hint_w2 (hint_p2.indicator hB_meas) fun y => ?_
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy]
        exact pow_le_pow_left₀ (norm_nonneg _) (hw_le y) 2
      · rw [indicator_of_notMem hy]
        have hgt : 2 * R₁ / Nt < ‖y - x‖ := by simpa only [B, mem_setOf_eq, not_le] using hy
        rw [hw_zero y hgt.le, norm_zero, zero_pow (by norm_num)]
    have hcomb : c_kin / 4 ≤ (R₁ * Nt) ^ 2 * ∫ y in B, ‖(ψ : R3 → ℂ) y‖ ^ 2 :=
      hlo_lb.trans (hlo_ub.trans (mul_le_mul_of_nonneg_left hw_le_B (sq_nonneg _)))
    have hdiv := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ ((R₁ * Nt) ^ 2)⁻¹)
    have hL : ((R₁ * Nt) ^ 2)⁻¹ * (c_kin / 4) = (c_kin / (4 * R₁ ^ 2)) * Nt⁻¹ ^ 2 := by
      field_simp [hR₁_pos.ne', hNt_pos.ne']
    have hR : ((R₁ * Nt) ^ 2)⁻¹ * ((R₁ * Nt) ^ 2 * ∫ y in B, ‖(ψ : R3 → ℂ) y‖ ^ 2) =
        ∫ y in B, ‖(ψ : R3 → ℂ) y‖ ^ 2 := by field_simp [hR₁_pos.ne', hNt_pos.ne']
    linarith
  have hpsi4_B : (c_kin ^ 2 / (1024 * R₁ ^ 7)) * Nt⁻¹ ≤ ∫ y in B, ‖(ψ : R3 → ℂ) y‖ ^ 4 := by
    set a0 : ℝ := (c_kin / (256 * R₁ ^ 5)) * Nt
    have ha0_pos : 0 < a0 := by dsimp only [a0]; positivity
    have hint_p2 : Integrable (fun y : R3 => ‖(ψ : R3 → ℂ) y‖ ^ 2) volume := by
      simpa [Real.rpow_two] using (ψ.memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
    have hint_p4 : Integrable (fun y : R3 => ‖(ψ : R3 → ℂ) y‖ ^ 4) volume :=
      ((ψ.memLp 4 volume).integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun _ => by simp [Real.rpow_ofNat])
    have hint_rhs : IntegrableOn (fun y : R3 => (1 / (2 * a0)) * ‖(ψ : R3 → ℂ) y‖ ^ 4 + a0 / 2) B volume :=
      (hint_p4.const_mul _).integrableOn.add (integrableOn_const (hs := hB_fin))
    have hmono := setIntegral_mono_on hint_p2.integrableOn hint_rhs hB_meas fun y _ => by
      have hsq := sq_nonneg (‖(ψ : R3 → ℂ) y‖ ^ 2 - a0)
      have h1 : 2 * a0 * ‖(ψ : R3 → ℂ) y‖ ^ 2 ≤ ‖(ψ : R3 → ℂ) y‖ ^ 4 + a0 ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * a0))
      have hL : (1 / (2 * a0)) * (2 * a0 * ‖(ψ : R3 → ℂ) y‖ ^ 2) = ‖(ψ : R3 → ℂ) y‖ ^ 2 := by
        field_simp [ha0_pos.ne']
      have hR : (1 / (2 * a0)) * (‖(ψ : R3 → ℂ) y‖ ^ 4 + a0 ^ 2) = (1 / (2 * a0)) * ‖(ψ : R3 → ℂ) y‖ ^ 4 + a0 / 2 := by
        field_simp [ha0_pos.ne']
      linarith
    rw [integral_add (hint_p4.const_mul _).integrableOn (integrableOn_const (hs := hB_fin)),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
    have hvol_term : (volume B).toReal * (a0 / 2) ≤ (c_kin / (8 * R₁ ^ 2)) * Nt⁻¹ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hB_vol (by positivity : 0 ≤ a0 / 2)
      refine h1.trans_eq ?_
      dsimp only [a0]; field_simp [hR₁_pos.ne', hNt_pos.ne']; ring
    have hhalf : (c_kin / (4 * R₁ ^ 2)) * Nt⁻¹ ^ 2 = 2 * ((c_kin / (8 * R₁ ^ 2)) * Nt⁻¹ ^ 2) := by ring
    have hsub : (c_kin / (8 * R₁ ^ 2)) * Nt⁻¹ ^ 2 ≤ (1 / (2 * a0)) * ∫ y in B, ‖(ψ : R3 → ℂ) y‖ ^ 4 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * a0)
    have hL : (2 * a0) * ((c_kin / (8 * R₁ ^ 2)) * Nt⁻¹ ^ 2) = (c_kin ^ 2 / (1024 * R₁ ^ 7)) * Nt⁻¹ := by
      dsimp only [a0]; field_simp [hR₁_pos.ne', hNt_pos.ne']; ring
    have hR : (2 * a0) * ((1 / (2 * a0)) * ∫ y in B, ‖(ψ : R3 → ℂ) y‖ ^ 4) = ∫ y in B, ‖(ψ : R3 → ℂ) y‖ ^ 4 := by
      field_simp [ha0_pos.ne']
    linarith
  obtain ⟨φ_hi, hφ_hi_y, _⟩ := phi_schwartz_exists ψ hM_pos
  have hhi_int4 : Integrable (fun y : R3 => ‖(φ_hi : R3 → ℂ) y‖ ^ 4) volume :=
    ((φ_hi.memLp 4 volume).integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun _ => by simp [Real.rpow_ofNat])
  have hint_p4 : Integrable (fun y : R3 => ‖(ψ : R3 → ℂ) y‖ ^ 4) volume :=
    ((ψ.memLp 4 volume).integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun _ => by simp [Real.rpow_ofNat])
  have hpt_sub : ∀ y ∈ B, ‖(ψ : R3 → ℂ) y‖ ^ 4 ≤ 8 * ‖(φ_hi : R3 → ℂ) y‖ ^ 4 + 8 * (172 * M * E) ^ 2 := fun y _ => by
    let lo := FourierTransform.fourierInv (fun ξ : R3 =>
      ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y
    have hdecomp : (ψ : R3 → ℂ) y = (φ_hi : R3 → ℂ) y + lo := by
      rw [hφ_hi_y y, phi_eq_sub_low ψ hM_pos y]; ring
    have hlo_sq : ‖lo‖ ^ 2 ≤ 172 * M * E :=
      (gauss_low_Linf_sq ψ hM_pos y).trans (mul_le_mul_of_nonneg_left hK_ub (by positivity))
    have hlo4 : ‖lo‖ ^ 4 ≤ (172 * M * E) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hlo_sq 2
    rw [hdecomp]
    have htri := norm_add_le ((φ_hi : R3 → ℂ) y) lo
    have hsq1 : ‖(φ_hi : R3 → ℂ) y + lo‖ ^ 2 ≤ 2 * (‖(φ_hi : R3 → ℂ) y‖ ^ 2 + ‖lo‖ ^ 2) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [h, sq_nonneg (‖(φ_hi : R3 → ℂ) y‖ - ‖lo‖)]
    have h4 : ‖(φ_hi : R3 → ℂ) y + lo‖ ^ 4 ≤ 8 * ‖(φ_hi : R3 → ℂ) y‖ ^ 4 + 8 * ‖lo‖ ^ 4 := by
      have h := pow_le_pow_left₀ (sq_nonneg _) hsq1 2
      nlinarith only [h, sq_nonneg (‖(φ_hi : R3 → ℂ) y‖ ^ 2 - ‖lo‖ ^ 2)]
    linarith only [h4, hlo4]
  have hint_rhs_B : IntegrableOn (fun y : R3 => 8 * ‖(φ_hi : R3 → ℂ) y‖ ^ 4 + 8 * (172 * M * E) ^ 2) B volume :=
    (hhi_int4.const_mul 8).integrableOn.add (integrableOn_const (hs := hB_fin))
  have hmono_B := setIntegral_mono_on hint_p4.integrableOn hint_rhs_B hB_meas hpt_sub
  rw [integral_add (hhi_int4.const_mul 8).integrableOn (integrableOn_const (hs := hB_fin)),
    integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at hmono_B
  have hlo_vol : (volume B).toReal * (8 * (172 * M * E) ^ 2) ≤ (c_kin ^ 2 / (2048 * R₁ ^ 7)) * Nt⁻¹ := by
    set c_0 : ℝ := c_kin / (200000 * R₁ ^ 5 * E)
    have h1 := mul_le_mul_of_nonneg_right hB_vol (by positivity : 0 ≤ 8 * (172 * M * E) ^ 2)
    have h2 : (64 * (R₁ / Nt) ^ 3) * (8 * (172 * M * E) ^ 2) ≤
        (64 * (R₁ / Nt) ^ 3) * (8 * (172 * (c_0 * Nt) * E) ^ 2) := by
      have hsq : (172 * M * E) ^ 2 ≤ (172 * (c_0 * Nt) * E) ^ 2 := by
        have : 172 * M * E ≤ 172 * (c_0 * Nt) * E := by nlinarith only [hM_le, hE]
        exact pow_le_pow_left₀ (by positivity) this 2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
    have h3 : (64 * (R₁ / Nt) ^ 3) * (8 * (172 * (c_0 * Nt) * E) ^ 2) =
        (15147008 / 40000000000 : ℝ) * (c_kin ^ 2 / R₁ ^ 7) * Nt⁻¹ := by
      dsimp only [c_0]; field_simp [hR₁_pos.ne', hNt_pos.ne', hE.ne']; ring
    have hnum : (15147008 / 40000000000 : ℝ) ≤ 1 / 2048 := by norm_num
    have h4 : (15147008 / 40000000000 : ℝ) * (c_kin ^ 2 / R₁ ^ 7) * Nt⁻¹ ≤
        (1 / 2048 : ℝ) * (c_kin ^ 2 / R₁ ^ 7) * Nt⁻¹ := by
      have hpos : 0 ≤ (c_kin ^ 2 / R₁ ^ 7) * Nt⁻¹ := by positivity
      nlinarith only [hnum, hpos]
    have h5 : (1 / 2048 : ℝ) * (c_kin ^ 2 / R₁ ^ 7) * Nt⁻¹ = (c_kin ^ 2 / (2048 * R₁ ^ 7)) * Nt⁻¹ := by ring
    linarith only [h1, h2, h3, h4, h5]
  have hhi_B_le : ∫ y in B, ‖(φ_hi : R3 → ℂ) y‖ ^ 4 ≤ ∫ y : R3, ‖(φ_hi : R3 → ℂ) y‖ ^ 4 := by
    have h1 := setIntegral_mono_set hhi_int4.integrableOn
      (Eventually.of_forall fun _ => by positivity) (LE.le.eventuallyLE (subset_univ B))
    rwa [Measure.restrict_univ] at h1
  have hhi_eq : ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ : R3 =>
      ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 4 =
      ∫ y : R3, ‖(φ_hi : R3 → ℂ) y‖ ^ 4 :=
    integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [hφ_hi_y y])
  rw [hhi_eq]
  have hhalf_4 : (c_kin ^ 2 / (1024 * R₁ ^ 7)) * Nt⁻¹ - (c_kin ^ 2 / (2048 * R₁ ^ 7)) * Nt⁻¹ =
      8 * ((c_kin ^ 2 / (16384 * R₁ ^ 7)) * Nt⁻¹) := by ring
  linarith only [hpsi4_B, hmono_B, hlo_vol, hhi_B_le, hhalf_4]

lemma unbounded_L4_lower_bound_main
    (hEcons : ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l,
      NLSCritical.energy (s.u t) = NLSCritical.energy (s.u 0))
    (hSob : ∀ ψ : SchwartzMap R3 ℂ,
      ∫ x : R3, ‖(ψ : R3 → ℂ) x‖ ^ 6 ≤ 4096 * (∑ j : Fin 3, ∫ x : R3, ‖pdc j (ψ : R3 → ℂ) x‖ ^ 2) ^ 3) :
    OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro E hE R hR
  let bump : ContDiffBump (0 : R3) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hb_grad_bound : ∃ C_b : ℝ, 1 ≤ C_b ∧ ∀ (j : Fin 3) (z : R3), |fderiv ℝ bump z (e3 j)| ≤ C_b := by
    have hbj : ∀ j : Fin 3, ∃ C : ℝ, ∀ z : R3, |fderiv ℝ bump z (e3 j)| ≤ C := fun j => by
      have hcd_bump : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bump := bump.contDiff
      have hcont : Continuous (fun z : R3 => |fderiv ℝ bump z (e3 j)|) :=
        ((hcd_bump.continuous_fderiv (by simp)).clm_apply continuous_const).abs
      have hsupp : HasCompactSupport (fun z : R3 => fderiv ℝ bump z (e3 j)) :=
        OMA.Energy3D.hasCompactSupport_fderiv_apply bump.hasCompactSupport (e3 j)
      obtain ⟨C, hC⟩ := hsupp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, fun z => ?_⟩
      by_cases hz : z ∈ tsupport (fun z : R3 => fderiv ℝ bump z (e3 j))
      · have h1 := hC z hz; rw [Real.norm_of_nonneg (abs_nonneg _)] at h1; exact h1.trans (le_max_left _ _)
      · have h0 : fderiv ℝ bump z (e3 j) = 0 := image_eq_zero_of_notMem_tsupport (f := fun z : R3 => fderiv ℝ bump z (e3 j)) hz
        rw [h0, abs_zero]; exact le_max_right _ _
    obtain ⟨C0, hC0⟩ := hbj 0
    obtain ⟨C1, hC1⟩ := hbj 1
    obtain ⟨C2, hC2⟩ := hbj 2
    refine ⟨max 1 (max C0 (max C1 C2)), le_max_left _ _, fun j z => ?_⟩
    fin_cases j
    · exact (hC0 z).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hC1 z).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact (hC2 z).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  obtain ⟨C_b, hCb_ge1, hCb⟩ := hb_grad_bound
  set c_kin : ℝ := (1 / (4 * Real.pi ^ 2)) * min (E / 2) (1 / 100)
  have hckin_pos : 0 < c_kin := by dsimp only [c_kin]; positivity
  set α : ℝ := min 1 (c_kin / (256 * C_b ^ 2))
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_le_c : α ≤ c_kin / (256 * C_b ^ 2) := min_le_right _ _
  set η₁ : ℝ := α ^ 3
  have hη₁_pos : 0 < η₁ := by dsimp only [η₁]; positivity
  set R₁ : ℝ := R η₁
  have hR₁_ge1 : 1 ≤ R₁ := hR η₁ hη₁_pos
  have hR₁_pos : 0 < R₁ := by linarith
  set c_0 : ℝ := c_kin / (200000 * R₁ ^ 5 * E)
  have hc0_pos : 0 < c_0 := by dsimp only [c_0]; positivity
  set c_lb : ℝ := c_kin ^ 2 / (16384 * R₁ ^ 7)
  have hclb_pos : 0 < c_lb := by dsimp only [c_lb]; positivity
  refine ⟨η₁, hη₁_pos, c_0, hc0_pos, c_lb, hclb_pos, ?_⟩
  intro c_f hcf_pos hcf_le l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi htight
  set M : ℝ := c_f * N₀
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hIcc_sub : Icc a b ⊆ Icc (-l) l := fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hpt_t : ∀ t ∈ Icc a b,
      c_lb * (N t)⁻¹ ≤ ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ : R3 =>
        ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (s.u t) ξ) y‖ ^ 4 := by
    intro t ht
    have htl : t ∈ Icc (-l) l := hIcc_sub ht
    have hNt_ge : N₀ ≤ N t := hN_ge t ht
    have hNt_pos : 0 < N t := lt_of_lt_of_le hN₀ hNt_ge
    obtain ⟨ψ, hψ⟩ := s.schwartz t htl
    have hE_eq : NLSCritical.energy (ψ : R3 → ℂ) = NLSCritical.energy (s.u 0) := by
      rw [← hψ, hEcons l hl s t htl]
    have hK_lb : c_kin ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 :=
      kinetic_lower_bound_of_energy hSob hE ψ (by linarith)
    have hK_ub : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 ≤ E := by
      rw [plancherel_kinetic_schwartz ψ]
      have hkin_int : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) volume := fun j => by
        simpa [schwartzPdc_apply, Real.rpow_two] using ((schwartzPdc j ψ).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
      have hpot_int : Integrable (fun y : R3 => ‖(ψ : R3 → ℂ) y‖ ^ 6) volume :=
        ((ψ.memLp 6 volume).integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun _ => by simp [Real.rpow_ofNat])
      have hG_le : (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ y : R3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 ≤ NLSCritical.energy (ψ : R3 → ℂ) := by
        unfold NLSCritical.energy
        change _ ≤ ∫ y : R3, (1 / 2 : ℝ) * (∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) + (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6
        rw [integral_add ((integrable_finset_sum Finset.univ fun j _ => hkin_int j).const_mul _) (hpot_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_finset_sum Finset.univ fun j _ => hkin_int j]
        have h6nn : 0 ≤ ∫ y : R3, ‖(ψ : R3 → ℂ) y‖ ^ 6 := integral_nonneg fun _ => by positivity
        linarith
      have hpi : (1 / (4 * Real.pi ^ 2) : ℝ) ≤ 1 / 36 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_three]
      have hG_nn : 0 ≤ ∑ j : Fin 3, ∫ y : R3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      nlinarith
    obtain ⟨x, hphys, hfreq⟩ := htight η₁ le_rfl t ht
    rw [hψ] at hphys hfreq ⊢
    have hM_le : M ≤ (c_kin / (200000 * R₁ ^ 5 * E)) * N t := by
      dsimp only [M]
      calc c_f * N₀ ≤ c_0 * N₀ := mul_le_mul_of_nonneg_right hcf_le hN₀.le
        _ ≤ c_0 * N t := mul_le_mul_of_nonneg_left hNt_ge hc0_pos.le
    exact pointwise_phi_L4_lower_bound bump rfl rfl hCb_ge1 hCb hE hckin_pos hα_pos hα_le1 hα_le_c
      hR₁_ge1 hNt_pos hM_pos hM_le ψ x hK_lb hK_ub hphys hfreq
  have hNinv_cont : ContinuousOn (fun t : ℝ => (N t)⁻¹) (Icc a b) :=
    hN_cont.inv₀ fun t ht => (lt_of_lt_of_le hN₀ (hN_ge t ht)).ne'
  have hNinv_int : IntegrableOn (fun t : ℝ => (N t)⁻¹) (Icc a b) volume :=
    hNinv_cont.integrableOn_Icc
  have hPhi_int : IntegrableOn (fun t : ℝ => ∫ x : R3, ‖FourierTransform.fourierInv (fun ξ : R3 =>
      ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (s.u t) ξ) x‖ ^ 4) (Icc a b) volume :=
    ((continuousOn_phi_L4 s hM_pos hSob).mono hIcc_sub).integrableOn_Icc
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hNinv_int.const_mul c_lb) hPhi_int measurableSet_Icc hpt_t

end OMA.ScaleRescale3D

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 :=
  OMA.ScaleRescale3D.unbounded_L4_lower_bound_main
    (fun _ hl s _ ht => OMA.Energy3D.energy_conservation hl s ht)
    (fun ψ => OMA.Energy3D.sobolev_L6_le_H1 ψ)
