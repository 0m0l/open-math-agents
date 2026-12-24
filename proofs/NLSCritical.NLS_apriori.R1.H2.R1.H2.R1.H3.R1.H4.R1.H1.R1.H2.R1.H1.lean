import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1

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
open scoped ENNReal NNReal BigOperators ContDiff Laplacian Pointwise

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
open scoped ENNReal NNReal BigOperators ContDiff Laplacian Pointwise FourierTransform Pointwise RealInnerProductSpace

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

/- ### Section 8: Time-Shift and Energy-Critical Scaling of `LocalSchwartzSolution` -/

noncomputable def scaledU {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) (m lam : ℝ) :
    ℝ → R3 → ℂ :=
  fun τ x => ((Real.sqrt lam : ℝ) : ℂ) * s.u (m + lam ^ 2 * τ) (lam • x)

lemma fderiv_scaledU_apply {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {m lam τ : ℝ} {x v : R3} (hdiff : DifferentiableAt ℝ (s.u (m + lam ^ 2 * τ)) (lam • x)) :
    fderiv ℝ (scaledU s m lam τ) x v =
      ((Real.sqrt lam * lam : ℝ) : ℂ) * fderiv ℝ (s.u (m + lam ^ 2 * τ)) (lam • x) v := by
  have hsmul : HasFDerivAt (fun y : R3 => lam • y) (lam • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul lam
  have hcomp : HasFDerivAt (fun y : R3 => s.u (m + lam ^ 2 * τ) (lam • y))
      ((fderiv ℝ (s.u (m + lam ^ 2 * τ)) (lam • x)).comp (lam • ContinuousLinearMap.id ℝ R3)) x :=
    hdiff.hasFDerivAt.comp x hsmul
  have hfull : HasFDerivAt (scaledU s m lam τ)
      (((Real.sqrt lam : ℝ) : ℂ) •
        ((fderiv ℝ (s.u (m + lam ^ 2 * τ)) (lam • x)).comp (lam • ContinuousLinearMap.id ℝ R3))) x :=
    hcomp.const_mul ((Real.sqrt lam : ℝ) : ℂ)
  rw [hfull.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  ring

lemma pdc_scaledU {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {m lam τ : ℝ} {x : R3} (j : Fin 3)
    (hdiff : DifferentiableAt ℝ (s.u (m + lam ^ 2 * τ)) (lam • x)) :
    pdc j (scaledU s m lam τ) x =
      ((Real.sqrt lam * lam : ℝ) : ℂ) * pdc j (s.u (m + lam ^ 2 * τ)) (lam • x) :=
  fderiv_scaledU_apply s hdiff

lemma laplacian_scaledU {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {m lam τ : ℝ} {x : R3}
    (hC2 : ContDiff ℝ 2 (s.u (m + lam ^ 2 * τ))) :
    Δ (scaledU s m lam τ) x =
      ((Real.sqrt lam * lam ^ 2 : ℝ) : ℂ) * Δ (s.u (m + lam ^ 2 * τ)) (lam • x) := by
  have hC2_sc : ContDiff ℝ 2 (scaledU s m lam τ) :=
    contDiff_const.mul (hC2.comp (contDiff_id.const_smul lam))
  rw [laplacian_eq_sum_pdc hC2_sc x, laplacian_eq_sum_pdc hC2 (lam • x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf_diff : ∀ y : R3, DifferentiableAt ℝ (s.u (m + lam ^ 2 * τ)) y := fun y =>
    hC2.differentiable (by norm_num) y
  have hpdc_eq : pdc j (scaledU s m lam τ) = fun y : R3 =>
      ((Real.sqrt lam * lam : ℝ) : ℂ) * pdc j (s.u (m + lam ^ 2 * τ)) (lam • y) := by
    ext y; exact pdc_scaledU s j (hf_diff (lam • y))
  have hpdc_diff : DifferentiableAt ℝ (pdc j (s.u (m + lam ^ 2 * τ))) (lam • x) := by
    have hC1 : ContDiff ℝ 1 (pdc j (s.u (m + lam ^ 2 * τ))) :=
      (hC2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact hC1.differentiable one_ne_zero (lam • x)
  have hsmul : HasFDerivAt (fun y : R3 => lam • y) (lam • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul lam
  have hfull : HasFDerivAt (pdc j (scaledU s m lam τ))
      (((Real.sqrt lam * lam : ℝ) : ℂ) •
        ((fderiv ℝ (pdc j (s.u (m + lam ^ 2 * τ))) (lam • x)).comp
          (lam • ContinuousLinearMap.id ℝ R3))) x := by
    rw [hpdc_eq]
    exact (hpdc_diff.hasFDerivAt.comp x hsmul).const_mul _
  change fderiv ℝ (pdc j (scaledU s m lam τ)) x (e3 j) = _
  rw [hfull.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_pow]
  change _ = _ * fderiv ℝ (pdc j (s.u (m + lam ^ 2 * τ))) (lam • x) (e3 j)
  ring

lemma deriv_time_scaled (g : ℝ → ℂ) {m lam τ : ℝ} (hlam : 0 < lam) :
    deriv (fun t : ℝ => ((Real.sqrt lam : ℝ) : ℂ) * g (m + lam ^ 2 * t)) τ =
      ((Real.sqrt lam * lam ^ 2 : ℝ) : ℂ) * deriv g (m + lam ^ 2 * τ) := by
  have hc_ne : ((Real.sqrt lam : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hlam).ne'
  have hl2_ne : lam ^ 2 ≠ 0 := by positivity
  by_cases hdiff : DifferentiableAt ℝ g (m + lam ^ 2 * τ)
  · have haff0 : HasDerivAt (fun t : ℝ => m + lam ^ 2 * t) (0 + lam ^ 2 * 1) τ :=
      (hasDerivAt_const τ m).add ((hasDerivAt_id τ).const_mul (lam ^ 2))
    have haff : HasDerivAt (fun t : ℝ => m + lam ^ 2 * t) (lam ^ 2) τ := by
      simpa only [zero_add, mul_one] using haff0
    have hcomp : HasDerivAt (fun t : ℝ => g (m + lam ^ 2 * t))
        ((lam ^ 2 : ℝ) • deriv g (m + lam ^ 2 * τ)) τ :=
      hdiff.hasDerivAt.scomp τ haff
    have hfull : HasDerivAt (fun t : ℝ => ((Real.sqrt lam : ℝ) : ℂ) * g (m + lam ^ 2 * t))
        (((Real.sqrt lam : ℝ) : ℂ) * ((lam ^ 2 : ℝ) • deriv g (m + lam ^ 2 * τ))) τ :=
      hcomp.const_mul _
    rw [hfull.deriv]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · have hndiff : ¬ DifferentiableAt ℝ (fun t : ℝ => ((Real.sqrt lam : ℝ) : ℂ) * g (m + lam ^ 2 * t)) τ := by
      intro hd
      have hinv : DifferentiableAt ℝ (fun s : ℝ => (s - m) / lam ^ 2) (m + lam ^ 2 * τ) :=
        ((differentiableAt_id.sub (differentiableAt_const m)).div_const _)
      have heq_pt : (m + lam ^ 2 * τ - m) / lam ^ 2 = τ := by field_simp; ring
      have hd' : DifferentiableAt ℝ (fun t : ℝ => ((Real.sqrt lam : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt lam : ℝ) : ℂ) * g (m + lam ^ 2 * t))) ((m + lam ^ 2 * τ - m) / lam ^ 2) := by
        rw [heq_pt]; exact hd.const_mul (((Real.sqrt lam : ℝ) : ℂ)⁻¹)
      have hcomp := hd'.comp (m + lam ^ 2 * τ) hinv
      have hfun : (fun s : ℝ => ((Real.sqrt lam : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt lam : ℝ) : ℂ) * g (m + lam ^ 2 * ((s - m) / lam ^ 2)))) = g := by
        ext s
        rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
        congr 1; field_simp; ring
      exact hdiff (hfun ▸ hcomp)
    rw [deriv_zero_of_not_differentiableAt hndiff, deriv_zero_of_not_differentiableAt hdiff, mul_zero]

noncomputable def smulEquivR3 {lam : ℝ} (hlam : 0 < lam) : R3 ≃L[ℝ] R3 where
  toFun := fun x => lam • x
  invFun := fun x => lam⁻¹ • x
  map_add' := fun x y => smul_add lam x y
  map_smul' := fun r x => smul_comm lam r x
  left_inv := fun x => by simp [smul_smul, hlam.ne']
  right_inv := fun x => by simp [smul_smul, hlam.ne']
  continuous_toFun := continuous_id.const_smul lam
  continuous_invFun := continuous_id.const_smul lam⁻¹

lemma scale_C0H1 {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {a b m lam l' : ℝ} (hla : -l ≤ a) (hbl : b ≤ l) (hlam : 0 < lam)
    (hmap : ∀ τ ∈ Icc (-l') l', m + lam ^ 2 * τ ∈ Icc a b) :
    ∃ v' : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ),
      ∀ τ ∈ Icc (-l') l', ∀ᵐ x, fderiv ℝ (scaledU s m lam τ) x = v' τ x := by
  obtain ⟨v, hv⟩ := s.C0H1
  let c : ℝ := Real.sqrt lam * lam
  have hc_pos : 0 < c := by positivity
  have hmem_scale : ∀ g : R3 →₂[volume] (R3 →L[ℝ] ℂ),
      MemLp (fun x : R3 => c • (g : R3 → R3 →L[ℝ] ℂ) (lam • x)) 2 volume := by
    intro g
    have hg := Lp.memLp g
    have hmeas : AEStronglyMeasurable (fun x : R3 => c • (g : R3 → R3 →L[ℝ] ℂ) (lam • x)) volume := by
      have hqmp : Measure.QuasiMeasurePreserving (fun x : R3 => lam • x) volume volume := by
        refine ⟨(continuous_id.const_smul lam).measurable, ?_⟩
        rw [Measure.map_addHaar_smul volume hlam.ne']
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      exact (hg.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).const_smul c
    refine ⟨hmeas, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hlt_g := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hlt_g
    simp only [ENNReal.toReal_ofNat, one_div] at hlt_g
    have hfin_g : ∫⁻ y : R3, ‖(g : R3 → R3 →L[ℝ] ℂ) y‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ := by
      intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt_g; exact lt_irrefl _ hlt_g
    have heq_lint : ∫⁻ x : R3, ‖c • (g : R3 → R3 →L[ℝ] ℂ) (lam • x)‖ₑ ^ (2 : ℝ) ∂volume =
        ∫⁻ y : R3, ‖(g : R3 → R3 →L[ℝ] ℂ) y‖ₑ ^ (2 : ℝ) ∂volume := by
      have hpull : (fun x : R3 => ‖c • (g : R3 → R3 →L[ℝ] ℂ) (lam • x)‖ₑ ^ (2 : ℝ)) =
          fun x => ENNReal.ofReal (c ^ 2) * ‖(g : R3 → R3 →L[ℝ] ℂ) (lam • x)‖ₑ ^ (2 : ℝ) := by
        ext x
        rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two]
        congr 1
        rw [Real.enorm_eq_ofReal hc_pos.le, ← ENNReal.ofReal_pow hc_pos.le]
      rw [hpull, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      let e : R3 ≃ᵐ R3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
      have hchg : ∫⁻ x : R3, ‖(g : R3 → R3 →L[ℝ] ℂ) (lam • x)‖ₑ ^ (2 : ℝ) ∂volume =
          ∫⁻ y : R3, ‖(g : R3 → R3 →L[ℝ] ℂ) y‖ₑ ^ (2 : ℝ) ∂Measure.map (fun x : R3 => lam • x) volume :=
        (lintegral_map_equiv (f := fun y : R3 => ‖(g : R3 → R3 →L[ℝ] ℂ) y‖ₑ ^ (2 : ℝ)) e).symm
      rw [hchg, Measure.map_addHaar_smul volume hlam.ne', finrank_R3, lintegral_smul_measure,
        smul_eq_mul, ← mul_assoc]
      have hprod : ENNReal.ofReal (c ^ 2) * ENNReal.ofReal |(lam ^ 3)⁻¹| = 1 := by
        rw [← ENNReal.ofReal_mul (sq_nonneg c), abs_of_pos (by positivity)]
        have h1 : c ^ 2 * (lam ^ 3)⁻¹ = 1 := by
          dsimp only [c]
          rw [mul_pow, Real.sq_sqrt hlam.le]
          field_simp
        rw [h1, ENNReal.ofReal_one]
      rw [hprod, one_mul]
    rw [heq_lint]
    exact hlt_g
  let scaleOp : (R3 →₂[volume] (R3 →L[ℝ] ℂ)) → (R3 →₂[volume] (R3 →L[ℝ] ℂ)) :=
    fun g => (hmem_scale g).toLp _
  have hscale_lip : ∀ g₁ g₂ : R3 →₂[volume] (R3 →L[ℝ] ℂ), ‖scaleOp g₁ - scaleOp g₂‖ ≤ ‖g₁ - g₂‖ := by
    intro g₁ g₂
    have hsub_ae : ((scaleOp g₁ - scaleOp g₂ : R3 →₂[volume] (R3 →L[ℝ] ℂ)) : R3 → R3 →L[ℝ] ℂ) =ᵐ[volume]
        fun x => c • ((g₁ - g₂ : R3 →₂[volume] (R3 →L[ℝ] ℂ)) : R3 → R3 →L[ℝ] ℂ) (lam • x) := by
      have hqmp : Measure.QuasiMeasurePreserving (fun x : R3 => lam • x) volume volume := by
        refine ⟨(continuous_id.const_smul lam).measurable, ?_⟩
        rw [Measure.map_addHaar_smul volume hlam.ne']
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      have hsub_comp : ∀ᵐ x : R3, ((g₁ - g₂ : R3 →₂[volume] (R3 →L[ℝ] ℂ)) : R3 → R3 →L[ℝ] ℂ) (lam • x) =
          (g₁ : R3 → R3 →L[ℝ] ℂ) (lam • x) - (g₂ : R3 → R3 →L[ℝ] ℂ) (lam • x) :=
        hqmp.ae (Lp.coeFn_sub g₁ g₂)
      filter_upwards [Lp.coeFn_sub (scaleOp g₁) (scaleOp g₂), (hmem_scale g₁).coeFn_toLp,
        (hmem_scale g₂).coeFn_toLp, hsub_comp] with x h1 h2 h3 h4
      simp only [Pi.sub_apply] at h1 ⊢
      rw [h1, h2, h3, h4, smul_sub]
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hsub_ae]
    have heq_eLp : eLpNorm (fun x : R3 => c • ((g₁ - g₂ : R3 →₂[volume] (R3 →L[ℝ] ℂ)) : R3 → R3 →L[ℝ] ℂ) (lam • x)) 2 volume =
        eLpNorm ((g₁ - g₂ : R3 →₂[volume] (R3 →L[ℝ] ℂ)) : R3 → R3 →L[ℝ] ℂ) 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
        eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      have hpull : (fun x : R3 => ‖c • ((g₁ - g₂ : R3 →₂[volume] (R3 →L[ℝ] ℂ)) : R3 → R3 →L[ℝ] ℂ) (lam • x)‖ₑ ^ (2 : ℝ)) =
          fun x => ENNReal.ofReal (c ^ 2) * ‖((g₁ - g₂ : R3 →₂[volume] (R3 →L[ℝ] ℂ)) : R3 → R3 →L[ℝ] ℂ) (lam • x)‖ₑ ^ (2 : ℝ) := by
        ext x
        rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two]
        congr 1
        rw [Real.enorm_eq_ofReal hc_pos.le, ← ENNReal.ofReal_pow hc_pos.le]
      rw [hpull, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      let e : R3 ≃ᵐ R3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
      have hchg : ∫⁻ x : R3, ‖((g₁ - g₂ : R3 →₂[volume] (R3 →L[ℝ] ℂ)) : R3 → R3 →L[ℝ] ℂ) (lam • x)‖ₑ ^ (2 : ℝ) ∂volume =
          ∫⁻ y : R3, ‖((g₁ - g₂ : R3 →₂[volume] (R3 →L[ℝ] ℂ)) : R3 → R3 →L[ℝ] ℂ) y‖ₑ ^ (2 : ℝ) ∂Measure.map (fun x : R3 => lam • x) volume :=
        (lintegral_map_equiv (f := fun y : R3 => ‖((g₁ - g₂ : R3 →₂[volume] (R3 →L[ℝ] ℂ)) : R3 → R3 →L[ℝ] ℂ) y‖ₑ ^ (2 : ℝ)) e).symm
      rw [hchg, Measure.map_addHaar_smul volume hlam.ne', finrank_R3, lintegral_smul_measure,
        smul_eq_mul, ← mul_assoc]
      have hprod : ENNReal.ofReal (c ^ 2) * ENNReal.ofReal |(lam ^ 3)⁻¹| = 1 := by
        rw [← ENNReal.ofReal_mul (sq_nonneg c), abs_of_pos (by positivity)]
        have h1 : c ^ 2 * (lam ^ 3)⁻¹ = 1 := by
          dsimp only [c]; rw [mul_pow, Real.sq_sqrt hlam.le]; field_simp
        rw [h1, ENNReal.ofReal_one]
      rw [hprod, one_mul]
    rw [heq_eLp]
  have hscale_cont : Continuous scaleOp :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ => by
      simpa [dist_eq_norm] using hscale_lip g₁ g₂).continuous
  let v' : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ) :=
    ⟨fun τ => scaleOp (v (m + lam ^ 2 * τ)),
     hscale_cont.comp (v.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))⟩
  refine ⟨v', fun τ hτ => ?_⟩
  have htab : m + lam ^ 2 * τ ∈ Icc a b := hmap τ hτ
  have htl : m + lam ^ 2 * τ ∈ Icc (-l) l := ⟨le_trans hla htab.1, le_trans htab.2 hbl⟩
  obtain ⟨ψ, hψ⟩ := s.schwartz (m + lam ^ 2 * τ) htl
  have hqmp : Measure.QuasiMeasurePreserving (fun x : R3 => lam • x) volume volume := by
    refine ⟨(continuous_id.const_smul lam).measurable, ?_⟩
    rw [Measure.map_addHaar_smul volume hlam.ne']
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  filter_upwards [hqmp.ae (hv (m + lam ^ 2 * τ) htl), (hmem_scale (v (m + lam ^ 2 * τ))).coeFn_toLp]
    with x hx1 hx2
  change fderiv ℝ (scaledU s m lam τ) x = (scaleOp (v (m + lam ^ 2 * τ)) : R3 → R3 →L[ℝ] ℂ) x
  rw [hx2]
  ext w
  have hdiff : DifferentiableAt ℝ (s.u (m + lam ^ 2 * τ)) (lam • x) := by
    rw [hψ]; exact ψ.differentiableAt
  rw [fderiv_scaledU_apply s hdiff, ContinuousLinearMap.smul_apply, ← hx1]
  simp only [c, Complex.real_smul, Complex.ofReal_mul]

lemma scaledSolution_exists {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {a b lam : ℝ} (hla : -l ≤ a) (hab : a < b) (hbl : b ≤ l) (hlam : 0 < lam) :
    let m : ℝ := (a + b) / 2
    let h : ℝ := (b - a) / 2
    let l' : ℝ := h / lam ^ 2
    0 < l' ∧ ∃ s' : NLSCritical.LocalSchwartzSolution l',
      s'.u = scaledU s m lam := by
  intro m h l'
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have hl'_pos : 0 < l' := by positivity
  have hmap : ∀ τ ∈ Icc (-l') l', m + lam ^ 2 * τ ∈ Icc a b := by
    intro τ hτ
    have h1 : lam ^ 2 * (-l') = -h := by dsimp only [l']; field_simp
    have h2 : lam ^ 2 * l' = h := by dsimp only [l']; field_simp
    have hle1 : -h ≤ lam ^ 2 * τ := by
      rw [← h1]; exact mul_le_mul_of_nonneg_left hτ.1 (sq_nonneg lam)
    have hle2 : lam ^ 2 * τ ≤ h := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left hτ.2 (sq_nonneg lam)
    exact ⟨by dsimp only [m, h] at *; linarith, by dsimp only [m, h] at *; linarith⟩
  have hmap_l : ∀ τ ∈ Icc (-l') l', m + lam ^ 2 * τ ∈ Icc (-l) l := fun τ hτ =>
    ⟨le_trans hla (hmap τ hτ).1, le_trans (hmap τ hτ).2 hbl⟩
  have hsmooth : ContDiffOn ℝ ∞ (Function.uncurry (scaledU s m lam)) (Icc (-l') l' ×ˢ univ) := by
    let φ : ℝ × R3 → ℝ × R3 := fun p => (m + lam ^ 2 * p.1, lam • p.2)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
        (contDiff_snd.const_smul lam)
    have hmaps : MapsTo φ (Icc (-l') l' ×ˢ univ) (Icc (-l) l ×ˢ univ) := fun p hp =>
      ⟨hmap_l p.1 hp.1, mem_univ _⟩
    have hcomp : ContDiffOn ℝ ∞ (Function.uncurry s.u ∘ φ) (Icc (-l') l' ×ˢ univ) :=
      s.smooth.comp hφ_cd.contDiffOn hmaps
    have hmul := contDiffOn_const (c := ((Real.sqrt lam : ℝ) : ℂ)).mul hcomp
    exact hmul
  have hschwartz : ∀ τ ∈ Icc (-l') l', ∃ f : SchwartzMap R3 ℂ, scaledU s m lam τ = f := by
    intro τ hτ
    obtain ⟨ψ, hψ⟩ := s.schwartz (m + lam ^ 2 * τ) (hmap_l τ hτ)
    refine ⟨((Real.sqrt lam : ℝ) : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (smulEquivR3 hlam) ψ, ?_⟩
    ext x
    simp only [scaledU, hψ, SchwartzMap.smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      smulEquivR3, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul, Function.comp_apply]
  have hL10_pt : ∀ τ : ℝ, ∫ x : R3, ‖scaledU s m lam τ x‖ ^ 10 =
      lam ^ 2 * ∫ y : R3, ‖s.u (m + lam ^ 2 * τ) y‖ ^ 10 := by
    intro τ
    have hfun : (fun x : R3 => ‖scaledU s m lam τ x‖ ^ 10) =
        fun x => lam ^ 5 * ‖s.u (m + lam ^ 2 * τ) (lam • x)‖ ^ 10 := by
      ext x
      simp only [scaledU, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg lam)]
      have hsq : Real.sqrt lam ^ 10 = lam ^ 5 := by
        rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt hlam.le]
      rw [hsq]
    rw [hfun, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := volume)
        (f := fun y : R3 => ‖s.u (m + lam ^ 2 * τ) y‖ ^ 10) lam (hR := hlam.le),
      finrank_R3, smul_eq_mul, ← mul_assoc]
    congr 1; field_simp
  have hL10_loc : IntegrableOn (fun τ => ∫ x : R3, ‖scaledU s m lam τ x‖ ^ 10) (Icc (-l') l') := by
    simp_rw [hL10_pt]
    have hint_ab : IntegrableOn (fun t => ∫ y : R3, ‖s.u t y‖ ^ 10) (Icc a b) :=
      s.L10_loc.mono_set (Set.Icc_subset_Icc hla hbl)
    have hint_ind : Integrable ((Icc a b).indicator (fun t => ∫ y : R3, ‖s.u t y‖ ^ 10)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hint_ab
    have haff_ind : Integrable (fun τ : ℝ => ((Icc a b).indicator (fun t => ∫ y : R3, ‖s.u t y‖ ^ 10)) (m + lam ^ 2 * τ)) volume := by
      have h1 := hint_ind.comp_add_left m
      exact h1.comp_mul_left' (by positivity : (lam ^ 2 : ℝ) ≠ 0)
    have haff : IntegrableOn (fun τ => ∫ y : R3, ‖s.u (m + lam ^ 2 * τ) y‖ ^ 10) (Icc (-l') l') := by
      rw [← integrable_indicator_iff measurableSet_Icc]
      refine haff_ind.congr (Eventually.of_forall fun τ => ?_)
      have hiff : m + lam ^ 2 * τ ∈ Icc a b ↔ τ ∈ Icc (-l') l' := by
        constructor
        · intro ⟨h1, h2⟩
          have hl2 : 0 < lam ^ 2 := by positivity
          constructor
          · rw [neg_le]; dsimp only [l']; rw [le_div_iff₀ hl2]; dsimp only [m, h] at *; linarith
          · dsimp only [l']; rw [le_div_iff₀ hl2]; dsimp only [m, h] at *; linarith
        · intro hτ; exact hmap τ hτ
      dsimp only
      by_cases hτ : τ ∈ Icc (-l') l'
      · rw [indicator_of_mem hτ, indicator_of_mem (hiff.mpr hτ)]
      · rw [indicator_of_notMem hτ, indicator_of_notMem (mt hiff.mp hτ)]
    exact haff.const_mul (lam ^ 2)
  have hC0H1 := scale_C0H1 s hla hbl hlam hmap
  have hsol : ∀ τ ∈ Icc (-l') l', ∀ x : R3,
      Complex.I * (deriv (scaledU s m lam · x) τ) + Δ (scaledU s m lam τ) x =
        ‖scaledU s m lam τ x‖ ^ 4 * (scaledU s m lam τ x) := by
    intro τ hτ x
    have htl : m + lam ^ 2 * τ ∈ Icc (-l) l := hmap_l τ hτ
    obtain ⟨ψ, hψ⟩ := s.schwartz (m + lam ^ 2 * τ) htl
    have hC2 : ContDiff ℝ 2 (s.u (m + lam ^ 2 * τ)) := by
      rw [hψ]; exact ψ.smooth 2
    have hdt : deriv (scaledU s m lam · x) τ =
        ((Real.sqrt lam * lam ^ 2 : ℝ) : ℂ) * deriv (s.u · (lam • x)) (m + lam ^ 2 * τ) :=
      deriv_time_scaled (fun t => s.u t (lam • x)) hlam
    have hlap := laplacian_scaledU s (τ := τ) (x := x) hC2
    have hpde := s.solution (m + lam ^ 2 * τ) htl (lam • x)
    rw [hdt, hlap]
    have hnl : (‖scaledU s m lam τ x‖ ^ 4 : ℂ) * scaledU s m lam τ x =
        ((Real.sqrt lam * lam ^ 2 : ℝ) : ℂ) *
          ((‖s.u (m + lam ^ 2 * τ) (lam • x)‖ ^ 4 : ℂ) * s.u (m + lam ^ 2 * τ) (lam • x)) := by
      simp only [scaledU, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg lam), Complex.ofReal_mul, Complex.ofReal_pow]
      have hsq4 : (Real.sqrt lam : ℝ) ^ 4 = lam ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hlam.le]
      have hsq4c : ((Real.sqrt lam : ℝ) : ℂ) ^ 4 = ((lam : ℝ) : ℂ) ^ 2 := by
        exact_mod_cast hsq4
      calc ((Real.sqrt lam : ℝ) : ℂ) ^ 4 * (‖s.u (m + lam ^ 2 * τ) (lam • x)‖ : ℂ) ^ 4 *
            (((Real.sqrt lam : ℝ) : ℂ) * s.u (m + lam ^ 2 * τ) (lam • x))
          = ((lam : ℝ) : ℂ) ^ 2 * (‖s.u (m + lam ^ 2 * τ) (lam • x)‖ : ℂ) ^ 4 *
            (((Real.sqrt lam : ℝ) : ℂ) * s.u (m + lam ^ 2 * τ) (lam • x)) := by rw [hsq4c]
        _ = ((Real.sqrt lam : ℝ) : ℂ) * ((lam : ℝ) : ℂ) ^ 2 *
            ((‖s.u (m + lam ^ 2 * τ) (lam • x)‖ : ℂ) ^ 4 * s.u (m + lam ^ 2 * τ) (lam • x)) := by ring
    rw [hnl, ← hpde]
    ring
  exact ⟨hl'_pos, ⟨scaledU s m lam, hsmooth, hschwartz, hL10_loc, hC0H1, hsol⟩, rfl⟩

lemma L10_scaledU {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {a b lam : ℝ} (hab : a < b) (hlam : 0 < lam) :
    let m : ℝ := (a + b) / 2
    let h : ℝ := (b - a) / 2
    let l' : ℝ := h / lam ^ 2
    NLSCritical.L10_local l' (scaledU s m lam) = ∫ t in Icc a b, ∫ y : R3, ‖s.u t y‖ ^ 10 := by
  intro m h l'
  unfold NLSCritical.L10_local
  have hL10_pt : ∀ τ : ℝ, ∫ x : R3, ‖scaledU s m lam τ x‖ ^ 10 =
      lam ^ 2 * ∫ y : R3, ‖s.u (m + lam ^ 2 * τ) y‖ ^ 10 := by
    intro τ
    have hfun : (fun x : R3 => ‖scaledU s m lam τ x‖ ^ 10) =
        fun x => lam ^ 5 * ‖s.u (m + lam ^ 2 * τ) (lam • x)‖ ^ 10 := by
      ext x
      simp only [scaledU, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg lam)]
      have hsq : Real.sqrt lam ^ 10 = lam ^ 5 := by
        rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt hlam.le]
      rw [hsq]
    rw [hfun, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := volume)
        (f := fun y : R3 => ‖s.u (m + lam ^ 2 * τ) y‖ ^ 10) lam (hR := hlam.le),
      finrank_R3, smul_eq_mul, ← mul_assoc]
    congr 1; field_simp
  simp_rw [hL10_pt, integral_const_mul]
  have hchg := Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure ℝ)) (f := fun t : ℝ => ∫ y : R3, ‖s.u (m + t) y‖ ^ 10)
    (R := lam ^ 2) (s := Icc (-l') l') (by positivity)
  simp only [Module.finrank_self, pow_one, smul_eq_mul] at hchg
  have hsmul_Icc : (lam ^ 2 : ℝ) • Icc (-l') l' = Icc (-h) h := by
    ext t
    rw [mem_smul_set_iff_inv_smul_mem₀ (by positivity : (lam ^ 2 : ℝ) ≠ 0)]
    simp only [smul_eq_mul, mem_Icc]
    have hl2 : 0 < lam ^ 2 := by positivity
    constructor
    · intro ⟨h1, h2⟩
      have h1' : -(lam ^ 2 * l') ≤ t := by
        have := mul_le_mul_of_nonneg_left h1 hl2.le
        rw [← mul_assoc, mul_inv_cancel₀ hl2.ne', one_mul] at this
        linarith
      have h2' : t ≤ lam ^ 2 * l' := by
        have := mul_le_mul_of_nonneg_left h2 hl2.le
        rw [← mul_assoc, mul_inv_cancel₀ hl2.ne', one_mul] at this
        exact this
      have hhl' : lam ^ 2 * l' = h := by dsimp only [l']; field_simp
      exact ⟨by linarith, by linarith⟩
    · intro ⟨h1, h2⟩
      have hhl' : lam ^ 2 * l' = h := by dsimp only [l']; field_simp
      constructor
      · rw [neg_le, ← div_eq_inv_mul, ← neg_div, div_le_iff₀ hl2]; linarith
      · rw [← div_eq_inv_mul, div_le_iff₀ hl2]; linarith
  rw [hchg, hsmul_Icc, ← mul_assoc, mul_inv_cancel₀ (by positivity : (lam ^ 2 : ℝ) ≠ 0), one_mul]
  have hh_le : -h ≤ h := by dsimp only [h]; linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hh_le,
    intervalIntegral.integral_comp_add_left (fun t => ∫ y : R3, ‖s.u t y‖ ^ 10) m,
    intervalIntegral.integral_of_le (by dsimp only [m, h]; linarith),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have ha : m + -h = a := by dsimp only [m, h]; ring
  have hb : m + h = b := by dsimp only [m, h]; ring
  rw [ha, hb]

lemma energy_scaledU {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {m lam τ : ℝ} (hlam : 0 < lam)
    (hdiff : ∀ y : R3, DifferentiableAt ℝ (s.u (m + lam ^ 2 * τ)) y) :
    NLSCritical.energy (scaledU s m lam τ) = NLSCritical.energy (s.u (m + lam ^ 2 * τ)) := by
  unfold NLSCritical.energy
  have hfun : (fun x : R3 => (1 / 2 : ℝ) *
      (∑ j : Fin 3, ‖fderiv ℝ (scaledU s m lam τ) x (EuclideanSpace.single j 1)‖ ^ 2) +
      (1 / 6 : ℝ) * ‖scaledU s m lam τ x‖ ^ 6) =
      fun x : R3 => lam ^ 3 *
        ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (s.u (m + lam ^ 2 * τ)) (lam • x) (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6 : ℝ) * ‖s.u (m + lam ^ 2 * τ) (lam • x)‖ ^ 6) := by
    ext x
    have hgrad : ∀ j : Fin 3,
        ‖fderiv ℝ (scaledU s m lam τ) x (EuclideanSpace.single j 1)‖ ^ 2 =
          lam ^ 3 * ‖fderiv ℝ (s.u (m + lam ^ 2 * τ)) (lam • x) (EuclideanSpace.single j 1)‖ ^ 2 := by
      intro j
      change ‖fderiv ℝ (scaledU s m lam τ) x (e3 j)‖ ^ 2 = _
      rw [fderiv_scaledU_apply s (hdiff (lam • x)), norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt lam * lam),
        mul_pow, Real.sq_sqrt hlam.le]
      change _ = lam ^ 3 * ‖fderiv ℝ (s.u (m + lam ^ 2 * τ)) (lam • x) (e3 j)‖ ^ 2
      ring
    have hpot : ‖scaledU s m lam τ x‖ ^ 6 = lam ^ 3 * ‖s.u (m + lam ^ 2 * τ) (lam • x)‖ ^ 6 := by
      simp only [scaledU, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg lam)]
      have hsq : Real.sqrt lam ^ 6 = lam ^ 3 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hlam.le]
      rw [hsq]
    simp_rw [hgrad, ← Finset.mul_sum, hpot]
    ring
  rw [hfun, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := volume)
      (f := fun y : R3 => (1 / 2 : ℝ) *
        (∑ j : Fin 3, ‖fderiv ℝ (s.u (m + lam ^ 2 * τ)) y (EuclideanSpace.single j 1)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖s.u (m + lam ^ 2 * τ) y‖ ^ 6) lam (hR := hlam.le),
    finrank_R3, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity : (lam ^ 3 : ℝ) ≠ 0), one_mul]

lemma phys_tail_scaledU {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {m lam τ r : ℝ} {x0 : R3} (hlam : 0 < lam)
    (hdiff : ∀ y : R3, DifferentiableAt ℝ (s.u (m + lam ^ 2 * τ)) y) :
    ∫ y in {y : R3 | r / lam ≤ ‖y - lam⁻¹ • x0‖},
      ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (scaledU s m lam τ) y (EuclideanSpace.single j 1)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖scaledU s m lam τ y‖ ^ 6) =
    ∫ z in {z : R3 | r ≤ ‖z - x0‖},
      ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (s.u (m + lam ^ 2 * τ)) z (EuclideanSpace.single j 1)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖s.u (m + lam ^ 2 * τ) z‖ ^ 6) := by
  have hfun : (fun y : R3 => (1 / 2 : ℝ) *
      (∑ j : Fin 3, ‖fderiv ℝ (scaledU s m lam τ) y (EuclideanSpace.single j 1)‖ ^ 2) +
      (1 / 6 : ℝ) * ‖scaledU s m lam τ y‖ ^ 6) =
      fun y : R3 => lam ^ 3 *
        ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (s.u (m + lam ^ 2 * τ)) (lam • y) (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6 : ℝ) * ‖s.u (m + lam ^ 2 * τ) (lam • y)‖ ^ 6) := by
    ext y
    have hgrad : ∀ j : Fin 3,
        ‖fderiv ℝ (scaledU s m lam τ) y (EuclideanSpace.single j 1)‖ ^ 2 =
          lam ^ 3 * ‖fderiv ℝ (s.u (m + lam ^ 2 * τ)) (lam • y) (EuclideanSpace.single j 1)‖ ^ 2 := by
      intro j
      change ‖fderiv ℝ (scaledU s m lam τ) y (e3 j)‖ ^ 2 = _
      rw [fderiv_scaledU_apply s (hdiff (lam • y)), norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt lam * lam),
        mul_pow, Real.sq_sqrt hlam.le]
      change _ = lam ^ 3 * ‖fderiv ℝ (s.u (m + lam ^ 2 * τ)) (lam • y) (e3 j)‖ ^ 2
      ring
    have hpot : ‖scaledU s m lam τ y‖ ^ 6 = lam ^ 3 * ‖s.u (m + lam ^ 2 * τ) (lam • y)‖ ^ 6 := by
      simp only [scaledU, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg lam)]
      have hsq : Real.sqrt lam ^ 6 = lam ^ 3 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hlam.le]
      rw [hsq]
    simp_rw [hgrad, ← Finset.mul_sum, hpot]; ring
  rw [hfun, integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos (μ := volume)
      (f := fun z : R3 => (1 / 2 : ℝ) *
        (∑ j : Fin 3, ‖fderiv ℝ (s.u (m + lam ^ 2 * τ)) z (EuclideanSpace.single j 1)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖s.u (m + lam ^ 2 * τ) z‖ ^ 6)
      (s := {y : R3 | r / lam ≤ ‖y - lam⁻¹ • x0‖}) hlam,
    finrank_R3, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity : (lam ^ 3 : ℝ) ≠ 0), one_mul]
  congr 2; ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hlam.ne']
  simp only [mem_setOf_eq]
  have hnorm : ‖lam⁻¹ • z - lam⁻¹ • x0‖ = lam⁻¹ * ‖z - x0‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
  rw [hnorm, div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hlam)]

lemma fourier_scaledU {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {m lam τ : ℝ} (hlam : 0 < lam) (ξ : R3) :
    FourierTransform.fourier (scaledU s m lam τ) ξ =
      ((Real.sqrt lam * (lam ^ 3)⁻¹ : ℝ) : ℂ) *
        FourierTransform.fourier (s.u (m + lam ^ 2 * τ)) (lam⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hfun : (fun x : R3 => Real.fourierChar (-(inner ℝ x ξ)) • scaledU s m lam τ x) =
      fun x : R3 => ((Real.sqrt lam : ℝ) : ℂ) *
        (Real.fourierChar (-(inner ℝ (lam • x) (lam⁻¹ • ξ))) • s.u (m + lam ^ 2 * τ) (lam • x)) := by
    ext x
    have hinner : inner ℝ (lam • x) (lam⁻¹ • ξ) = inner ℝ x ξ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    rw [hinner]
    simp only [scaledU, Circle.smul_def, smul_eq_mul]
    ring
  rw [hfun, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := volume)
      (f := fun y : R3 => Real.fourierChar (-(inner ℝ y (lam⁻¹ • ξ))) • s.u (m + lam ^ 2 * τ) y)
      lam (hR := hlam.le), finrank_R3]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

lemma freq_tail_scaledU {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {m lam τ r1 r2 : ℝ} (hlam : 0 < lam) :
    ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ lam * r1 ∨ lam * r2 ≤ ‖ξ‖},
      ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (scaledU s m lam τ) ξ‖ ^ 2 =
    ∫ ζ in {ζ : R3 | ‖ζ‖ ≤ r1 ∨ r2 ≤ ‖ζ‖},
      ‖ζ‖ ^ 2 * ‖FourierTransform.fourier (s.u (m + lam ^ 2 * τ)) ζ‖ ^ 2 := by
  have hfun : (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (scaledU s m lam τ) ξ‖ ^ 2) =
      fun ξ : R3 => (lam ^ 3)⁻¹ *
        (‖lam⁻¹ • ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u (m + lam ^ 2 * τ)) (lam⁻¹ • ξ)‖ ^ 2) := by
    ext ξ
    rw [fourier_scaledU s hlam ξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt lam * (lam ^ 3)⁻¹),
      mul_pow, Real.sq_sqrt hlam.le, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam),
      mul_pow]
    field_simp
  rw [hfun, integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos (μ := volume)
      (f := fun ζ : R3 => ‖ζ‖ ^ 2 * ‖FourierTransform.fourier (s.u (m + lam ^ 2 * τ)) ζ‖ ^ 2)
      (s := {ξ : R3 | ‖ξ‖ ≤ lam * r1 ∨ lam * r2 ≤ ‖ξ‖}) (inv_pos.mpr hlam),
    finrank_R3, inv_pow, inv_inv, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity : (lam ^ 3 : ℝ) ≠ 0),
    one_mul]
  congr 2; ext ζ
  rw [mem_smul_set_iff_inv_smul_mem₀ (inv_pos.mpr hlam).ne', inv_inv]
  simp only [mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hlam,
    mul_le_mul_iff_right₀ hlam]


end OMA.ScaleRescale3D


/-
Leaf 10 (`Cascade.H2.R1.H1`):
- Spatial translation of `LocalSchwartzSolution` (`shiftU`, `shiftedSolution_exists`).
- Smooth radial bump `bumpM M` (`= 1` on `‖y‖ ≤ M`, `= 0` on `‖y‖ ≥ 2M`) and `H¹` tail bound `O(η + η^(1/3))`.
- Uniform Lipschitz bound on `fourier (bumpM M · g_k)`.
- Cantor diagonal extraction on a countable dense subset `D ⊆ R3` + `CompleteSpace (Lp ℂ 2 volume)`.
- Final proof of `OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1`.
-/

namespace OMA.CascadeH2H1

open Set Filter Topology MeasureTheory FourierTransform Real Complex Function Metric NLSCritical
open OMA.Energy3D
open scoped ENNReal NNReal BigOperators ContDiff Laplacian Pointwise

/- ### Section 1: Spatial Translation of `LocalSchwartzSolution` -/

noncomputable def shiftU {l : ℝ} (s : LocalSchwartzSolution l) (x₀ : R3) : ℝ → R3 → ℂ :=
  fun τ x => s.u τ (x + x₀)

lemma fderiv_shiftU {l : ℝ} (s : LocalSchwartzSolution l) (x₀ : R3) {τ : ℝ} {x : R3}
    (hdiff : DifferentiableAt ℝ (s.u τ) (x + x₀)) :
    fderiv ℝ (shiftU s x₀ τ) x = fderiv ℝ (s.u τ) (x + x₀) := by
  have h1 : HasFDerivAt (fun y : R3 => y + x₀) (ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).add_const x₀
  have h2 : HasFDerivAt (shiftU s x₀ τ) ((fderiv ℝ (s.u τ) (x + x₀)).comp (ContinuousLinearMap.id ℝ R3)) x :=
    hdiff.hasFDerivAt.comp x h1
  simpa using h2.fderiv

lemma pdc_shiftU {l : ℝ} (s : LocalSchwartzSolution l) (x₀ : R3) {τ : ℝ} {x : R3} (j : Fin 3)
    (hdiff : DifferentiableAt ℝ (s.u τ) (x + x₀)) :
    pdc j (shiftU s x₀ τ) x = pdc j (s.u τ) (x + x₀) := by
  unfold pdc; rw [fderiv_shiftU s x₀ hdiff]

lemma laplacian_shiftU {l : ℝ} (s : LocalSchwartzSolution l) (x₀ : R3) {τ : ℝ} {x : R3}
    (hC2 : ContDiff ℝ 2 (s.u τ)) :
    Δ (shiftU s x₀ τ) x = Δ (s.u τ) (x + x₀) := by
  have hC2_sh : ContDiff ℝ 2 (shiftU s x₀ τ) := hC2.comp (contDiff_id.add contDiff_const)
  rw [laplacian_eq_sum_pdc hC2_sh x, laplacian_eq_sum_pdc hC2 (x + x₀)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : pdc j (shiftU s x₀ τ) = fun y => pdc j (s.u τ) (y + x₀) :=
    funext fun y => pdc_shiftU s x₀ j (hC2.differentiable (by norm_num) (y + x₀))
  rw [h1]
  have hd1 : DifferentiableAt ℝ (pdc j (s.u τ)) (x + x₀) := by
    have hcd1 : ContDiff ℝ 1 (pdc j (s.u τ)) := (hC2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact hcd1.differentiable (by norm_num) (x + x₀)
  have h1' : HasFDerivAt (fun y : R3 => y + x₀) (ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).add_const x₀
  have h2 : HasFDerivAt ((pdc j (s.u τ)) ∘ fun y : R3 => y + x₀)
      ((fderiv ℝ (pdc j (s.u τ)) (x + x₀)).comp (ContinuousLinearMap.id ℝ R3)) x :=
    hd1.hasFDerivAt.comp x h1'
  change fderiv ℝ ((pdc j (s.u τ)) ∘ fun y : R3 => y + x₀) x (e3 j) = _
  rw [h2.fderiv]; rfl

lemma schwartz_comp_add_right (ψ : SchwartzMap R3 ℂ) (x₀ : R3) :
    ∃ φ : SchwartzMap R3 ℂ, (φ : R3 → ℂ) = fun x => ψ (x + x₀) := by
  have htg : Function.HasTemperateGrowth (fun x : R3 => x + x₀) :=
    Function.HasTemperateGrowth.id.add (Function.HasTemperateGrowth.const x₀)
  have hbd : ∃ k : ℕ, ∃ C : ℝ, ∀ x : R3, ‖x‖ ≤ C * (1 + ‖x + x₀‖) ^ k :=
    ⟨1, 1 + ‖x₀‖, fun x => by
      have h1 : ‖x‖ ≤ ‖x + x₀‖ + ‖x₀‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (x + x₀) x₀
      rw [pow_one]; nlinarith [norm_nonneg x₀, norm_nonneg (x + x₀)]⟩
  refine ⟨SchwartzMap.compCLM ℂ htg hbd ψ, ?_⟩
  ext x; rfl

set_option maxHeartbeats 600000 in
lemma shiftedSolution_exists {l : ℝ} (s : LocalSchwartzSolution l) (x₀ : R3) :
    ∃ s' : LocalSchwartzSolution l, s'.u = shiftU s x₀ := by
  have hsmooth : ContDiffOn ℝ ∞ (Function.uncurry (shiftU s x₀)) (Icc (-l) l ×ˢ univ) :=
    s.smooth.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hschwartz : ∀ τ ∈ Icc (-l) l, ∃ f : SchwartzMap R3 ℂ, shiftU s x₀ τ = f := fun τ hτ => by
    obtain ⟨ψ, hψ⟩ := s.schwartz τ hτ
    obtain ⟨φ, hφ⟩ := schwartz_comp_add_right ψ x₀
    exact ⟨φ, by ext x; dsimp only [shiftU]; rw [hφ, hψ]⟩
  have hL10_loc : IntegrableOn (fun τ => ∫ x : R3, ‖shiftU s x₀ τ x‖ ^ 10) (Icc (-l) l) := by
    have heq : (fun τ => ∫ x : R3, ‖shiftU s x₀ τ x‖ ^ 10) = fun τ => ∫ x : R3, ‖s.u τ x‖ ^ 10 :=
      funext fun τ => integral_add_right_eq_self (fun y : R3 => ‖s.u τ y‖ ^ 10) x₀
    rw [heq]; exact s.L10_loc
  have hC0H1 : ∃ v' : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ),
      ∀ τ ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (shiftU s x₀ τ) x = v' τ x := by
    obtain ⟨v, hv⟩ := s.C0H1
    have hmp : MeasurePreserving (fun x : R3 => x + x₀) volume volume := measurePreserving_add_right volume x₀
    let shOp : (R3 →₂[volume] (R3 →L[ℝ] ℂ)) →+ (R3 →₂[volume] (R3 →L[ℝ] ℂ)) :=
      Lp.compMeasurePreserving (fun x : R3 => x + x₀) hmp
    have hsh_cont : Continuous shOp := (Lp.isometry_compMeasurePreserving (E := R3 →L[ℝ] ℂ) (p := 2) hmp).continuous
    refine ⟨⟨fun τ => shOp (v τ), hsh_cont.comp v.continuous⟩, fun τ hτ => ?_⟩
    obtain ⟨ψ, hψ⟩ := s.schwartz τ hτ
    filter_upwards [hmp.quasiMeasurePreserving.ae (hv τ hτ), Lp.coeFn_compMeasurePreserving (v τ) hmp] with x hx1 hx2
    change fderiv ℝ (shiftU s x₀ τ) x = (shOp (v τ) : R3 → R3 →L[ℝ] ℂ) x
    rw [hx2, Function.comp_apply, fderiv_shiftU s x₀ (by rw [hψ]; exact ψ.differentiableAt), hx1]
  have hsol : ∀ τ ∈ Icc (-l) l, ∀ x : R3,
      Complex.I * (deriv (shiftU s x₀ · x) τ) + Δ (shiftU s x₀ τ) x =
        ‖shiftU s x₀ τ x‖ ^ 4 * shiftU s x₀ τ x := fun τ hτ x => by
    obtain ⟨ψ, hψ⟩ := s.schwartz τ hτ
    rw [laplacian_shiftU s x₀ (by rw [hψ]; exact ψ.smooth 2)]
    exact s.solution τ hτ (x + x₀)
  exact ⟨⟨shiftU s x₀, hsmooth, hschwartz, hL10_loc, hC0H1, hsol⟩, rfl⟩

lemma energy_shiftU {l : ℝ} (s : LocalSchwartzSolution l) (x₀ : R3) {τ : ℝ}
    (hdiff : ∀ y : R3, DifferentiableAt ℝ (s.u τ) y) :
    energy (shiftU s x₀ τ) = energy (s.u τ) := by
  unfold energy
  have hfun : (fun x : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (shiftU s x₀ τ) x (EuclideanSpace.single j 1)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖shiftU s x₀ τ x‖ ^ 6) =
      fun x => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (s.u τ) (x + x₀) (EuclideanSpace.single j 1)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖s.u τ (x + x₀)‖ ^ 6 := by
    ext x; simp_rw [fderiv_shiftU s x₀ (hdiff (x + x₀))]; rfl
  rw [hfun]
  exact integral_add_right_eq_self (fun y : R3 => (1 / 2 : ℝ) *
    (∑ j : Fin 3, ‖fderiv ℝ (s.u τ) y (EuclideanSpace.single j 1)‖ ^ 2) + (1 / 6 : ℝ) * ‖s.u τ y‖ ^ 6) x₀

lemma norm_fourier_shiftU {l : ℝ} (s : LocalSchwartzSolution l) (x₀ : R3) (τ : ℝ) (ξ : R3) :
    ‖fourier (shiftU s x₀ τ) ξ‖ = ‖fourier (s.u τ) ξ‖ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h1 : (fun x : R3 => Real.fourierChar (-(inner ℝ x ξ)) • shiftU s x₀ τ x) =
      fun x => (Real.fourierChar (inner ℝ x₀ ξ) : ℂ) * (Real.fourierChar (-(inner ℝ (x + x₀) ξ)) • s.u τ (x + x₀)) := by
    ext x
    simp only [shiftU, Circle.smul_def, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul, inner_add_left]
    congr 2; ring
  rw [h1, integral_const_mul,
    integral_add_right_eq_self (fun y : R3 => Real.fourierChar (-(inner ℝ y ξ)) • s.u τ y) x₀,
    norm_mul, Circle.norm_coe, one_mul]

lemma phys_tail_shiftU {l : ℝ} (s : LocalSchwartzSolution l) (x₀ : R3) {τ r : ℝ} {x₁ : R3}
    (hdiff : ∀ y : R3, DifferentiableAt ℝ (s.u τ) y) :
    ∫ y in {y : R3 | r ≤ ‖y - (x₁ - x₀)‖},
      ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (shiftU s x₀ τ) y (EuclideanSpace.single j 1)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖shiftU s x₀ τ y‖ ^ 6) =
    ∫ z in {z : R3 | r ≤ ‖z - x₁‖},
      ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (s.u τ) z (EuclideanSpace.single j 1)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖s.u τ z‖ ^ 6) := by
  have hmp : MeasurePreserving (fun y : R3 => y + x₀) volume volume := measurePreserving_add_right volume x₀
  have hm1 : MeasurableSet {y : R3 | r ≤ ‖y - (x₁ - x₀)‖} :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hm2 : MeasurableSet {z : R3 | r ≤ ‖z - x₁‖} :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  rw [← integral_indicator hm1, ← integral_indicator hm2]
  conv_rhs => rw [← hmp.integral_comp (measurableEmbedding_addRight x₀)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hiff : y ∈ {y : R3 | r ≤ ‖y - (x₁ - x₀)‖} ↔ y + x₀ ∈ {z : R3 | r ≤ ‖z - x₁‖} := by
    simp only [mem_setOf_eq, show y + x₀ - x₁ = y - (x₁ - x₀) by abel]
  by_cases hy : y ∈ {y : R3 | r ≤ ‖y - (x₁ - x₀)‖}
  · dsimp only; rw [indicator_of_mem hy, indicator_of_mem (hiff.mp hy)]
    simp_rw [fderiv_shiftU s x₀ (hdiff (y + x₀))]; rfl
  · dsimp only; rw [indicator_of_notMem hy, indicator_of_notMem (mt hiff.mpr hy)]

/- ### Section 2: Smooth Radial Bump `bumpM`, `H¹` Tail Bound, and Uniform Lipschitzness of `fourier (bumpM M · g)` -/

noncomputable def bumpM (M : ℝ) (y : R3) : ℝ :=
  Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)

lemma bumpM_bounds {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ ∞ (bumpM M) ∧
    (∀ y : R3, 0 ≤ bumpM M y ∧ bumpM M y ≤ 1) ∧
    (∀ y : R3, ‖y‖ ≤ M → bumpM M y = 1) ∧
    (∀ y : R3, 2 * M ≤ ‖y‖ → bumpM M y = 0) ∧
    HasCompactSupport (bumpM M) ∧
    ∃ C_b > (0 : ℝ), ∀ j : Fin 3, ∀ y : R3, |pd j (bumpM M) y| ≤ C_b / M := by
  have hcd : ContDiff ℝ ∞ (bumpM M) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const (M ^ 2)))
  have h01 : ∀ y : R3, 0 ≤ bumpM M y ∧ bumpM M y ≤ 1 := fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hone : ∀ y : R3, ‖y‖ ≤ M → bumpM M y = 1 := fun y hy => by
    unfold bumpM
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : ‖y‖ ^ 2 / M ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hM)).mpr (pow_le_pow_left₀ (norm_nonneg _) hy 2)
    linarith
  have hzero : ∀ y : R3, 2 * M ≤ ‖y‖ → bumpM M y = 0 := fun y hy => by
    unfold bumpM
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 : 4 * M ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have h2 : 4 ≤ ‖y‖ ^ 2 / M ^ 2 := (le_div_iff₀ (sq_pos_of_pos hM)).mpr h1
    linarith
  have hcs : HasCompactSupport (bumpM M) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * M)) fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
      exact hy (hzero y hgt.le)
  -- Uniform bound on `deriv Real.smoothTransition` on `Icc 0 1` (zero outside `(0, 1)`!)
  obtain ⟨C_st, hCst⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl).continuousOn
  set C_b : ℝ := 4 * max C_st 1
  have hCb_pos : 0 < C_b := by positivity
  have hderiv_st : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ max C_st 1 := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simpa [Real.norm_eq_abs] using (hCst t ht).trans (le_max_left _ _)
    · have h0 : deriv Real.smoothTransition t = 0 := by
        rcases lt_or_ge t 0 with hlt | hge
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
          rw [hev.deriv_eq, deriv_const]
        · have hgt : 1 < t := lt_of_not_ge fun hle => ht ⟨hge, hle⟩
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs)
          rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; positivity
  refine ⟨hcd, h01, hone, hzero, hcs, C_b, hCb_pos, fun j y => ?_⟩
  by_cases hy : 2 * M < ‖y‖
  · have hev : bumpM M =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_lt continuous_const continuous_norm |>.mem_nhds hy)
        fun z hz => hzero z (le_of_lt hz)
    have hf0 : fderiv ℝ (bumpM M) y = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    unfold pd; rw [hf0, ContinuousLinearMap.zero_apply, abs_zero]; positivity
  · push Not at hy
    have hd_sq : HasFDerivAt (fun z : R3 => 2 - ‖z‖ ^ 2 / M ^ 2)
        ((-(2 / M ^ 2)) • (innerSL ℝ y)) y := by
      have h1 : HasFDerivAt (fun z : R3 => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
        simpa [two_smul] using (hasStrictFDerivAt_norm_sq y).hasFDerivAt
      have h2 := (h1.const_smul (M ^ 2)⁻¹).const_sub 2
      have hfun : (fun x : R3 => 2 - ((M ^ 2)⁻¹ • fun z : R3 => ‖z‖ ^ 2) x) = fun z => 2 - ‖z‖ ^ 2 / M ^ 2 :=
        funext fun z => by simp [div_eq_inv_mul]
      rw [hfun] at h2
      have heq2 : (-(2 / M ^ 2)) • innerSL ℝ y = -((M ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ y)) := by
        ext v; simp; ring
      exact heq2 ▸ h2
    have hd_b : HasFDerivAt (bumpM M)
        ((deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)) • ((-(2 / M ^ 2)) • innerSL ℝ y)) y := by
      have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)) (2 - ‖y‖ ^ 2 / M ^ 2) :=
        ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable one_ne_zero _).hasDerivAt
      exact hst.comp_hasFDerivAt y hd_sq
    unfold pd; rw [hd_b.fderiv]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos hM)]
    have hin : |inner ℝ y (e3 j)| ≤ 2 * M := by
      calc |inner ℝ y (e3 j)| ≤ ‖y‖ * ‖e3 j‖ := abs_real_inner_le_norm y (e3 j)
        _ = ‖y‖ := by rw [norm_e3, mul_one]
        _ ≤ 2 * M := hy
    calc |deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)| * (2 / M ^ 2 * |inner ℝ y (e3 j)|)
        ≤ max C_st 1 * (2 / M ^ 2 * (2 * M)) :=
          mul_le_mul (hderiv_st _) (mul_le_mul_of_nonneg_left hin (by positivity)) (by positivity) (by positivity)
      _ = C_b / M := by dsimp only [C_b]; field_simp [hM.ne']; ring

/-- Elementary Hölder `L^6 + L^3` on `closedBall 0 (2M)`: `∫_{M ≤ ‖y‖ ≤ 2M} ‖g y‖^2 ≤ C_3 * M^2 * (∫_{‖y‖ ≥ M} ‖g y‖^6)^(1/3)`. -/
lemma l2_annulus_le_l6_tail (g : SchwartzMap R3 ℂ) {M : ℝ} (hM : 0 < M) :
    let V1 : ℝ := (volume (Metric.closedBall (0 : R3) 1)).toReal
    ∫ y in {y : R3 | M ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * M}, ‖(g : R3 → ℂ) y‖ ^ 2 ≤
      ((8 * V1) ^ (2 / 3 : ℝ) * M ^ 2) * (∫ y in {y : R3 | M ≤ ‖y‖}, ‖(g : R3 → ℂ) y‖ ^ 6) ^ (1 / 3 : ℝ) := by
  intro V1
  set A : Set R3 := {y : R3 | M ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * M}
  have hA_m : MeasurableSet A :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hA_sub_ball : A ⊆ Metric.closedBall (0 : R3) (2 * M) := fun y hy => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
  have hA_sub_out : A ⊆ {y : R3 | M ≤ ‖y‖} := fun _ hy => hy.1
  have hb1 : volume (Metric.closedBall (0 : R3) 1) = volume (Metric.ball (0 : R3) 1) := by
    have h := Measure.addHaar_closedBall (μ := (volume : Measure R3)) (0 : R3) (r := 1) zero_le_one
    simpa [R3] using h
  have hvol_ball : volume (Metric.closedBall (0 : R3) (2 * M)) = ENNReal.ofReal ((2 * M) ^ 3 * V1) := by
    have h1 := Measure.addHaar_closedBall (μ := (volume : Measure R3)) (0 : R3) (r := 2 * M) (by positivity)
    rw [show Module.finrank ℝ R3 = 3 by simp [R3], ← hb1] at h1
    rw [h1, ← ENNReal.ofReal_toReal (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne,
      ← ENNReal.ofReal_mul (by positivity)]
  have hvol_A : (volume A).toReal ≤ 8 * V1 * M ^ 3 := by
    have hle : volume A ≤ volume (Metric.closedBall (0 : R3) (2 * M)) := measure_mono hA_sub_ball
    rw [hvol_ball] at hle
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    linarith [show (2 * M) ^ 3 * V1 = 8 * V1 * M ^ 3 by ring]
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  set I6 : ℝ := ∫ y in {y : R3 | M ≤ ‖y‖}, ‖(g : R3 → ℂ) y‖ ^ 6
  have hI6_nn : 0 ≤ I6 := setIntegral_nonneg (measurableSet_le measurable_const continuous_norm.measurable) fun _ _ => by positivity
  have h2_int : IntegrableOn (fun y : R3 => ‖(g : R3 → ℂ) y‖ ^ 2) A volume :=
    (schwartz_integrable_pow g 2 (by norm_num)).integrableOn
  have h6_int : IntegrableOn (fun y : R3 => ‖(g : R3 → ℂ) y‖ ^ 6) A volume :=
    (schwartz_integrable_pow g 6 (by norm_num)).integrableOn
  -- Pointwise Young: `∀ t > 0, x^2 ≤ (1/3) t^(-2) x^6 + (2/3) t` (choose optimal `t`!)
  by_cases hI6_0 : I6 = 0
  · have h6A : ∫ y in A, ‖(g : R3 → ℂ) y‖ ^ 6 = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg hA_m fun _ _ => by positivity)
      rw [← hI6_0]
      exact setIntegral_mono_set (schwartz_integrable_pow g 6 (by norm_num)).integrableOn
        (ae_of_all _ fun _ => by positivity) (Eventually.of_forall hA_sub_out)
    have hzero_ae : ∀ᵐ y ∂(volume.restrict A), ‖(g : R3 → ℂ) y‖ ^ 6 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => by positivity) h6_int).mp h6A
    have h2_zero : ∫ y in A, ‖(g : R3 → ℂ) y‖ ^ 2 = 0 := by
      refine integral_eq_zero_of_ae (hzero_ae.mono fun y hy => ?_)
      have h0 : ‖(g : R3 → ℂ) y‖ = 0 := eq_zero_of_pow_eq_zero hy
      simp [h0]
    rw [h2_zero, hI6_0, Real.zero_rpow (by norm_num), mul_zero]
  · have hI6_pos : 0 < I6 := lt_of_le_of_ne hI6_nn (Ne.symm hI6_0)
    have hV1_pos : 0 < V1 := by
      have hne : volume (Metric.closedBall (0 : R3) 1) ≠ 0 :=
        (Metric.measure_ball_pos volume (0 : R3) one_pos).ne' |> fun h => ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : R3) one_pos) (measure_mono Metric.ball_subset_closedBall))
      exact ENNReal.toReal_pos hne (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne
    set t : ℝ := (I6 / (8 * V1 * M ^ 3)) ^ (1 / 3 : ℝ)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
    have hyoung : ∀ y : R3, ‖(g : R3 → ℂ) y‖ ^ 2 ≤ (1 / 3) * t ^ (-2 : ℤ) * ‖(g : R3 → ℂ) y‖ ^ 6 + (2 / 3) * t := fun y => by
      set u : ℝ := ‖(g : R3 → ℂ) y‖ ^ 2 / t
      have hu_nn : 0 ≤ u := by positivity
      have hcube : u ≤ (1 / 3) * u ^ 3 + (2 / 3) := by
        have hfac : u ^ 3 - 3 * u + 2 = (u - 1) ^ 2 * (u + 2) := by ring
        have hnn : 0 ≤ (u - 1) ^ 2 * (u + 2) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcube ht_pos.le
      have hl : u * t = ‖(g : R3 → ℂ) y‖ ^ 2 := by dsimp only [u]; field_simp [ht_pos.ne']
      have hr : ((1 / 3) * u ^ 3 + 2 / 3) * t = (1 / 3) * t ^ (-2 : ℤ) * ‖(g : R3 → ℂ) y‖ ^ 6 + (2 / 3) * t := by
        dsimp only [u]; rw [zpow_neg, zpow_ofNat]; field_simp [ht_pos.ne']
      linarith
    have hvolA_ne : volume A ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hA_sub_ball) (measure_closedBall_lt_top (μ := (volume : Measure R3))))
    have hmono := setIntegral_mono_on h2_int ((h6_int.const_mul _).add (integrableOn_const (C := (2 / 3) * t) (hs := hvolA_ne))) hA_m fun y _ => hyoung y
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (h6_int.const_mul _) (integrableOn_const (C := (2 / 3) * t) (hs := hvolA_ne)), integral_const_mul,
      setIntegral_const, smul_eq_mul, Measure.real] at hmono
    have h6_le : ∫ y in A, ‖(g : R3 → ℂ) y‖ ^ 6 ≤ I6 :=
      setIntegral_mono_set (schwartz_integrable_pow g 6 (by norm_num)).integrableOn
        (ae_of_all _ fun _ => by positivity) (Eventually.of_forall hA_sub_out)
    have hcomb : ∫ y in A, ‖(g : R3 → ℂ) y‖ ^ 2 ≤ (1 / 3) * t ^ (-2 : ℤ) * I6 + (2 / 3) * (8 * V1 * M ^ 3) * t := by
      have h1 := mul_le_mul_of_nonneg_left h6_le (by positivity : (0 : ℝ) ≤ (1 / 3) * t ^ (-2 : ℤ))
      have h2 := mul_le_mul_of_nonneg_right hvol_A (by positivity : (0 : ℝ) ≤ (2 / 3) * t)
      linarith
    refine hcomb.trans_eq ?_
    have ht3 : t ^ (3 : ℝ) = I6 / (8 * V1 * M ^ 3) := by
      dsimp only [t]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have ht3n : t ^ 3 = I6 / (8 * V1 * M ^ 3) := by rw [← Real.rpow_natCast]; exact ht3
    have hterm1 : t ^ (-2 : ℤ) * I6 = (8 * V1 * M ^ 3) * t := by
      rw [zpow_neg, zpow_ofNat]
      have h1 : I6 = (8 * V1 * M ^ 3) * t ^ 3 := by rw [ht3n]; field_simp [hV1_pos.ne', hM.ne']
      rw [h1]; field_simp [ht_pos.ne']
    rw [mul_assoc, hterm1]
    have hcomb2 : (1 / 3) * (8 * V1 * M ^ 3 * t) + 2 / 3 * (8 * V1 * M ^ 3) * t = (8 * V1 * M ^ 3) * t := by ring
    rw [hcomb2]
    dsimp only [t]
    rw [Real.div_rpow hI6_nn (by positivity),
      show (8 * V1 * M ^ 3) * (I6 ^ (1 / 3 : ℝ) / (8 * V1 * M ^ 3) ^ (1 / 3 : ℝ)) =
        ((8 * V1 * M ^ 3) / (8 * V1 * M ^ 3) ^ (1 / 3 : ℝ)) * I6 ^ (1 / 3 : ℝ) by ring]
    have hpow : (8 * V1 * M ^ 3) / (8 * V1 * M ^ 3) ^ (1 / 3 : ℝ) = (8 * V1) ^ (2 / 3 : ℝ) * M ^ 2 := by
      have hpos : 0 < 8 * V1 * M ^ 3 := by positivity
      calc (8 * V1 * M ^ 3) / (8 * V1 * M ^ 3) ^ (1 / 3 : ℝ)
          = (8 * V1 * M ^ 3) ^ (1 : ℝ) / (8 * V1 * M ^ 3) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
        _ = (8 * V1 * M ^ 3) ^ ((1 : ℝ) - 1 / 3) := (Real.rpow_sub hpos 1 (1 / 3)).symm
        _ = (8 * V1 * M ^ 3) ^ (2 / 3 : ℝ) := by norm_num
        _ = (8 * V1) ^ (2 / 3 : ℝ) * (M ^ (3 : ℕ)) ^ (2 / 3 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (8 * V1) ^ (2 / 3 : ℝ) * M ^ 2 := by
            rw [← Real.rpow_natCast M 3, ← Real.rpow_mul hM.le]; norm_num
    rw [hpow]

/-- Uniform `L^1` and first-moment bounds on `bumpM M · g`, giving uniform Lipschitzness of `fourier (bumpM M · g)` with explicit constants depending only on `M, E`. -/
lemma fourier_bumpM_lipschitz {M E : ℝ} (hM : 0 < M) (hE : 0 < E) (g : SchwartzMap R3 ℂ)
    (hL6 : ∫ y : R3, ‖(g : R3 → ℂ) y‖ ^ 6 ≤ 8 * E) :
    let V1 : ℝ := (volume (Metric.closedBall (0 : R3) 1)).toReal
    let C_B : ℝ := 8 * V1 * M ^ 3 + 8 * E + 1
    let L_B : ℝ := 4 * Real.pi * M * C_B + 1
    (∀ ξ : R3, ‖fourier (fun y => ((bumpM M y : ℝ) : ℂ) * g y) ξ‖ ≤ C_B) ∧
    (∀ ξ₁ ξ₂ : R3, ‖fourier (fun y => ((bumpM M y : ℝ) : ℂ) * g y) ξ₁ -
        fourier (fun y => ((bumpM M y : ℝ) : ℂ) * g y) ξ₂‖ ≤ L_B * ‖ξ₁ - ξ₂‖) := by
  intro V1 C_B L_B
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hb1 : volume (Metric.closedBall (0 : R3) 1) = volume (Metric.ball (0 : R3) 1) := by
    have h := Measure.addHaar_closedBall (μ := (volume : Measure R3)) (0 : R3) (r := 1) zero_le_one
    simpa [R3] using h
  have hvol_ball : (volume (Metric.closedBall (0 : R3) (2 * M))).toReal = 8 * V1 * M ^ 3 := by
    have h1 := Measure.addHaar_closedBall (μ := (volume : Measure R3)) (0 : R3) (r := 2 * M) (by positivity)
    rw [show Module.finrank ℝ R3 = 3 by simp [R3], ← hb1] at h1
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; ring
  -- `∫_{B(0, 2M)} ‖g y‖ ≤ ∫_{B(0, 2M)} (1 + ‖g y‖^6) ≤ 8 V1 M^3 + 8 E`!
  have hbm := bumpM_bounds hM
  have hL1_int : Integrable (fun y : R3 => ‖((bumpM M y : ℝ) : ℂ) * g y‖) volume :=
    ((Complex.ofRealCLM.continuous.comp hbm.1.continuous).mul g.continuous).norm.integrable_of_hasCompactSupport
      (hbm.2.2.2.2.1.comp_left Complex.ofReal_zero |>.mul_right.norm)
  have hL1_bd : ∫ y : R3, ‖((bumpM M y : ℝ) : ℂ) * g y‖ ≤ C_B := by
    have hsupp : ∀ y : R3, y ∉ Metric.closedBall (0 : R3) (2 * M) → ‖((bumpM M y : ℝ) : ℂ) * g y‖ = 0 := fun y hy => by
      have hgt : 2 * M < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      simp [hbm.2.2.2.1 y hgt.le]
    have hrew : ∫ y : R3, ‖((bumpM M y : ℝ) : ℂ) * g y‖ = ∫ y in Metric.closedBall (0 : R3) (2 * M), ‖((bumpM M y : ℝ) : ℂ) * g y‖ := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      by_cases hy : y ∈ Metric.closedBall (0 : R3) (2 * M)
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, hsupp y hy]
    rw [hrew]
    have h6_int : IntegrableOn (fun y : R3 => ‖(g : R3 → ℂ) y‖ ^ 6) (Metric.closedBall (0 : R3) (2 * M)) volume :=
      (schwartz_integrable_pow g 6 (by norm_num)).integrableOn
    have h1_int : IntegrableOn (fun _ : R3 => (1 : ℝ)) (Metric.closedBall (0 : R3) (2 * M)) volume :=
      integrableOn_const (hs := (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne)
    have hdom : IntegrableOn (fun y : R3 => 1 + ‖(g : R3 → ℂ) y‖ ^ 6) (Metric.closedBall (0 : R3) (2 * M)) volume :=
      h1_int.add h6_int
    have hmono := setIntegral_mono_on hL1_int.integrableOn hdom measurableSet_closedBall fun y _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hbm.2.1 y).1]
      have hle1 : bumpM M y * ‖(g : R3 → ℂ) y‖ ≤ ‖(g : R3 → ℂ) y‖ := mul_le_of_le_one_left (norm_nonneg _) (hbm.2.1 y).2
      have h16 : ‖(g : R3 → ℂ) y‖ ≤ 1 + ‖(g : R3 → ℂ) y‖ ^ 6 := by
        by_cases h1 : ‖(g : R3 → ℂ) y‖ ≤ 1
        · linarith [pow_nonneg (norm_nonneg ((g : R3 → ℂ) y)) 6]
        · push Not at h1
          have : ‖(g : R3 → ℂ) y‖ ≤ ‖(g : R3 → ℂ) y‖ ^ 6 := le_self_pow₀ h1.le (by norm_num)
          linarith
      linarith
    rw [integral_add h1_int h6_int, setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvol_ball] at hmono
    have h6_le := (setIntegral_le_integral (s := Metric.closedBall (0 : R3) (2 * M))
      (schwartz_integrable_pow g 6 (by norm_num)) (ae_of_all _ fun _ => by positivity)).trans hL6
    dsimp only [C_B]; linarith
  constructor
  · intro ξ; rw [Real.fourier_eq]
    calc ‖∫ y : R3, Real.fourierChar (-(inner ℝ y ξ)) • (((bumpM M y : ℝ) : ℂ) * g y)‖
        ≤ ∫ y : R3, ‖Real.fourierChar (-(inner ℝ y ξ)) • (((bumpM M y : ℝ) : ℂ) * g y)‖ := norm_integral_le_integral_norm _
      _ = ∫ y : R3, ‖((bumpM M y : ℝ) : ℂ) * g y‖ := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_); simp [Circle.smul_def, norm_mul, Circle.norm_coe]
      _ ≤ C_B := hL1_bd
  · intro ξ₁ ξ₂; rw [Real.fourier_eq, Real.fourier_eq]
    have hi : ∀ ξ : R3, Integrable (fun y : R3 => Real.fourierChar (-(inner ℝ y ξ)) • (((bumpM M y : ℝ) : ℂ) * g y)) volume := fun ξ =>
      hL1_int.mono' ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
        ((Complex.ofRealCLM.continuous.comp hbm.1.continuous).mul g.continuous)).aestronglyMeasurable
        (ae_of_all _ fun y => by simp [Circle.smul_def, norm_mul, Circle.norm_coe])
    rw [← integral_sub (hi ξ₁) (hi ξ₂)]
    have hpt : ∀ y : R3, ‖Real.fourierChar (-(inner ℝ y ξ₁)) • (((bumpM M y : ℝ) : ℂ) * g y) -
        Real.fourierChar (-(inner ℝ y ξ₂)) • (((bumpM M y : ℝ) : ℂ) * g y)‖ ≤
        (4 * Real.pi * M * ‖ξ₁ - ξ₂‖) * ‖((bumpM M y : ℝ) : ℂ) * g y‖ := fun y => by
      by_cases hy : 2 * M < ‖y‖
      · simp [hbm.2.2.2.1 y hy.le]
      · push Not at hy
        rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, ← sub_mul, norm_mul]
        have hch : ‖(Real.fourierChar (-(inner ℝ y ξ₁)) : ℂ) - (Real.fourierChar (-(inner ℝ y ξ₂)) : ℂ)‖ ≤
            2 * Real.pi * |inner ℝ y (ξ₁ - ξ₂)| := by
          rw [Real.fourierChar_apply, Real.fourierChar_apply]
          have h1 : ‖Complex.exp (↑(2 * Real.pi * -(inner ℝ y ξ₁)) * Complex.I) -
              Complex.exp (↑(2 * Real.pi * -(inner ℝ y ξ₂)) * Complex.I)‖ ≤
              ‖(2 * Real.pi * -(inner ℝ y ξ₁)) - (2 * Real.pi * -(inner ℝ y ξ₂))‖ := by
            have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
                (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := fun t => by
              have h0 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) t :=
                (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
              simpa [one_mul] using h0.cexp
            have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
              (s := Set.univ) (x := 2 * Real.pi * -(inner ℝ y ξ₂)) (y := 2 * Real.pi * -(inner ℝ y ξ₁)) (C := 1)
              (fun t _ => (hd t).differentiableAt)
              (fun t _ => by rw [(hd t).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
              convex_univ (mem_univ _) (mem_univ _)
            simpa [one_mul] using hmv
          refine h1.trans_eq ?_
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
            show -(inner ℝ y ξ₁) - -(inner ℝ y ξ₂) = -inner ℝ y (ξ₁ - ξ₂) by rw [inner_sub_right]; ring,
            abs_neg]
        have hin : |inner ℝ y (ξ₁ - ξ₂)| ≤ 2 * M * ‖ξ₁ - ξ₂‖ :=
          (abs_real_inner_le_norm y (ξ₁ - ξ₂)).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
        have hbound : ‖(Real.fourierChar (-(inner ℝ y ξ₁)) : ℂ) - (Real.fourierChar (-(inner ℝ y ξ₂)) : ℂ)‖ ≤
            4 * Real.pi * M * ‖ξ₁ - ξ₂‖ :=
          hch.trans ((mul_le_mul_of_nonneg_left hin (by positivity)).trans_eq (by ring))
        exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    calc ‖∫ y : R3, (Real.fourierChar (-(inner ℝ y ξ₁)) • (((bumpM M y : ℝ) : ℂ) * g y) -
            Real.fourierChar (-(inner ℝ y ξ₂)) • (((bumpM M y : ℝ) : ℂ) * g y))‖
        ≤ ∫ y : R3, ‖Real.fourierChar (-(inner ℝ y ξ₁)) • (((bumpM M y : ℝ) : ℂ) * g y) -
            Real.fourierChar (-(inner ℝ y ξ₂)) • (((bumpM M y : ℝ) : ℂ) * g y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : R3, (4 * Real.pi * M * ‖ξ₁ - ξ₂‖) * ‖((bumpM M y : ℝ) : ℂ) * g y‖ :=
          integral_mono ((hi ξ₁).sub (hi ξ₂)).norm (hL1_int.const_mul _) hpt
      _ = (4 * Real.pi * M * ‖ξ₁ - ξ₂‖) * ∫ y : R3, ‖((bumpM M y : ℝ) : ℂ) * g y‖ := integral_const_mul _ _
      _ ≤ (4 * Real.pi * M * ‖ξ₁ - ξ₂‖) * C_B := mul_le_mul_of_nonneg_left hL1_bd (by positivity)
      _ ≤ L_B * ‖ξ₁ - ξ₂‖ := by dsimp only [L_B]; nlinarith [norm_nonneg (ξ₁ - ξ₂)]

/- ### Section 3: Cantor Diagonal Extraction for Countably Many Bounded Sequences in `ℂ` -/

lemma cantor_diagonal_complex (F : ℕ → ℕ → ℂ) (hbd : ∀ m : ℕ, ∃ B : ℝ, ∀ k : ℕ, ‖F m k‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, ∃ c : ℂ, Tendsto (fun k => F m (φ k)) atTop (𝓝 c) := by
  -- Construct nested strictly increasing subsequences `ψ : ℕ → (ℕ → ℕ)` inductively!
  have hstep : ∀ (m : ℕ) (α : ℕ → ℕ), StrictMono α →
      ∃ β : ℕ → ℕ, StrictMono β ∧ ∃ c : ℂ, Tendsto (fun k => F m (α (β k))) atTop (𝓝 c) := fun m α _ => by
    obtain ⟨B, hB⟩ := hbd m
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (max B 0)) := isCompact_closedBall 0 _
    have hmem : ∀ k : ℕ, F m (α k) ∈ Metric.closedBall (0 : ℂ) (max B 0) := fun k => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hB (α k)).trans (le_max_left _ _)
    obtain ⟨c, _, β, hβ_mono, hβ_lim⟩ := hcomp.tendsto_subseq hmem
    exact ⟨β, hβ_mono, c, hβ_lim⟩
  -- Define `build : ℕ → {α : ℕ → ℕ // StrictMono α}` via `Nat.rec`!
  let build : ℕ → {α : ℕ → ℕ // StrictMono α} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      ⟨prev.1 ∘ (hstep m prev.1 prev.2).choose, prev.2.comp (hstep m prev.1 prev.2).choose_spec.1⟩
  have hsub_rel : ∀ m n : ℕ, m ≤ n → ∃ γ : ℕ → ℕ, StrictMono γ ∧ (build n).1 = (build m).1 ∘ γ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step n' _ ih =>
        obtain ⟨γ, hγ, heq⟩ := ih
        set β := (hstep n' (build n').1 (build n').2).choose
        have hβ := (hstep n' (build n').1 (build n').2).choose_spec.1
        exact ⟨γ ∘ β, hγ.comp hβ, by change (build n').1 ∘ β = _; rw [heq]; rfl⟩
  have hconv_build : ∀ m : ℕ, ∃ c : ℂ, Tendsto (fun k => F m ((build (m + 1)).1 k)) atTop (𝓝 c) := fun m =>
    (hstep m (build m).1 (build m).2).choose_spec.2
  -- Diagonal `φ k := (build k).1 k`!
  let φ : ℕ → ℕ := fun k => (build k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    set β := (hstep k (build k).1 (build k).2).choose
    have hβ := (hstep k (build k).1 (build k).2).choose_spec.1
    have h1 : k < β (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hβ.id_le (k + 1))
    exact (build k).2 h1
  refine ⟨φ, hφ_mono, fun m => ?_⟩
  obtain ⟨c, hc⟩ := hconv_build m
  refine ⟨c, ?_⟩
  -- For `k ≥ m + 1`, `φ k = (build k).1 k = (build (m + 1)).1 (γ_k k)` with `γ_k k ≥ k`!
  rw [Metric.tendsto_atTop] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨max N (m + 1), fun k hk => ?_⟩
  have hkm : m + 1 ≤ k := (le_max_right N (m + 1)).trans hk
  obtain ⟨γ, hγ, heq⟩ := hsub_rel (m + 1) k hkm
  have hgeN : N ≤ γ k := (le_max_left N (m + 1)).trans (hk.trans (hγ.id_le k))
  have hφk : φ k = (build (m + 1)).1 (γ k) := by dsimp only [φ]; rw [heq]; rfl
  rw [hφk]; exact hN (γ k) hgeN

/- ### Section 4: `H¹` Cutoff Tail Bound, Center Pinning, Uniform Cauchy on Compact Balls, and Main Proof -/

/-- For any Schwartz `g`, `M > 0`, `η > 0` with outer energy tail `≤ η` on `‖y‖ ≥ M`,
the Fourier `H¹` cutoff error `∫ ‖ξ‖^2 ‖fourier g ξ - fourier (bumpM M · g) ξ‖^2` is `≤ C_tail * (η + η^(1/3))`
for a universal constant `C_tail > 0` independent of `g, M, η`! -/
lemma bumpM_tail_H1_bound :
    ∃ C_tail > (0 : ℝ), ∀ (g : SchwartzMap R3 ℂ) {M η : ℝ}, 0 < M → 0 < η →
      (∫ y in {y : R3 | M ≤ ‖y‖},
        ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (e3 j)‖ ^ 2) + (1 / 6 : ℝ) * ‖(g : R3 → ℂ) y‖ ^ 6) ≤ η) →
      ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (g : R3 → ℂ) ξ - fourier (fun y => ((bumpM M y : ℝ) : ℂ) * g y) ξ‖ ^ 2 ≤
        C_tail * (η + η ^ (1 / 3 : ℝ)) := by
  -- Universal constant from `deriv Real.smoothTransition` on `[0, 1]` and `V1 = vol(B(0, 1))`
  obtain ⟨C_st, hCst⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl).continuousOn
  set C_b : ℝ := 4 * max C_st 1
  set V1 : ℝ := (volume (Metric.closedBall (0 : R3) 1)).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hCb_pos : 0 < C_b := by positivity
  set C_tail : ℝ := max 1 (4 + 6 * C_b ^ 2 * (8 * V1) ^ (2 / 3 : ℝ) * (6 : ℝ) ^ (1 / 3 : ℝ))
  refine ⟨C_tail, lt_of_lt_of_le one_pos (le_max_left _ _), fun g M η hM hη htail => ?_⟩
  have hbm := bumpM_bounds hM
  -- Wait: extract `C_b` bound directly via the same `C_st` (or just note `bumpM_bounds` gives `∃ C_b'`; wait: to make `C_tail` independent of `M`, prove `|pd j (bumpM M) y| ≤ C_b / M` right here? Even better, `bumpM_bounds` ALREADY used the EXACT same `C_b = 4 * max C_st 1` — let's prove `|pd j (bumpM M) y| ≤ C_b / M` cleanly using `hCst`!).
  have hderiv_st : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ max C_st 1 := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simpa [Real.norm_eq_abs] using (hCst t ht).trans (le_max_left _ _)
    · have h0 : deriv Real.smoothTransition t = 0 := by
        rcases lt_or_ge t 0 with hlt | hge
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
          rw [hev.deriv_eq, deriv_const]
        · have hgt : 1 < t := lt_of_not_ge fun hle => ht ⟨hge, hle⟩
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs)
          rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; positivity
  have hpd_bd : ∀ j : Fin 3, ∀ y : R3, |pd j (bumpM M) y| ≤ C_b / M := fun j y => by
    by_cases hy : 2 * M < ‖y‖
    · have hev : bumpM M =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_lt continuous_const continuous_norm |>.mem_nhds hy)
          fun z hz => hbm.2.2.2.1 z (le_of_lt hz)
      have hf0 : fderiv ℝ (bumpM M) y = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
      unfold pd; rw [hf0, ContinuousLinearMap.zero_apply, abs_zero]; positivity
    · push Not at hy
      have hd_sq : HasFDerivAt (fun z : R3 => 2 - ‖z‖ ^ 2 / M ^ 2)
          ((-(2 / M ^ 2)) • (innerSL ℝ y)) y := by
        have h1 : HasFDerivAt (fun z : R3 => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
          simpa [two_smul] using (hasStrictFDerivAt_norm_sq y).hasFDerivAt
        have h2 := (h1.const_smul (M ^ 2)⁻¹).const_sub 2
        have hfun : (fun x : R3 => 2 - ((M ^ 2)⁻¹ • fun z : R3 => ‖z‖ ^ 2) x) = fun z => 2 - ‖z‖ ^ 2 / M ^ 2 :=
          funext fun z => by simp [div_eq_inv_mul]
        rw [hfun] at h2
        have heq2 : (-(2 / M ^ 2)) • innerSL ℝ y = -((M ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ y)) := by
          ext v; simp; ring
        exact heq2 ▸ h2
      have hd_b : HasFDerivAt (bumpM M)
          ((deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)) • ((-(2 / M ^ 2)) • innerSL ℝ y)) y := by
        have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)) (2 - ‖y‖ ^ 2 / M ^ 2) :=
          ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable one_ne_zero _).hasDerivAt
        exact hst.comp_hasFDerivAt y hd_sq
      unfold pd; rw [hd_b.fderiv]
      simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, abs_mul, abs_neg,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos hM)]
      have hin : |inner ℝ y (e3 j)| ≤ 2 * M :=
        (abs_real_inner_le_norm y (e3 j)).trans (by rw [norm_e3, mul_one]; exact hy)
      calc |deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)| * (2 / M ^ 2 * |inner ℝ y (e3 j)|)
          ≤ max C_st 1 * (2 / M ^ 2 * (2 * M)) :=
            mul_le_mul (hderiv_st _) (mul_le_mul_of_nonneg_left hin (by positivity)) (by positivity) (by positivity)
        _ = C_b / M := by dsimp only [C_b]; field_simp [hM.ne']; ring
  -- Construct `h_cut : SchwartzMap R3 ℂ` for `y ↦ (bumpM M y : ℂ) * g y` via `HasCompactSupport.toSchwartzMap`
  have hcut_cs : HasCompactSupport (fun y : R3 => ((bumpM M y : ℝ) : ℂ) * g y) :=
    (hbm.2.2.2.2.1.comp_left Complex.ofReal_zero).mul_right
  have hcut_cd : ContDiff ℝ ∞ (fun y : R3 => ((bumpM M y : ℝ) : ℂ) * g y) :=
    (Complex.ofRealCLM.contDiff.comp hbm.1).mul (g.smooth ⊤)
  let h_cut : SchwartzMap R3 ℂ := hcut_cs.toSchwartzMap hcut_cd
  have hcut_coe : (h_cut : R3 → ℂ) = fun y => ((bumpM M y : ℝ) : ℂ) * g y := rfl
  let h_rem : SchwartzMap R3 ℂ := g - h_cut
  have hrem_coe : (h_rem : R3 → ℂ) = fun y => ((1 - bumpM M y : ℝ) : ℂ) * g y := by
    ext y; simp only [h_rem, SchwartzMap.sub_apply, hcut_coe, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hf_sub : ∀ ξ : R3, fourier (h_rem : R3 → ℂ) ξ =
      fourier (g : R3 → ℂ) ξ - fourier (fun y => ((bumpM M y : ℝ) : ℂ) * g y) ξ := fun ξ => by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    have hi_g : Integrable (fun y : R3 => Real.fourierChar (-(inner ℝ y ξ)) • (g : R3 → ℂ) y) volume :=
      g.integrable.norm.mono' ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul g.continuous).aestronglyMeasurable
        (ae_of_all _ fun y => by simp [Circle.smul_def, norm_mul, Circle.norm_coe])
    have hi_c : Integrable (fun y : R3 => Real.fourierChar (-(inner ℝ y ξ)) • (((bumpM M y : ℝ) : ℂ) * g y)) volume := by
      have hi_cn : Integrable (fun y : R3 => ‖((bumpM M y : ℝ) : ℂ) * g y‖) volume := by
        simpa [hcut_coe] using h_cut.integrable.norm
      have hc_c : Continuous (fun y : R3 => ((bumpM M y : ℝ) : ℂ) * g y) := by
        simpa [hcut_coe] using h_cut.continuous
      exact hi_cn.mono'
        ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul hc_c).aestronglyMeasurable
        (ae_of_all _ fun y => by simp [Circle.smul_def, Circle.norm_coe])
    rw [← integral_sub hi_g hi_c]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [h_rem, SchwartzMap.sub_apply, hcut_coe, smul_sub]
  have hf_int_eq : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (g : R3 → ℂ) ξ - fourier (fun y => ((bumpM M y : ℝ) : ℂ) * g y) ξ‖ ^ 2 =
      ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (h_rem : R3 → ℂ) ξ‖ ^ 2 :=
    integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [hf_sub ξ])
  rw [hf_int_eq, OMA.ScaleRescale3D.plancherel_kinetic_schwartz h_rem]
  -- Bound each `∫ y, ‖pdc j h_rem y‖^2` using product rule + support of `1 - bumpM M` and `pd j (bumpM M)`!
  have hpdc_rem : ∀ j : Fin 3, ∀ y : R3,
      pdc j (h_rem : R3 → ℂ) y = ((1 - bumpM M y : ℝ) : ℂ) * pdc j (g : R3 → ℂ) y -
        ((pd j (bumpM M) y : ℝ) : ℂ) * (g : R3 → ℂ) y := fun j y => by
    have hd1 : HasFDerivAt (fun z : R3 => ((1 - bumpM M z : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (-(fderiv ℝ (bumpM M) y))) y := by
      have h1 : HasFDerivAt (fun z : R3 => 1 - bumpM M z) (-(fderiv ℝ (bumpM M) y)) y :=
        ((hbm.1.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y).hasFDerivAt).const_sub 1
      exact Complex.ofRealCLM.hasFDerivAt.comp y h1
    have hd2 : HasFDerivAt (g : R3 → ℂ) (fderiv ℝ (g : R3 → ℂ) y) y := g.differentiableAt.hasFDerivAt
    have hmul := hd1.mul hd2
    unfold pdc; rw [hrem_coe]
    change (fderiv ℝ ((fun z : R3 => ((1 - bumpM M z : ℝ) : ℂ)) * (g : R3 → ℂ)) y) (e3 j) = _
    rw [hmul.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, Complex.ofReal_neg]
    unfold pd; ring
  have hpd_zero_in : ∀ j : Fin 3, ∀ y : R3, ‖y‖ < M → pd j (bumpM M) y = 0 := fun j y hy => by
    have hev : bumpM M =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_lt continuous_norm continuous_const |>.mem_nhds hy)
        fun z hz => hbm.2.2.1 z (le_of_lt hz)
    have hf0 : fderiv ℝ (bumpM M) y = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    unfold pd; rw [hf0]; rfl
  have hpd_zero_out : ∀ j : Fin 3, ∀ y : R3, 2 * M < ‖y‖ → pd j (bumpM M) y = 0 := fun j y hy => by
    have hev : bumpM M =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_lt continuous_const continuous_norm |>.mem_nhds hy)
        fun z hz => hbm.2.2.2.1 z (le_of_lt hz)
    have hf0 : fderiv ℝ (bumpM M) y = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    unfold pd; rw [hf0]; rfl
  have hkin_g_int : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (g : R3 → ℂ) y‖ ^ 2) volume := fun j => by
    have hm := (schwartzPdc j g).memLp 2 volume
    simpa [schwartzPdc_apply, Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
  have hrem_j_int : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (h_rem : R3 → ℂ) y‖ ^ 2) volume := fun j => by
    have hm := (schwartzPdc j h_rem).memLp 2 volume
    simpa [schwartzPdc_apply, Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
  set S_out : Set R3 := {y : R3 | M ≤ ‖y‖}
  set S_ann : Set R3 := {y : R3 | M ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * M}
  have hSout_m : MeasurableSet S_out := measurableSet_le measurable_const continuous_norm.measurable
  have hSann_m : MeasurableSet S_ann :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hterm_j : ∀ j : Fin 3, ∫ y : R3, ‖pdc j (h_rem : R3 → ℂ) y‖ ^ 2 ≤
      2 * (∫ y in S_out, ‖pdc j (g : R3 → ℂ) y‖ ^ 2) +
      2 * (C_b ^ 2 / M ^ 2) * (∫ y in S_ann, ‖(g : R3 → ℂ) y‖ ^ 2) := fun j => by
    have hi1 : Integrable (S_out.indicator (fun y : R3 => 2 * ‖pdc j (g : R3 → ℂ) y‖ ^ 2)) volume :=
      ((hkin_g_int j).const_mul 2).indicator hSout_m
    have hi2 : Integrable (S_ann.indicator (fun y : R3 => (2 * (C_b ^ 2 / M ^ 2)) * ‖(g : R3 → ℂ) y‖ ^ 2)) volume :=
      ((schwartz_integrable_pow g 2 (by norm_num)).const_mul _).indicator hSann_m
    have hpt : ∀ y : R3, ‖pdc j (h_rem : R3 → ℂ) y‖ ^ 2 ≤
        S_out.indicator (fun y => 2 * ‖pdc j (g : R3 → ℂ) y‖ ^ 2) y +
        S_ann.indicator (fun y => (2 * (C_b ^ 2 / M ^ 2)) * ‖(g : R3 → ℂ) y‖ ^ 2) y := fun y => by
      rw [hpdc_rem j y]
      have hsub_le : ∀ a b : ℂ, ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
        have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
        have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
      have h1 := hsub_le (((1 - bumpM M y : ℝ) : ℂ) * pdc j (g : R3 → ℂ) y) (((pd j (bumpM M) y : ℝ) : ℂ) * g y)
      have ha : 2 * ‖((1 - bumpM M y : ℝ) : ℂ) * pdc j (g : R3 → ℂ) y‖ ^ 2 ≤
          S_out.indicator (fun y => 2 * ‖pdc j (g : R3 → ℂ) y‖ ^ 2) y := by
        by_cases hy : M ≤ ‖y‖
        · have hy' : y ∈ S_out := hy
          rw [indicator_of_mem hy', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hbm.2.1 y).2]), mul_pow]
          have hsq1 : (1 - bumpM M y) ^ 2 ≤ 1 := by nlinarith [(hbm.2.1 y).1, (hbm.2.1 y).2]
          nlinarith [sq_nonneg ‖pdc j (g : R3 → ℂ) y‖]
        · push Not at hy
          have hy' : y ∉ S_out := not_le.mpr hy
          rw [indicator_of_notMem hy', hbm.2.2.1 y hy.le]; simp
      have hb : 2 * ‖((pd j (bumpM M) y : ℝ) : ℂ) * g y‖ ^ 2 ≤
          S_ann.indicator (fun y => (2 * (C_b ^ 2 / M ^ 2)) * ‖(g : R3 → ℂ) y‖ ^ 2) y := by
        by_cases hy : M ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * M
        · have hy' : y ∈ S_ann := hy
          rw [indicator_of_mem hy', norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          have hsq : |pd j (bumpM M) y| ^ 2 ≤ C_b ^ 2 / M ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hpd_bd j y) 2
            rwa [div_pow] at this
          nlinarith [sq_nonneg ‖(g : R3 → ℂ) y‖]
        · have hy' : y ∉ S_ann := hy
          rw [indicator_of_notMem hy']
          have hz : pd j (bumpM M) y = 0 := by
            by_cases hlt : ‖y‖ < M
            · exact hpd_zero_in j y hlt
            · push Not at hlt
              have hgt : 2 * M < ‖y‖ := lt_of_not_ge fun hle => hy ⟨hlt, hle⟩
              exact hpd_zero_out j y hgt
          simp [hz]
      linarith
    have hmono := integral_mono (hrem_j_int j) (hi1.add hi2) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hi1 hi2, integral_indicator hSout_m, integral_indicator hSann_m,
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hsum_le : ∑ j : Fin 3, ∫ y : R3, ‖pdc j (h_rem : R3 → ℂ) y‖ ^ 2 ≤
      2 * (∑ j : Fin 3, ∫ y in S_out, ‖pdc j (g : R3 → ℂ) y‖ ^ 2) +
      6 * (C_b ^ 2 / M ^ 2) * (∫ y in S_ann, ‖(g : R3 → ℂ) y‖ ^ 2) := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm_j j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1; linarith
  have hkin_tail : ∑ j : Fin 3, ∫ y in S_out, ‖pdc j (g : R3 → ℂ) y‖ ^ 2 ≤ 2 * η := by
    rw [← integral_finset_sum Finset.univ (fun j _ => (hkin_g_int j).integrableOn)]
    have hdom : IntegrableOn (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (e3 j)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖(g : R3 → ℂ) y‖ ^ 6) S_out volume :=
      ((integrable_finset_sum Finset.univ fun j _ => (hkin_g_int j).integrableOn).const_mul _).add
        ((schwartz_integrable_pow g 6 (by norm_num)).integrableOn.const_mul _)
    have hle : ∫ y in S_out, (1 / 2 : ℝ) * (∑ j : Fin 3, ‖pdc j (g : R3 → ℂ) y‖ ^ 2) ≤ η :=
      (setIntegral_mono_on ((integrable_finset_sum Finset.univ fun j _ => (hkin_g_int j).integrableOn).const_mul _) hdom hSout_m
        fun y _ => by unfold pdc; linarith [pow_nonneg (norm_nonneg ((g : R3 → ℂ) y)) 6]).trans htail
    rw [integral_const_mul] at hle; linarith
  have hL6_tail : ∫ y in S_out, ‖(g : R3 → ℂ) y‖ ^ 6 ≤ 6 * η := by
    have hdom : IntegrableOn (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (e3 j)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖(g : R3 → ℂ) y‖ ^ 6) S_out volume :=
      ((integrable_finset_sum Finset.univ fun j _ => (hkin_g_int j).integrableOn).const_mul _).add
        ((schwartz_integrable_pow g 6 (by norm_num)).integrableOn.const_mul _)
    have hle : ∫ y in S_out, (1 / 6 : ℝ) * ‖(g : R3 → ℂ) y‖ ^ 6 ≤ η :=
      (setIntegral_mono_on ((schwartz_integrable_pow g 6 (by norm_num)).integrableOn.const_mul _) hdom hSout_m
        fun y _ => by
          have hnn : 0 ≤ ∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (e3 j)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith).trans htail
    rw [integral_const_mul] at hle; linarith
  have hann := l2_annulus_le_l6_tail g hM
  have hann_bd : 6 * (C_b ^ 2 / M ^ 2) * (∫ y in S_ann, ‖(g : R3 → ℂ) y‖ ^ 2) ≤
      (6 * C_b ^ 2 * (8 * V1) ^ (2 / 3 : ℝ) * (6 : ℝ) ^ (1 / 3 : ℝ)) * η ^ (1 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hann (by positivity : (0 : ℝ) ≤ 6 * (C_b ^ 2 / M ^ 2))
    have h2 : (∫ y in S_out, ‖(g : R3 → ℂ) y‖ ^ 6) ^ (1 / 3 : ℝ) ≤ (6 * η) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (setIntegral_nonneg hSout_m fun _ _ => by positivity) hL6_tail (by norm_num)
    have h3 : 6 * (C_b ^ 2 / M ^ 2) * ((8 * V1) ^ (2 / 3 : ℝ) * M ^ 2) = 6 * C_b ^ 2 * (8 * V1) ^ (2 / 3 : ℝ) := by
      field_simp [hM.ne']
    rw [← mul_assoc, h3] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num) hη.le]; ring
  have hpi_le : (1 / (4 * Real.pi ^ 2)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have hsum_nn : 0 ≤ ∑ j : Fin 3, ∫ y : R3, ‖pdc j (h_rem : R3 → ℂ) y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hC_ge : 4 + 6 * C_b ^ 2 * (8 * V1) ^ (2 / 3 : ℝ) * (6 : ℝ) ^ (1 / 3 : ℝ) ≤ C_tail := le_max_right _ _
  calc (1 / (4 * Real.pi ^ 2)) * ∑ j : Fin 3, ∫ y : R3, ‖pdc j (h_rem : R3 → ℂ) y‖ ^ 2
      ≤ 1 * ∑ j : Fin 3, ∫ y : R3, ‖pdc j (h_rem : R3 → ℂ) y‖ ^ 2 := mul_le_mul_of_nonneg_right hpi_le hsum_nn
    _ = ∑ j : Fin 3, ∫ y : R3, ‖pdc j (h_rem : R3 → ℂ) y‖ ^ 2 := one_mul _
    _ ≤ 2 * (2 * η) + (6 * C_b ^ 2 * (8 * V1) ^ (2 / 3 : ℝ) * (6 : ℝ) ^ (1 / 3 : ℝ)) * η ^ (1 / 3 : ℝ) := by linarith
    _ ≤ C_tail * η + C_tail * η ^ (1 / 3 : ℝ) := by
        have h1 : 4 ≤ C_tail := by linarith [show (0 : ℝ) ≤ 6 * C_b ^ 2 * (8 * V1) ^ (2 / 3 : ℝ) * (6 : ℝ) ^ (1 / 3 : ℝ) by positivity]
        have h2 : 6 * C_b ^ 2 * (8 * V1) ^ (2 / 3 : ℝ) * (6 : ℝ) ^ (1 / 3 : ℝ) ≤ C_tail := by linarith
        nlinarith [hη.le, Real.rpow_nonneg hη.le (1 / 3 : ℝ)]
    _ = C_tail * (η + η ^ (1 / 3 : ℝ)) := by ring

/-- Center-pinning lemma: if `(4/5) E ≤ energy g`, `g` has energy tail `≤ E/5` outside `B(0, r₁)`,
and energy tail `≤ η ≤ E/5` outside `B(x₂, r₂)`, then `‖x₂‖ ≤ r₁ + r₂` (so tail outside `B(0, r₁ + 2 r₂)` is `≤ η`). -/
lemma tight_center_pinning {E r₁ r₂ η : ℝ} (hE : 0 < E) (hη : η ≤ E / 5) (g : SchwartzMap R3 ℂ)
    (hE_lo : (4 / 5) * E ≤ energy (g : R3 → ℂ))
    (h1 : ∫ y in {y : R3 | r₁ ≤ ‖y‖},
      ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (e3 j)‖ ^ 2) + (1 / 6 : ℝ) * ‖(g : R3 → ℂ) y‖ ^ 6) ≤ E / 5)
    {x₂ : R3}
    (h2 : ∫ y in {y : R3 | r₂ ≤ ‖y - x₂‖},
      ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (e3 j)‖ ^ 2) + (1 / 6 : ℝ) * ‖(g : R3 → ℂ) y‖ ^ 6) ≤ η) :
    ∫ y in {y : R3 | r₁ + 2 * r₂ ≤ ‖y‖},
      ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (e3 j)‖ ^ 2) + (1 / 6 : ℝ) * ‖(g : R3 → ℂ) y‖ ^ 6) ≤ η := by
  let efun : R3 → ℝ := fun y => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (e3 j)‖ ^ 2) + (1 / 6 : ℝ) * ‖(g : R3 → ℂ) y‖ ^ 6
  have hefun_nn : ∀ y : R3, 0 ≤ efun y := fun y => by
    dsimp only [efun]; have : 0 ≤ ∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (e3 j)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; positivity
  have hefun_int : Integrable efun volume := by
    have hkin : ∀ j : Fin 3, Integrable (fun y : R3 => ‖fderiv ℝ (g : R3 → ℂ) y (e3 j)‖ ^ 2) volume := fun j => by
      have hm := (schwartzPdc j g).memLp 2 volume
      simpa [schwartzPdc_apply, pdc, Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
    exact ((integrable_finset_sum Finset.univ fun j _ => hkin j).const_mul _).add ((schwartz_integrable_pow g 6 (by norm_num)).const_mul _)
  have hx2_le : ‖x₂‖ ≤ r₁ + r₂ := by
    by_contra hgt; push Not at hgt
    set S₁ : Set R3 := {y : R3 | r₁ ≤ ‖y‖}
    set S₂ : Set R3 := {y : R3 | r₂ ≤ ‖y - x₂‖}
    have hS1 : MeasurableSet S₁ := measurableSet_le measurable_const continuous_norm.measurable
    have hS2 : MeasurableSet S₂ := measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
    have hcov : ∀ y : R3, efun y ≤ S₁.indicator efun y + S₂.indicator efun y := fun y => by
      have hor : y ∈ S₁ ∨ y ∈ S₂ := by
        by_contra hneither; push Not at hneither
        have htri : ‖x₂‖ ≤ ‖y‖ + ‖y - x₂‖ := by
          have := norm_sub_le y (y - x₂); simpa [sub_sub_cancel] using this
        have hlt1 : ‖y‖ < r₁ := lt_of_not_ge hneither.1
        have hlt2 : ‖y - x₂‖ < r₂ := lt_of_not_ge hneither.2
        linarith
      rcases hor with hy1 | hy2
      · rw [indicator_of_mem hy1]; linarith [indicator_nonneg (fun z _ => hefun_nn z) y (s := S₂)]
      · rw [indicator_of_mem hy2]; linarith [indicator_nonneg (fun z _ => hefun_nn z) y (s := S₁)]
    have hE_le : energy (g : R3 → ℂ) ≤ (∫ y in S₁, efun y) + ∫ y in S₂, efun y := by
      have hmono := integral_mono hefun_int ((hefun_int.indicator hS1).add (hefun_int.indicator hS2)) hcov
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add (hefun_int.indicator hS1) (hefun_int.indicator hS2),
        integral_indicator hS1, integral_indicator hS2] at hmono
      exact hmono
    linarith
  have hsub : {y : R3 | r₁ + 2 * r₂ ≤ ‖y‖} ⊆ {y : R3 | r₂ ≤ ‖y - x₂‖} := fun y hy => by
    simp only [mem_setOf_eq] at hy ⊢
    have htri : ‖y‖ ≤ ‖y - x₂‖ + ‖x₂‖ := by simpa [sub_add_cancel] using norm_add_le (y - x₂) x₂
    linarith
  exact (setIntegral_mono_set hefun_int.integrableOn (ae_of_all _ hefun_nn) (Eventually.of_forall hsub)).trans h2

/-- Uniform Cauchyness on `closedBall 0 Λ` from uniform Lipschitzness + convergence on a dense subset `D`. -/
lemma uniform_cauchy_of_lipschitz_dense {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ)
    {D : Set R3} (hD : Dense D) (G : ℕ → R3 → ℂ)
    (hLip : ∀ k : ℕ, ∀ ξ₁ ξ₂ : R3, ‖G k ξ₁ - G k ξ₂‖ ≤ L * ‖ξ₁ - ξ₂‖)
    (hconv : ∀ d ∈ D, ∃ c : ℂ, Tendsto (fun k => G k d) atTop (𝓝 c)) :
    ∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ K₀, ∀ ξ ∈ Metric.closedBall (0 : R3) Λ, ‖G k ξ - G j ξ‖ ≤ ε := by
  intro ε hε
  set r : ℝ := ε / (8 * L)
  have hr : 0 < r := by positivity
  -- Cover `closedBall 0 Λ` by finitely many balls `ball x r` with `x ∈ closedBall 0 Λ`
  obtain ⟨F, hF_sub, hF_cov⟩ := (isCompact_closedBall (0 : R3) Λ).elim_nhds_subcover
    (fun x : R3 => Metric.ball x r) (fun x _ => Metric.ball_mem_nhds x hr)
  -- For each `x ∈ F`, pick `d_x ∈ D ∩ ball x r`!
  have hpick : ∀ x : R3, ∃ d : R3, d ∈ D ∧ d ∈ Metric.ball x r := fun x => by
    have hne := hD.inter_open_nonempty (Metric.ball x r) Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
    obtain ⟨d, hdB, hdD⟩ := hne; exact ⟨d, hdD, hdB⟩
  -- For each `x ∈ F`, `k ↦ G k (d_x)` is Cauchy, so `∃ K_x, ∀ k j ≥ K_x, ‖G k (d_x) - G j (d_x)‖ ≤ ε / 2`!
  have hK_each : ∀ x : R3, ∃ Kx : ℕ, ∀ k ≥ Kx, ∀ j ≥ Kx, ‖G k (hpick x).choose - G j (hpick x).choose‖ ≤ ε / 2 := fun x => by
    obtain ⟨c, hc⟩ := hconv (hpick x).choose (hpick x).choose_spec.1
    rw [Metric.tendsto_atTop] at hc
    obtain ⟨Kx, hKx⟩ := hc (ε / 4) (by positivity)
    refine ⟨Kx, fun k hk j hj => ?_⟩
    have h1 : ‖G k (hpick x).choose - c‖ < ε / 4 := by simpa [dist_eq_norm] using hKx k hk
    have h2 : ‖G j (hpick x).choose - c‖ < ε / 4 := by simpa [dist_eq_norm] using hKx j hj
    have htri : ‖G k (hpick x).choose - G j (hpick x).choose‖ ≤ ‖G k (hpick x).choose - c‖ + ‖G j (hpick x).choose - c‖ := by
      have := norm_sub_le (G k (hpick x).choose - c) (G j (hpick x).choose - c)
      simpa [sub_sub_sub_cancel_right] using this
    linarith
  set K₀ : ℕ := F.sup (fun x => (hK_each x).choose)
  refine ⟨K₀, fun k hk j hj ξ hξ => ?_⟩
  have hmem := hF_cov hξ
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨x, hxF, hξx⟩ := hmem
  set d := (hpick x).choose
  have hdx : d ∈ Metric.ball x r := (hpick x).choose_spec.2
  have hξd : ‖ξ - d‖ < 2 * r := by
    have h1 : ‖ξ - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hξx
    have h2 : ‖d - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hdx
    have htri : ‖ξ - d‖ ≤ ‖ξ - x‖ + ‖d - x‖ := by
      have := norm_sub_le (ξ - x) (d - x); simpa [sub_sub_sub_cancel_right] using this
    linarith
  have hKx_le : (hK_each x).choose ≤ K₀ := Finset.le_sup (f := fun x => (hK_each x).choose) hxF
  have hd_diff : ‖G k d - G j d‖ ≤ ε / 2 := (hK_each x).choose_spec k (hKx_le.trans hk) j (hKx_le.trans hj)
  have hcalc : L * (2 * r) = ε / 4 := by dsimp only [r]; field_simp [hL.ne']; ring
  have h1 : ‖G k ξ - G k d‖ ≤ ε / 4 :=
    (hLip k ξ d).trans ((mul_le_mul_of_nonneg_left hξd.le hL.le).trans_eq hcalc)
  have h2 : ‖G j ξ - G j d‖ ≤ ε / 4 :=
    (hLip j ξ d).trans ((mul_le_mul_of_nonneg_left hξd.le hL.le).trans_eq hcalc)
  have htri : ‖G k ξ - G j ξ‖ ≤ ‖G k ξ - G k d‖ + ‖G k d - G j d‖ + ‖G j ξ - G j d‖ := by
    have h_a : ‖G k ξ - G j ξ‖ ≤ ‖G k ξ - G k d‖ + ‖G k d - G j ξ‖ := by
      have := norm_add_le (G k ξ - G k d) (G k d - G j ξ); simpa [sub_add_sub_cancel] using this
    have h_b : ‖G k d - G j ξ‖ ≤ ‖G k d - G j d‖ + ‖G j d - G j ξ‖ := by
      have := norm_add_le (G k d - G j d) (G j d - G j ξ); simpa [sub_add_sub_cancel] using this
    rw [norm_sub_rev (G j d) (G j ξ)] at h_b
    linarith
  linarith

/-- One step of rescaling (`N₀ ↦ 1`) and spatial translation (`x(0) ↦ 0` for `η = E / 5`). -/
lemma rescaled_shifted_seq_step {E K₁ c_cut δ : ℝ} (hE : 0 < E) (hK₁ : 0 < K₁) (hc_cut : 0 < c_cut) (hδ : 0 < δ)
    (R : ℝ → ℝ) (hR : ∀ η > (0 : ℝ), 1 ≤ R η)
    (hneg : ∀ η₀ L₀ : ℝ, 0 < η₀ → 0 < L₀ →
      ∃ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∃ t₀ b : ℝ, -l ≤ t₀ ∧ t₀ < b ∧ b ≤ l ∧
      ∃ N : ℝ → ℝ, ContinuousOn N (Icc t₀ b) ∧ ∃ N₀ > (0 : ℝ), (∀ t ∈ Icc t₀ b, N₀ ≤ N t) ∧
        (4 / 5) * E ≤ energy (s.u 0) ∧ energy (s.u 0) ≤ (6 / 5) * E ∧
        N t₀ ≤ Real.exp 1 * N₀ ∧ L₀ ≤ ∫ t in Icc t₀ b, N t ^ 2 ∧ N₀ ^ 3 * ∫ t in Icc t₀ b, (N t)⁻¹ ≤ K₁ ∧
        (∀ η ≥ η₀, ∀ t ∈ Icc t₀ b, ∃ x : R3,
          (∫ y in {y : R3 | R η / N t ≤ ‖y - x‖},
            ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (e3 j)‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
          (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η)) ∧
        δ < N₀ ^ 2 * ∫ ξ in {ξ : R3 | c_cut * N₀ ≤ ‖ξ‖}, ‖fourier (s.u t₀) ξ‖ ^ 2)
    (k : ℕ) :
    ∃ l' τ' b' : ℝ, ∃ s' : LocalSchwartzSolution l', ∃ N' : ℝ → ℝ,
      0 < l' ∧ -l' ≤ τ' ∧ 0 < b' ∧ τ' + b' ≤ l' ∧ ContinuousOn N' (Icc 0 b') ∧
      (∀ t ∈ Icc 0 b', 1 ≤ N' t) ∧ N' 0 ≤ Real.exp 1 ∧
      (4 / 5) * E ≤ energy (s'.u 0) ∧ energy (s'.u 0) ≤ (6 / 5) * E ∧
      ((k : ℝ) + 1) ≤ ∫ t in Icc 0 b', N' t ^ 2 ∧ ∫ t in Icc 0 b', (N' t)⁻¹ ≤ K₁ ∧
      (∀ η ≥ min (((k : ℝ) + 1)⁻¹) (E / 5), ∀ t ∈ Icc 0 b', ∃ x : R3,
        (∫ y in {y : R3 | R η / N' t ≤ ‖y - x‖},
          ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s'.u (τ' + t)) y (e3 j)‖ ^ 2) + (1 / 6) * ‖s'.u (τ' + t) y‖ ^ 6) ≤ η) ∧
        (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ N' t / R η ∨ R η * N' t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier (s'.u (τ' + t)) ξ‖ ^ 2 ≤ η)) ∧
      (∫ y in {y : R3 | R (E / 5) ≤ ‖y‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s'.u τ') y (e3 j)‖ ^ 2) + (1 / 6) * ‖s'.u τ' y‖ ^ 6) ≤ E / 5) ∧
      δ < ∫ ξ in {ξ : R3 | c_cut ≤ ‖ξ‖}, ‖fourier (s'.u τ') ξ‖ ^ 2 := by
  set η₀ : ℝ := min (((k : ℝ) + 1)⁻¹) (E / 5)
  have hη₀ : 0 < η₀ := lt_min (by positivity) (by positivity)
  obtain ⟨l, hl, s, t₀, b, hlt₀, ht₀b, hbl, N, hN_c, N₀, hN₀, hN_ge, hE_lo, hE_hi, hNt₀, hL_ge, hK_le, hTight, hMass⟩ :=
    hneg η₀ ((k : ℝ) + 1) hη₀ (by positivity)
  set lam : ℝ := N₀⁻¹
  have hlam : 0 < lam := inv_pos.mpr hN₀
  set l' : ℝ := (l - -l) / 2 / lam ^ 2
  obtain ⟨hl'_pos, s_sc, hs_sc⟩ := OMA.ScaleRescale3D.scaledSolution_exists s (a := -l) (b := l) le_rfl (by linarith) le_rfl hlam
  have hl'_eq : l' = l * N₀ ^ 2 := by dsimp only [l', lam]; field_simp [hN₀.ne']; ring
  have hm0 : ((-l) + l) / 2 = (0 : ℝ) := by ring
  have hs_sc0 : s_sc.u = OMA.ScaleRescale3D.scaledU s 0 lam := by
    rw [hs_sc, hm0]
  set τ' : ℝ := N₀ ^ 2 * t₀
  set b' : ℝ := N₀ ^ 2 * (b - t₀)
  let N' : ℝ → ℝ := fun t => lam * N (t₀ + lam ^ 2 * t)
  have hb'_pos : 0 < b' := mul_pos (sq_pos_of_pos hN₀) (sub_pos.mpr ht₀b)
  have hτ'_lo : -l' ≤ τ' := by
    rw [hl'_eq]; dsimp only [τ']; nlinarith [sq_nonneg N₀]
  have hτ'b'_hi : τ' + b' ≤ l' := by
    rw [hl'_eq]; dsimp only [τ', b']; nlinarith [sq_nonneg N₀]
  have htime_map : ∀ t : ℝ, 0 + lam ^ 2 * (τ' + t) = t₀ + lam ^ 2 * t := fun t => by
    dsimp only [τ', lam]; field_simp [hN₀.ne']; ring
  have htime_mem : ∀ t ∈ Icc 0 b', t₀ + lam ^ 2 * t ∈ Icc t₀ b := fun t ht => by
    have h1 : lam ^ 2 * b' = b - t₀ := by dsimp only [b', lam]; field_simp [hN₀.ne']
    have h2 : 0 ≤ lam ^ 2 * t := mul_nonneg (sq_nonneg _) ht.1
    have h3 : lam ^ 2 * t ≤ b - t₀ := by rw [← h1]; exact mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)
    exact ⟨by linarith, by linarith⟩
  -- Pick spatial center `x₀` at time `τ'` for `η = E / 5` on `s_sc`, then shift by `x₀`!
  have hE5_ge : η₀ ≤ E / 5 := min_le_right _ _
  obtain ⟨x_raw, hphys_E5, _⟩ := hTight (E / 5) hE5_ge t₀ (left_mem_Icc.mpr ht₀b.le)
  set x₀ : R3 := lam⁻¹ • x_raw
  obtain ⟨s', hs'⟩ := shiftedSolution_exists s_sc x₀
  refine ⟨l', τ', b', s', N', hl'_pos, hτ'_lo, hb'_pos, hτ'b'_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ContinuousOn N' (Icc 0 b')
    exact continuousOn_const.mul (hN_c.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn htime_mem)
  · -- ∀ t ∈ Icc 0 b', 1 ≤ N' t
    intro t ht; dsimp only [N', lam]; rw [inv_mul_eq_div, one_le_div hN₀]; exact hN_ge _ (htime_mem t ht)
  · -- N' 0 ≤ Real.exp 1
    dsimp only [N', lam]; simp only [mul_zero, add_zero]
    rw [inv_mul_eq_div, div_le_iff₀ hN₀]; exact hNt₀
  · -- (4/5) * E ≤ energy (s'.u 0)
    have h0_mem : (0 : ℝ) ∈ Icc (-l') l' := ⟨by linarith, hl'_pos.le⟩
    obtain ⟨ψ, hψ⟩ := s_sc.schwartz 0 h0_mem
    obtain ⟨ψ0, hψ0⟩ := s.schwartz 0 ⟨by linarith, hl.le⟩
    rw [hs', energy_shiftU s_sc x₀ (fun y => by rw [hψ]; exact ψ.differentiableAt), hs_sc0,
      OMA.ScaleRescale3D.energy_scaledU s hlam (fun y => by simpa [hψ0] using ψ0.differentiableAt)]
    simpa using hE_lo
  · -- energy (s'.u 0) ≤ (6/5) * E
    have h0_mem : (0 : ℝ) ∈ Icc (-l') l' := ⟨by linarith, hl'_pos.le⟩
    obtain ⟨ψ, hψ⟩ := s_sc.schwartz 0 h0_mem
    obtain ⟨ψ0, hψ0⟩ := s.schwartz 0 ⟨by linarith, hl.le⟩
    rw [hs', energy_shiftU s_sc x₀ (fun y => by rw [hψ]; exact ψ.differentiableAt), hs_sc0,
      OMA.ScaleRescale3D.energy_scaledU s hlam (fun y => by simpa [hψ0] using ψ0.differentiableAt)]
    simpa using hE_hi
  · -- k + 1 ≤ ∫ t in Icc 0 b', N' t ^ 2
    have heq : ∫ t in Icc 0 b', N' t ^ 2 = ∫ r in Icc t₀ b, N r ^ 2 := by
      have h1 : (fun t : ℝ => N' t ^ 2) = fun t => lam ^ 2 * N (t₀ + lam ^ 2 * t) ^ 2 := by
        ext t; dsimp only [N']; ring
      rw [h1, integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hb'_pos.le, ← intervalIntegral.integral_of_le ht₀b.le]
      have hch := intervalIntegral.integral_comp_mul_add (f := fun r => N r ^ 2) (a := (0 : ℝ)) (b := b') (c := lam ^ 2) (d := t₀) (by positivity)
      have hbd1 : lam ^ 2 * 0 + t₀ = t₀ := by ring
      have hbd2 : lam ^ 2 * b' + t₀ = b := by dsimp only [b', lam]; field_simp [hN₀.ne']; ring
      rw [hbd1, hbd2, smul_eq_mul] at hch
      have hcomm : (fun x => N (t₀ + lam ^ 2 * x) ^ 2) = fun x => N (lam ^ 2 * x + t₀) ^ 2 := by ext x; ring_nf
      rw [hcomm, hch, ← mul_assoc, mul_inv_cancel₀ (by positivity : (lam ^ 2 : ℝ) ≠ 0), one_mul]
    rw [heq]; exact hL_ge
  · -- ∫ t in Icc 0 b', (N' t)⁻¹ ≤ K₁
    have heq : ∫ t in Icc 0 b', (N' t)⁻¹ = N₀ ^ 3 * ∫ r in Icc t₀ b, (N r)⁻¹ := by
      have h1 : (fun t : ℝ => (N' t)⁻¹) = fun t => N₀ * (N (t₀ + lam ^ 2 * t))⁻¹ := by
        ext t; dsimp only [N', lam]; rw [mul_inv, inv_inv]
      rw [h1, integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hb'_pos.le, ← intervalIntegral.integral_of_le ht₀b.le]
      have hch := intervalIntegral.integral_comp_mul_add (f := fun r => (N r)⁻¹) (a := (0 : ℝ)) (b := b') (c := lam ^ 2) (d := t₀) (by positivity)
      have hbd1 : lam ^ 2 * 0 + t₀ = t₀ := by ring
      have hbd2 : lam ^ 2 * b' + t₀ = b := by dsimp only [b', lam]; field_simp [hN₀.ne']; ring
      rw [hbd1, hbd2, smul_eq_mul] at hch
      have hcomm : (fun x => (N (t₀ + lam ^ 2 * x))⁻¹) = fun x => (N (lam ^ 2 * x + t₀))⁻¹ := by ext x; ring_nf
      rw [hcomm, hch, ← mul_assoc]
      have hpow : N₀ * (lam ^ 2)⁻¹ = N₀ ^ 3 := by dsimp only [lam]; field_simp [hN₀.ne']
      rw [hpow]
    rw [heq]; exact hK_le
  · -- Tightness on [0, b']
    intro η hη t ht
    set r : ℝ := t₀ + lam ^ 2 * t
    have hr_mem : r ∈ Icc t₀ b := htime_mem t ht
    have hr_l : r ∈ Icc (-l) l := ⟨hlt₀.trans hr_mem.1, hr_mem.2.trans hbl⟩
    have hτt_l : τ' + t ∈ Icc (-l') l' := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨ψ, hψ⟩ := s_sc.schwartz (τ' + t) hτt_l
    obtain ⟨ψr, hψr⟩ := s.schwartz r hr_l
    obtain ⟨xr, hpr, hfr⟩ := hTight η hη r hr_mem
    refine ⟨lam⁻¹ • xr - x₀, ?_, ?_⟩
    · dsimp only [e3]
      rw [hs', phys_tail_shiftU s_sc x₀ (fun y => by rw [hψ]; exact ψ.differentiableAt), hs_sc0]
      have hrad : R η / N' t = (R η / N r) / lam := by dsimp only [N', r]; rw [div_div, mul_comm lam]
      rw [hrad, OMA.ScaleRescale3D.phys_tail_scaledU s hlam (fun y => by rw [htime_map t, hψr]; exact ψr.differentiableAt)]
      simpa only [htime_map t, e3] using hpr
    · have hnorm_eq : ∀ ξ : R3, ‖fourier (s'.u (τ' + t)) ξ‖ = ‖fourier (OMA.ScaleRescale3D.scaledU s 0 lam (τ' + t)) ξ‖ := fun ξ => by
        rw [hs', norm_fourier_shiftU, hs_sc0]
      simp_rw [hnorm_eq]
      have hset : {ξ : R3 | ‖ξ‖ ≤ N' t / R η ∨ R η * N' t ≤ ‖ξ‖} =
          {ξ : R3 | ‖ξ‖ ≤ lam * (N r / R η) ∨ lam * (R η * N r) ≤ ‖ξ‖} := by
        ext ξ; dsimp only [N', r]; simp only [mem_setOf_eq]; rw [mul_div_assoc, mul_left_comm]
      rw [hset, OMA.ScaleRescale3D.freq_tail_scaledU s hlam]
      simpa only [htime_map t] using hfr
  · -- Pinned at `0` for `E / 5` at time `τ'`
    have hτ'_mem : τ' ∈ Icc (-l') l' := ⟨hτ'_lo, by linarith⟩
    have ht₀_l : t₀ ∈ Icc (-l) l := ⟨hlt₀, ht₀b.le.trans hbl⟩
    obtain ⟨ψ, hψ⟩ := s_sc.schwartz τ' hτ'_mem
    obtain ⟨ψ0, hψ0⟩ := s.schwartz t₀ ht₀_l
    have hsub_r : {y : R3 | R (E / 5) ≤ ‖y‖} ⊆ {y : R3 | R (E / 5) / N' 0 ≤ ‖y - (x₀ - x₀)‖} := fun y hy => by
      simp only [mem_setOf_eq, sub_self, sub_zero] at hy ⊢
      have hN'0 : 1 ≤ N' 0 := by
        dsimp only [N', lam]; simp only [mul_zero, add_zero]
        rw [inv_mul_eq_div, one_le_div hN₀]; exact hN_ge t₀ (left_mem_Icc.mpr ht₀b.le)
      have hRpos : 0 ≤ R (E / 5) := by linarith [hR (E / 5) (by positivity)]
      exact (div_le_self hRpos hN'0).trans hy
    have hefun_int : Integrable (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (s'.u τ') y (e3 j)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖s'.u τ' y‖ ^ 6) volume := by
      obtain ⟨φ, hφ⟩ := s'.schwartz τ' hτ'_mem
      rw [hφ]
      have hkin : ∀ j : Fin 3, Integrable (fun y : R3 => ‖fderiv ℝ (φ : R3 → ℂ) y (e3 j)‖ ^ 2) volume := fun j => by
        have hm := (schwartzPdc j φ).memLp 2 volume
        simpa [schwartzPdc_apply, pdc, Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
      exact ((integrable_finset_sum Finset.univ fun j _ => hkin j).const_mul _).add
        ((schwartz_integrable_pow φ 6 (by norm_num)).const_mul _)
    refine (setIntegral_mono_set hefun_int.integrableOn (ae_of_all _ fun y => by
      have : 0 ≤ ∑ j : Fin 3, ‖fderiv ℝ (s'.u τ') y (e3 j)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity) (Eventually.of_forall hsub_r)).trans ?_
    change ∫ y in {y : R3 | R (E / 5) / N' 0 ≤ ‖y - (x₀ - x₀)‖},
      ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (s'.u τ') y (EuclideanSpace.single j 1)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖s'.u τ' y‖ ^ 6) ≤ E / 5
    rw [hs', phys_tail_shiftU s_sc x₀ (fun y => by rw [hψ]; exact ψ.differentiableAt), hs_sc0]
    have hrad : R (E / 5) / N' 0 = (R (E / 5) / N t₀) / lam := by
      dsimp only [N']; simp only [mul_zero, add_zero]; rw [div_div, mul_comm lam]
    rw [hrad]
    dsimp only [x₀]
    rw [OMA.ScaleRescale3D.phys_tail_scaledU s hlam (fun y => by
      have h0 : 0 + lam ^ 2 * τ' = t₀ := by simpa using htime_map 0
      rw [h0, hψ0]; exact ψ0.differentiableAt)]
    have h0 : 0 + lam ^ 2 * τ' = t₀ := by simpa using htime_map 0
    simpa only [h0, e3] using hphys_E5
  · -- Lower mass bound at `τ'`
    have hnorm_eq : ∀ ξ : R3, ‖fourier (s'.u τ') ξ‖ ^ 2 =
        (lam * (lam ^ 6)⁻¹) * ‖fourier (s.u t₀) (lam⁻¹ • ξ)‖ ^ 2 := fun ξ => by
      rw [hs', norm_fourier_shiftU, hs_sc0, OMA.ScaleRescale3D.fourier_scaledU s hlam ξ]
      have h0 : 0 + lam ^ 2 * τ' = t₀ := by simpa using htime_map 0
      rw [h0, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt lam * (lam ^ 3)⁻¹),
        mul_pow, Real.sq_sqrt hlam.le, inv_pow, ← pow_mul]
    simp_rw [hnorm_eq]
    rw [integral_const_mul,
      Measure.setIntegral_comp_smul_of_pos (μ := volume)
        (f := fun ζ : R3 => ‖fourier (s.u t₀) ζ‖ ^ 2)
        (s := {ξ : R3 | c_cut ≤ ‖ξ‖}) (inv_pos.mpr hlam),
      OMA.ScaleRescale3D.finrank_R3, smul_eq_mul, ← mul_assoc]
    have hcoef : lam * (lam ^ 6)⁻¹ * (lam⁻¹ ^ 3)⁻¹ = N₀ ^ 2 := by dsimp only [lam]; field_simp [hN₀.ne']
    have hset : lam⁻¹ • {ξ : R3 | c_cut ≤ ‖ξ‖} = {ζ : R3 | c_cut * N₀ ≤ ‖ζ‖} := by
      ext ζ; rw [mem_smul_set_iff_inv_smul_mem₀ (inv_pos.mpr hlam).ne', inv_inv]
      simp only [mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      dsimp only [lam]; rw [inv_mul_eq_div, le_div_iff₀ hN₀]
    rw [hcoef, hset]; exact hMass

set_option maxHeartbeats 800000 in
lemma cascade_h2_h1_extract {E K₁ c_cut δ : ℝ} (hE : 0 < E) (hK₁ : 0 < K₁) (hc_cut : 0 < c_cut) (hδ : 0 < δ)
    (R : ℝ → ℝ) (hR : ∀ η > (0 : ℝ), 1 ≤ R η)
    (l τ b : ℕ → ℝ) (s : ∀ k, LocalSchwartzSolution (l k)) (N : ℕ → ℝ → ℝ)
    (hspec : ∀ k : ℕ, 0 < l k ∧ -(l k) ≤ τ k ∧ 0 < b k ∧ τ k + b k ≤ l k ∧ ContinuousOn (N k) (Icc 0 (b k)) ∧
      (∀ t ∈ Icc 0 (b k), 1 ≤ N k t) ∧ N k 0 ≤ Real.exp 1 ∧
      (4 / 5) * E ≤ energy ((s k).u 0) ∧ energy ((s k).u 0) ≤ (6 / 5) * E ∧
      ((k : ℝ) + 1) ≤ ∫ t in Icc 0 (b k), N k t ^ 2 ∧ ∫ t in Icc 0 (b k), (N k t)⁻¹ ≤ K₁ ∧
      (∀ η ≥ min (((k : ℝ) + 1)⁻¹) (E / 5), ∀ t ∈ Icc 0 (b k), ∃ x : R3,
        (∫ y in {y : R3 | R η / N k t ≤ ‖y - x‖},
          ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ ((s k).u (τ k + t)) y (e3 j)‖ ^ 2) + (1 / 6) * ‖(s k).u (τ k + t) y‖ ^ 6) ≤ η) ∧
        (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ N k t / R η ∨ R η * N k t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2 ≤ η)) ∧
      (∫ y in {y : R3 | R (E / 5) ≤ ‖y‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ ((s k).u (τ k)) y (e3 j)‖ ^ 2) + (1 / 6) * ‖(s k).u (τ k) y‖ ^ 6) ≤ E / 5) ∧
      δ < ∫ ξ in {ξ : R3 | c_cut ≤ ‖ξ‖}, ‖fourier ((s k).u (τ k)) ξ‖ ^ 2) :
    ∃ uhat0 : R3 → ℂ, ∃ l' τ' b' : ℕ → ℝ, ∃ s' : ∀ k, LocalSchwartzSolution (l' k), ∃ N' : ℕ → ℝ → ℝ,
      (AEStronglyMeasurable uhat0 volume ∧ Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖uhat0 ξ‖ ^ 2)) ∧
      (∀ k, 0 < l' k ∧ -(l' k) ≤ τ' k ∧ 0 < b' k ∧ τ' k + b' k ≤ l' k ∧ ContinuousOn (N' k) (Icc 0 (b' k)) ∧
        (∀ t ∈ Icc 0 (b' k), 1 ≤ N' k t) ∧ N' k 0 ≤ Real.exp 1 ∧
        (4 / 5) * E ≤ energy ((s' k).u 0) ∧ energy ((s' k).u 0) ≤ (6 / 5) * E ∧
        (k + 1 : ℝ) ≤ ∫ t in Icc 0 (b' k), N' k t ^ 2 ∧ ∫ t in Icc 0 (b' k), (N' k t)⁻¹ ≤ K₁ ∧
        (∀ η ≥ ((k + 1 : ℝ))⁻¹, ∀ t ∈ Icc 0 (b' k), ∃ x : R3,
          (∫ y in {y : R3 | R η / N' k t ≤ ‖y - x‖},
            ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ ((s' k).u (τ' k + t)) y (e3 j)‖ ^ 2) + (1 / 6) * ‖(s' k).u (τ' k + t) y‖ ^ 6) ≤ η) ∧
          (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ N' k t / R η ∨ R η * N' k t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier ((s' k).u (τ' k + t)) ξ‖ ^ 2 ≤ η))) ∧
      (∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∫ ξ, ‖ξ‖ ^ 2 * ‖fourier ((s' k).u (τ' k)) ξ - uhat0 ξ‖ ^ 2 ≤ ε) ∧
      δ ≤ ∫ ξ in {ξ : R3 | c_cut ≤ ‖ξ‖}, ‖uhat0 ξ‖ ^ 2 := by
  -- Extract Schwartz initial data `g k : SchwartzMap R3 ℂ` with `(g k : R3 → ℂ) = (s k).u (τ k)`!
  have hg_ex : ∀ k : ℕ, ∃ g : SchwartzMap R3 ℂ, (s k).u (τ k) = g := fun k =>
    (s k).schwartz (τ k) ⟨(hspec k).2.1, by linarith [(hspec k).2.2.1, (hspec k).2.2.2.1]⟩
  let g : ℕ → SchwartzMap R3 ℂ := fun k => (hg_ex k).choose
  have hg_eq : ∀ k : ℕ, (s k).u (τ k) = (g k : R3 → ℂ) := fun k => (hg_ex k).choose_spec
  have hEg_eq : ∀ k : ℕ, energy (g k : R3 → ℂ) = energy ((s k).u 0) := fun k => by
    rw [← hg_eq k]
    exact OMA.Energy3D.energy_conservation (hspec k).1 (s k) ⟨(hspec k).2.1, by linarith [(hspec k).2.2.1, (hspec k).2.2.2.1]⟩
  have hL6_g : ∀ k : ℕ, ∫ y : R3, ‖(g k : R3 → ℂ) y‖ ^ 6 ≤ 8 * E := fun k => by
    have hE_hi : energy (g k : R3 → ℂ) ≤ (6 / 5) * E := by rw [hEg_eq k]; exact (hspec k).2.2.2.2.2.2.2.2.1
    have hkin : ∀ j : Fin 3, Integrable (fun y : R3 => ‖fderiv ℝ (g k : R3 → ℂ) y (e3 j)‖ ^ 2) volume := fun j => by
      have hm := (schwartzPdc j (g k)).memLp 2 volume
      simpa [schwartzPdc_apply, pdc, Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
    have h1 : (1 / 6 : ℝ) * ∫ y : R3, ‖(g k : R3 → ℂ) y‖ ^ 6 ≤ energy (g k : R3 → ℂ) := by
      unfold energy
      rw [← integral_const_mul]
      exact integral_mono ((schwartz_integrable_pow (g k) 6 (by norm_num)).const_mul _)
        (((integrable_finset_sum Finset.univ fun j _ => hkin j).const_mul _).add
          ((schwartz_integrable_pow (g k) 6 (by norm_num)).const_mul _)) fun y => by
        have hnn : 0 ≤ ∑ j : Fin 3, ‖fderiv ℝ (g k : R3 → ℂ) y (e3 j)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        dsimp only [Pi.add_apply, e3] at hnn ⊢; linarith
    linarith
  -- Step 2: Uniform spatial cutoff radii `M m` and frequency bounds for `η m = min ((m + 1)⁻¹) (E / 5)`!
  let ηs : ℕ → ℝ := fun m => min (((m : ℝ) + 1)⁻¹) (E / 5)
  have hηs_pos : ∀ m : ℕ, 0 < ηs m := fun m => lt_min (by positivity) (by positivity)
  have hηs_le : ∀ m : ℕ, ηs m ≤ E / 5 := fun m => min_le_right _ _
  have hηs_tendsto : Tendsto ηs atTop (𝓝 0) :=
    squeeze_zero (fun m => (hηs_pos m).le) (fun m => min_le_left _ _)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  let Ms : ℕ → ℝ := fun m => R (E / 5) + 2 * R (ηs m)
  have hMs_pos : ∀ m : ℕ, 0 < Ms m := fun m => by
    dsimp only [Ms]; linarith [hR (E / 5) (by positivity), hR (ηs m) (hηs_pos m)]
  -- For `k ≥ m`, `g k` has physical tail `≤ ηs m` outside `Ms m` and frequency tail `≤ ηs m` outside `exp 1 * R (ηs m)`!
  have hphys_pin : ∀ m k : ℕ, m ≤ k →
      ∫ y in {y : R3 | Ms m ≤ ‖y‖},
        ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (g k : R3 → ℂ) y (e3 j)‖ ^ 2) + (1 / 6 : ℝ) * ‖(g k : R3 → ℂ) y‖ ^ 6) ≤ ηs m := fun m k hmk => by
    have hη_ge : min (((k : ℝ) + 1)⁻¹) (E / 5) ≤ ηs m := by
      dsimp only [ηs]
      refine min_le_min ?_ le_rfl
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmk 1)
    obtain ⟨x₂, hphys₂, _⟩ := (hspec k).2.2.2.2.2.2.2.2.2.2.2.1 (ηs m) hη_ge 0 (left_mem_Icc.mpr (hspec k).2.2.1.le)
    simp only [add_zero, hg_eq k] at hphys₂
    have hN0_ge : 1 ≤ N k 0 := (hspec k).2.2.2.2.2.1 0 (left_mem_Icc.mpr (hspec k).2.2.1.le)
    have hsub₂ : {y : R3 | R (ηs m) ≤ ‖y - x₂‖} ⊆ {y : R3 | R (ηs m) / N k 0 ≤ ‖y - x₂‖} := fun y hy =>
      (div_le_self (by linarith [hR (ηs m) (hηs_pos m)]) hN0_ge).trans hy
    have hefun_int : Integrable (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (g k : R3 → ℂ) y (e3 j)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖(g k : R3 → ℂ) y‖ ^ 6) volume := by
      have hkin : ∀ j : Fin 3, Integrable (fun y : R3 => ‖fderiv ℝ (g k : R3 → ℂ) y (e3 j)‖ ^ 2) volume := fun j => by
        have hm := (schwartzPdc j (g k)).memLp 2 volume
        simpa [schwartzPdc_apply, pdc, Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
      exact ((integrable_finset_sum Finset.univ fun j _ => hkin j).const_mul _).add
        ((schwartz_integrable_pow (g k) 6 (by norm_num)).const_mul _)
    have hphys₂' : ∫ y in {y : R3 | R (ηs m) ≤ ‖y - x₂‖},
        ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (g k : R3 → ℂ) y (e3 j)‖ ^ 2) + (1 / 6 : ℝ) * ‖(g k : R3 → ℂ) y‖ ^ 6) ≤ ηs m :=
      (setIntegral_mono_set hefun_int.integrableOn (ae_of_all _ fun y => by
        have : 0 ≤ ∑ j : Fin 3, ‖fderiv ℝ (g k : R3 → ℂ) y (e3 j)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity) (Eventually.of_forall hsub₂)).trans hphys₂
    have hpin0 := (hspec k).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hg_eq k] at hpin0
    exact tight_center_pinning hE (hηs_le m) (g k) (by rw [hEg_eq k]; exact (hspec k).2.2.2.2.2.2.2.1) hpin0 hphys₂'
  have hfreq_hi : ∀ m k : ℕ, m ≤ k →
      ∫ ξ in {ξ : R3 | Real.exp 1 * R (ηs m) ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier (g k : R3 → ℂ) ξ‖ ^ 2 ≤ ηs m := fun m k hmk => by
    have hη_ge : min (((k : ℝ) + 1)⁻¹) (E / 5) ≤ ηs m :=
      min_le_min (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmk 1)) le_rfl
    obtain ⟨_, _, hfr⟩ := (hspec k).2.2.2.2.2.2.2.2.2.2.2.1 (ηs m) hη_ge 0 (left_mem_Icc.mpr (hspec k).2.2.1.le)
    simp only [add_zero, hg_eq k] at hfr
    have hsub : {ξ : R3 | Real.exp 1 * R (ηs m) ≤ ‖ξ‖} ⊆ {ξ : R3 | ‖ξ‖ ≤ N k 0 / R (ηs m) ∨ R (ηs m) * N k 0 ≤ ‖ξ‖} := fun ξ hξ => by
      right; simp only [mem_setOf_eq] at hξ ⊢
      have hNle : N k 0 ≤ Real.exp 1 := (hspec k).2.2.2.2.2.2.1
      have hRnn : 0 ≤ R (ηs m) := by linarith [hR (ηs m) (hηs_pos m)]
      nlinarith
    exact (setIntegral_mono_set (OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq (g k)).integrableOn
      (ae_of_all _ fun _ => by positivity) (Eventually.of_forall hsub)).trans hfr
  -- Step 3: Cantor diagonal subsequence `φ` making `fourier (bumpM (Ms m) · g (φ k))` converge on a countable dense `D ⊆ R3`!
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense R3
  have hD_ne : D.Nonempty := hD_dense.nonempty
  obtain ⟨d, hd_surj⟩ := hD_cnt.exists_eq_range hD_ne
  let F_cut : ℕ → ℕ → R3 → ℂ := fun m k ξ => fourier (fun y => ((bumpM (Ms m) y : ℝ) : ℂ) * g k y) ξ
  -- Uniform bound and Lipschitz constant for `F_cut m k` (depends only on `m`, NOT `k`!)
  have hLip_ex : ∀ m : ℕ, ∃ C_m L_m : ℝ, 0 < C_m ∧ 0 < L_m ∧
      (∀ k : ℕ, ∀ ξ : R3, ‖F_cut m k ξ‖ ≤ C_m) ∧
      (∀ k : ℕ, ∀ ξ₁ ξ₂ : R3, ‖F_cut m k ξ₁ - F_cut m k ξ₂‖ ≤ L_m * ‖ξ₁ - ξ₂‖) := fun m => by
    set V1 : ℝ := (volume (Metric.closedBall (0 : R3) 1)).toReal
    have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
    set C_m : ℝ := 8 * V1 * (Ms m) ^ 3 + 8 * E + 1
    set L_m : ℝ := 4 * Real.pi * (Ms m) * C_m + 1
    have hMs_m := hMs_pos m
    exact ⟨C_m, L_m, by positivity, by positivity,
      fun k => (fourier_bumpM_lipschitz hMs_m hE (g k) (hL6_g k)).1,
      fun k => (fourier_bumpM_lipschitz hMs_m hE (g k) (hL6_g k)).2⟩
  obtain ⟨φ, hφ_mono, hφ_conv⟩ := cantor_diagonal_complex
    (fun p k => F_cut (Nat.unpair p).1 k (d (Nat.unpair p).2))
    (fun p => by
      obtain ⟨C_m, _, _, _, hC, _⟩ := hLip_ex (Nat.unpair p).1
      exact ⟨C_m, fun k => hC k _⟩)
  -- Step 4: Prove `w k : Lp ℂ 2 volume` (`ξ ↦ (‖ξ‖ : ℂ) * fourier (g (φ k)) ξ`) is Cauchy in `Lp ℂ 2 volume`!
  obtain ⟨C_tail, hCtail_pos, htail_H1⟩ := bumpM_tail_H1_bound
  have hw_mem : ∀ k : ℕ, MemLp (fun ξ : R3 => ((‖ξ‖ : ℝ) : ℂ) * fourier (g (φ k) : R3 → ℂ) ξ) 2 volume := fun k => by
    refine memLp_two_iff_integrable_sq_norm ?_ |>.mpr ?_
    · exact (Complex.ofRealCLM.continuous.comp continuous_norm |>.mul (OMA.ScaleRescale3D.schwartzFourier (g (φ k))).continuous).aestronglyMeasurable
    · refine (OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq (g (φ k))).congr (ae_of_all _ fun ξ => ?_)
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
  let w : ℕ → Lp ℂ 2 volume := fun k => (hw_mem k).toLp _
  have hw_cauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    -- Choose `m` large enough that `4 * ηs m + 6 * C_tail * (ηs m + (ηs m)^(1/3)) < ε^2 / 4`!
    have hlim_err : Tendsto (fun m : ℕ => 4 * ηs m + 6 * C_tail * (ηs m + (ηs m) ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (ηs m) ^ (1 / 3 : ℝ)) atTop (𝓝 ((0 : ℝ) ^ (1 / 3 : ℝ))) :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).continuousAt.tendsto.comp hηs_tendsto
      rw [Real.zero_rpow (by norm_num)] at h1
      simpa using (hηs_tendsto.const_mul 4).add ((hηs_tendsto.add h1).const_mul (6 * C_tail))
    rw [Metric.tendsto_atTop] at hlim_err
    obtain ⟨m, hm⟩ := hlim_err (ε ^ 2 / 4) (by positivity)
    have herr_m : 4 * ηs m + 6 * C_tail * (ηs m + (ηs m) ^ (1 / 3 : ℝ)) < ε ^ 2 / 4 := by
      have h1 := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hηs_pos m; positivity)] at h1
      exact h1
    set Λ : ℝ := Real.exp 1 * R (ηs m)
    have hΛ_pos : 0 < Λ := mul_pos (Real.exp_pos 1) (by linarith [hR (ηs m) (hηs_pos m)])
    set VΛ : ℝ := (volume (Metric.closedBall (0 : R3) Λ)).toReal
    have hVΛ_nn : 0 ≤ VΛ := ENNReal.toReal_nonneg
    obtain ⟨_, L_m, _, hLm_pos, _, hLm_lip⟩ := hLip_ex m
    have hunif := uniform_cauchy_of_lipschitz_dense hLm_pos hΛ_pos hD_dense (fun k => F_cut m (φ k))
      (fun k => hLm_lip (φ k)) (fun x hx => by
        rw [hd_surj] at hx; obtain ⟨j, rfl⟩ := hx
        have h1 := hφ_conv (Nat.pair m j)
        simpa [Nat.unpair_pair] using h1)
    set δ_u : ℝ := ε / (4 * Real.sqrt (3 * Λ ^ 2 * VΛ + 1))
    have hδu_pos : 0 < δ_u := by positivity
    obtain ⟨K₁, hK₁⟩ := hunif δ_u hδu_pos
    refine ⟨max K₁ m, fun k hk j hj => ?_⟩
    have hkm : m ≤ φ k := (le_max_right K₁ m).trans (hk.trans (hφ_mono.id_le k))
    have hjm : m ≤ φ j := (le_max_right K₁ m).trans (hj.trans (hφ_mono.id_le j))
    have hdist_sq : dist (w k) (w j) ^ 2 =
        ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2 := by
      rw [dist_eq_norm, Lp.norm_def]
      have hsub_ae : ((w k - w j : Lp ℂ 2 volume) : R3 → ℂ) =ᵐ[volume]
          fun ξ => ((‖ξ‖ : ℝ) : ℂ) * (fourier (g (φ k) : R3 → ℂ) ξ - fourier (g (φ j) : R3 → ℂ) ξ) := by
        filter_upwards [Lp.coeFn_sub (w k) (w j), (hw_mem k).coeFn_toLp, (hw_mem j).coeFn_toLp] with ξ h1 h2 h3
        simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2, h3]; ring
      have hint_sub : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2) volume := by
        have hm2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (w k - w j))).mp (Lp.memLp (w k - w j))
        refine hm2.congr (hsub_ae.mono fun ξ hξ => ?_)
        dsimp only; rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg]
      have hhalf : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
      rw [hhalf, Real.rpow_one]
      have hlint : ∫⁻ ξ : R3, ‖((w k - w j : Lp ℂ 2 volume) : R3 → ℂ) ξ‖ₑ ^ (2 : ℝ) =
          ∫⁻ ξ : R3, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2) :=
        lintegral_congr_ae (hsub_ae.mono fun ξ hξ => by
          dsimp only; rw [hξ]; dsimp only
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow])
      rw [hlint, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity) hint_sub.aestronglyMeasurable]
    -- Split `∫` into `closedBall 0 Λ` and `{Λ < ‖ξ‖}`!
    have hsplit : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2 < ε ^ 2 := by
      set B : Set R3 := Metric.closedBall (0 : R3) Λ
      have hBm : MeasurableSet B := measurableSet_closedBall
      have hint_diff : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2) volume := by
        have hdom := ((OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq (g (φ k))).add
          (OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq (g (φ j)))).const_mul 2
        refine hdom.mono' ((continuous_norm.pow 2).mul (((OMA.ScaleRescale3D.schwartzFourier (g (φ k))).continuous.sub (OMA.ScaleRescale3D.schwartzFourier (g (φ j))).continuous).norm.pow 2)).aestronglyMeasurable
          (ae_of_all _ fun ξ => by
            rw [Real.norm_of_nonneg (by positivity)]
            have h1 : ‖fourier (g (φ k) : R3 → ℂ) ξ - fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2 ≤
                2 * ‖fourier (g (φ k) : R3 → ℂ) ξ‖ ^ 2 + 2 * ‖fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2 := by
              have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (fourier (g (φ k) : R3 → ℂ) ξ) (fourier (g (φ j) : R3 → ℂ) ξ)) 2
              nlinarith [sq_nonneg (‖fourier (g (φ k) : R3 → ℂ) ξ‖ - ‖fourier (g (φ j) : R3 → ℂ) ξ‖)]
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ‖ξ‖])
      rw [← integral_add_compl hBm hint_diff]
      -- Outer piece `Bᶜ`: `≤ 2 * ηs m + 2 * ηs m = 4 * ηs m`
      have hout : ∫ ξ in Bᶜ, ‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2 ≤ 4 * ηs m := by
        have hsub_c : Bᶜ ⊆ {ξ : R3 | Λ ≤ ‖ξ‖} := fun ξ hξ => by
          have : Λ < ‖ξ‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hξ
          exact this.le
        have hdom_c : IntegrableOn (fun ξ : R3 => 2 * (‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ‖ ^ 2) +
            2 * (‖ξ‖ ^ 2 * ‖fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2)) Bᶜ volume :=
          ((OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq (g (φ k))).integrableOn.const_mul 2).add
            ((OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq (g (φ j))).integrableOn.const_mul 2)
        have h1 := setIntegral_mono_on hint_diff.integrableOn hdom_c hBm.compl fun ξ _ => by
          have hsq : ‖fourier (g (φ k) : R3 → ℂ) ξ - fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2 ≤
              2 * ‖fourier (g (φ k) : R3 → ℂ) ξ‖ ^ 2 + 2 * ‖fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (fourier (g (φ k) : R3 → ℂ) ξ) (fourier (g (φ j) : R3 → ℂ) ξ)) 2
            nlinarith [sq_nonneg (‖fourier (g (φ k) : R3 → ℂ) ξ‖ - ‖fourier (g (φ j) : R3 → ℂ) ξ‖)]
          nlinarith [sq_nonneg ‖ξ‖]
        rw [integral_add ((OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq (g (φ k))).integrableOn.const_mul 2)
          ((OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq (g (φ j))).integrableOn.const_mul 2),
          integral_const_mul, integral_const_mul] at h1
        have hk_out := (setIntegral_mono_set (OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq (g (φ k))).integrableOn
          (ae_of_all _ fun _ => by positivity) (Eventually.of_forall hsub_c)).trans (hfreq_hi m (φ k) hkm)
        have hj_out := (setIntegral_mono_set (OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq (g (φ j))).integrableOn
          (ae_of_all _ fun _ => by positivity) (Eventually.of_forall hsub_c)).trans (hfreq_hi m (φ j) hjm)
        calc ∫ ξ in Bᶜ, ‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2
            ≤ 2 * (∫ ξ in Bᶜ, ‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ‖ ^ 2) +
              2 * (∫ ξ in Bᶜ, ‖ξ‖ ^ 2 * ‖fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2) := h1
          _ ≤ 2 * ηs m + 2 * ηs m := add_le_add (mul_le_mul_of_nonneg_left hk_out zero_le_two) (mul_le_mul_of_nonneg_left hj_out zero_le_two)
          _ = 4 * ηs m := by ring
      -- Inner piece `B`: triangle inequality via `F_cut m (φ k)` and `F_cut m (φ j)`!
      have hin : ∫ ξ in B, ‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - fourier (g (φ j) : R3 → ℂ) ξ‖ ^ 2 ≤
          6 * C_tail * (ηs m + (ηs m) ^ (1 / 3 : ℝ)) + 3 * Λ ^ 2 * VΛ * δ_u ^ 2 := by
        have htri3 : ∀ a b c d : ℂ, ‖a - d‖ ^ 2 ≤ 3 * ‖a - b‖ ^ 2 + 3 * ‖b - c‖ ^ 2 + 3 * ‖c - d‖ ^ 2 := fun a b c d => by
          have h1 : ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by
            have ha := norm_add_le (a - b) (b - d); rw [sub_add_sub_cancel] at ha
            have hb := norm_add_le (b - c) (c - d); rw [sub_add_sub_cancel] at hb; linarith
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖), sq_nonneg (‖b - c‖ - ‖c - d‖), sq_nonneg (‖a - b‖ - ‖c - d‖)]
        have hi_rem : ∀ n : ℕ, Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (g n : R3 → ℂ) ξ - F_cut m n ξ‖ ^ 2) volume := fun n => by
          have hbm := bumpM_bounds (hMs_pos m)
          have hcut_cs : HasCompactSupport (fun y : R3 => ((bumpM (Ms m) y : ℝ) : ℂ) * g n y) :=
            (hbm.2.2.2.2.1.comp_left Complex.ofReal_zero).mul_right
          have hcut_cd : ContDiff ℝ ∞ (fun y : R3 => ((bumpM (Ms m) y : ℝ) : ℂ) * g n y) :=
            (Complex.ofRealCLM.contDiff.comp hbm.1).mul ((g n).smooth ⊤)
          let h_cut : SchwartzMap R3 ℂ := hcut_cs.toSchwartzMap hcut_cd
          have hcut_coe : (h_cut : R3 → ℂ) = fun y => ((bumpM (Ms m) y : ℝ) : ℂ) * g n y := rfl
          let h_rem : SchwartzMap R3 ℂ := g n - h_cut
          refine (OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq h_rem).congr (ae_of_all _ fun ξ => ?_)
          dsimp only; congr 2; dsimp only [F_cut]
          rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
          have hi1 : Integrable (fun y : R3 => Real.fourierChar (-(inner ℝ y ξ)) • (g n : R3 → ℂ) y) volume :=
            (g n).integrable.norm.mono' ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul (g n).continuous).aestronglyMeasurable
              (ae_of_all _ fun _ => by simp [Circle.smul_def, Circle.norm_coe])
          have hi2 : Integrable (fun y : R3 => Real.fourierChar (-(inner ℝ y ξ)) • (((bumpM (Ms m) y : ℝ) : ℂ) * g n y)) volume := by
            have hi2n : Integrable (fun y : R3 => ‖((bumpM (Ms m) y : ℝ) : ℂ) * g n y‖) volume := by
              simpa [hcut_coe] using h_cut.integrable.norm
            have hc2 : Continuous (fun y : R3 => ((bumpM (Ms m) y : ℝ) : ℂ) * g n y) := by
              simpa [hcut_coe] using h_cut.continuous
            exact hi2n.mono' ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul hc2).aestronglyMeasurable
              (ae_of_all _ fun _ => by simp [Circle.smul_def, Circle.norm_coe])
          rw [← integral_sub hi1 hi2]
          congr 1
          exact integral_congr_ae (ae_of_all _ fun y => by
            show Real.fourierChar (-(inner ℝ y ξ)) • (h_rem : R3 → ℂ) y =
              Real.fourierChar (-(inner ℝ y ξ)) • (g n : R3 → ℂ) y -
              Real.fourierChar (-(inner ℝ y ξ)) • (((bumpM (Ms m) y : ℝ) : ℂ) * g n y)
            simp only [h_rem, SchwartzMap.sub_apply, hcut_coe, smul_sub])
        have hdom_12 : IntegrableOn (fun ξ : R3 =>
            3 * (‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - F_cut m (φ k) ξ‖ ^ 2) +
            3 * (‖ξ‖ ^ 2 * ‖fourier (g (φ j) : R3 → ℂ) ξ - F_cut m (φ j) ξ‖ ^ 2)) B volume :=
          ((hi_rem (φ k)).integrableOn.const_mul 3).add ((hi_rem (φ j)).integrableOn.const_mul 3)
        have hdom_c : IntegrableOn (fun _ : R3 => (3 * Λ ^ 2 * δ_u ^ 2 : ℝ)) B volume :=
          integrableOn_const (hs := (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne)
        have hdom_in : IntegrableOn (fun ξ : R3 =>
            (3 * (‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - F_cut m (φ k) ξ‖ ^ 2) +
            3 * (‖ξ‖ ^ 2 * ‖fourier (g (φ j) : R3 → ℂ) ξ - F_cut m (φ j) ξ‖ ^ 2)) +
            (3 * Λ ^ 2 * δ_u ^ 2)) B volume := hdom_12.add hdom_c
        have hmono := setIntegral_mono_on hint_diff.integrableOn hdom_in hBm fun ξ hξ => by
          have hξ_le : ‖ξ‖ ≤ Λ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hξ
          have hξ_sq : ‖ξ‖ ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ_le 2
          have hu := hK₁ k ((le_max_left K₁ m).trans hk) j ((le_max_left K₁ m).trans hj) ξ hξ
          have hu_sq : ‖F_cut m (φ k) ξ - F_cut m (φ j) ξ‖ ^ 2 ≤ δ_u ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
          have h3 := htri3 (fourier (g (φ k) : R3 → ℂ) ξ) (F_cut m (φ k) ξ) (F_cut m (φ j) ξ) (fourier (g (φ j) : R3 → ℂ) ξ)
          rw [norm_sub_rev (F_cut m (φ j) ξ)] at h3
          have hmid : 3 * ‖ξ‖ ^ 2 * ‖F_cut m (φ k) ξ - F_cut m (φ j) ξ‖ ^ 2 ≤ 3 * Λ ^ 2 * δ_u ^ 2 := by
            have := mul_le_mul hξ_sq hu_sq (sq_nonneg _) (sq_nonneg Λ); linarith
          nlinarith [sq_nonneg ‖ξ‖]
        rw [integral_add hdom_12 hdom_c,
          integral_add ((hi_rem (φ k)).integrableOn.const_mul 3) ((hi_rem (φ j)).integrableOn.const_mul 3),
          integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hmono
        have hk_t := (setIntegral_le_integral (s := B) (hi_rem (φ k)) (ae_of_all _ fun _ => by positivity)).trans
          (htail_H1 (g (φ k)) (hMs_pos m) (hηs_pos m) (hphys_pin m (φ k) hkm))
        have hj_t := (setIntegral_le_integral (s := B) (hi_rem (φ j)) (ae_of_all _ fun _ => by positivity)).trans
          (htail_H1 (g (φ j)) (hMs_pos m) (hηs_pos m) (hphys_pin m (φ j) hjm))
        dsimp only [VΛ] at hmono ⊢; linarith
      have hmid_lt : 3 * Λ ^ 2 * VΛ * δ_u ^ 2 ≤ ε ^ 2 / 16 := by
        have hsq : (4 * Real.sqrt (3 * Λ ^ 2 * VΛ + 1)) ^ 2 = 16 * (3 * Λ ^ 2 * VΛ + 1) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
        have hpos : 0 < 16 * (3 * Λ ^ 2 * VΛ + 1) := by positivity
        dsimp only [δ_u]
        rw [div_pow, hsq, mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 16)]
        nlinarith [sq_nonneg ε, sq_nonneg Λ, hVΛ_nn]
      linarith [hout, hin, hmid_lt, herr_m, sq_pos_of_pos hε]
    have hnn : 0 ≤ dist (w k) (w j) := dist_nonneg
    nlinarith [hdist_sq, hsplit]
  -- Step 5: Complete `Lp ℂ 2 volume` → limit `w_lim`, define `uhat0 ξ := (‖ξ‖ : ℂ)⁻¹ * w_lim ξ`!
  obtain ⟨w_lim, hw_lim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  let uhat0 : R3 → ℂ := fun ξ => ((‖ξ‖ : ℝ) : ℂ)⁻¹ * (w_lim : R3 → ℂ) ξ
  have hu0_meas : AEStronglyMeasurable uhat0 volume :=
    ((Complex.ofRealCLM.continuous.comp continuous_norm).measurable.inv.aestronglyMeasurable).mul (Lp.aestronglyMeasurable w_lim)
  have hne0_ae : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := by
    rw [ae_iff]; simp only [Classical.not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
  have hu0_mul_ae : (fun ξ : R3 => ((‖ξ‖ : ℝ) : ℂ) * uhat0 ξ) =ᵐ[volume] (w_lim : R3 → ℂ) :=
    hne0_ae.mono fun ξ hξ => by
      dsimp only [uhat0]
      have hne : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hu0_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖uhat0 ξ‖ ^ 2) volume := by
    have hm2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w_lim)).mp (Lp.memLp w_lim)
    refine hm2.congr (hu0_mul_ae.mono fun ξ hξ => ?_)
    dsimp only; rw [← hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
  have hconv_u0 : ∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((s (φ k)).u (τ (φ k))) ξ - uhat0 ξ‖ ^ 2 ≤ ε := fun ε hε => by
    rw [Metric.tendsto_atTop] at hw_lim
    obtain ⟨K₀, hK₀⟩ := hw_lim (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨K₀, fun k hk => ?_⟩
    have hlt : dist (w k) w_lim < Real.sqrt ε := hK₀ k hk
    have hsub_ae : ((w k - w_lim : Lp ℂ 2 volume) : R3 → ℂ) =ᵐ[volume]
        fun ξ => ((‖ξ‖ : ℝ) : ℂ) * (fourier (g (φ k) : R3 → ℂ) ξ - uhat0 ξ) := by
      filter_upwards [Lp.coeFn_sub (w k) w_lim, (hw_mem k).coeFn_toLp, hu0_mul_ae] with ξ h1 h2 h3
      simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2, ← h3]; ring
    have hint_k : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - uhat0 ξ‖ ^ 2) volume := by
      have hm2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (w k - w_lim))).mp (Lp.memLp (w k - w_lim))
      refine hm2.congr (hsub_ae.mono fun ξ hξ => ?_)
      dsimp only; rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
    have hdist_sq : dist (w k) w_lim ^ 2 =
        ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - uhat0 ξ‖ ^ 2 := by
      rw [dist_eq_norm, Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg]
      have hhalf : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
      rw [hhalf, Real.rpow_one]
      have hlint : ∫⁻ ξ : R3, ‖((w k - w_lim : Lp ℂ 2 volume) : R3 → ℂ) ξ‖ₑ ^ (2 : ℝ) =
          ∫⁻ ξ : R3, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖fourier (g (φ k) : R3 → ℂ) ξ - uhat0 ξ‖ ^ 2) :=
        lintegral_congr_ae (hsub_ae.mono fun ξ hξ => by
          dsimp only; rw [hξ]; dsimp only
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow])
      rw [hlint, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity) hint_k.aestronglyMeasurable]
    rw [hg_eq (φ k), ← hdist_sq]
    have hsq : dist (w k) w_lim ^ 2 ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ dist_nonneg hlt.le 2
    rwa [Real.sq_sqrt hε.le] at hsq
  -- Step 6: Pass the lower mass bound `δ < ∫_{c_cut ≤ ‖ξ‖} ‖fourier g_{φ k}‖^2` to `uhat0`!
  have hmass_u0 : δ ≤ ∫ ξ in {ξ : R3 | c_cut ≤ ‖ξ‖}, ‖uhat0 ξ‖ ^ 2 := by
    set S_c : Set R3 := {ξ : R3 | c_cut ≤ ‖ξ‖}
    have hSc_m : MeasurableSet S_c := measurableSet_le measurable_const continuous_norm.measurable
    have hu0_Sc : IntegrableOn (fun ξ : R3 => ‖uhat0 ξ‖ ^ 2) S_c volume := by
      refine (hu0_int.integrableOn.const_mul (c_cut ^ 2)⁻¹).mono' (hu0_meas.norm.pow 2).restrict ?_
      filter_upwards [ae_restrict_mem hSc_m] with ξ hξ
      rw [Real.norm_of_nonneg (sq_nonneg _), inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hc_cut), mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc_cut.le hξ 2) (sq_nonneg _)
    by_contra hlt; push Not at hlt
    set gap : ℝ := δ - ∫ ξ in S_c, ‖uhat0 ξ‖ ^ 2
    have hgap : 0 < gap := sub_pos.mpr hlt
    -- For any `η > 0`, `‖a‖^2 ≤ (1 + η) ‖b‖^2 + (1 + η⁻¹) ‖a - b‖^2`!
    set θ : ℝ := gap / (2 * (δ + 1))
    have hθ_pos : 0 < θ := by positivity
    set ε : ℝ := c_cut ^ 2 * (gap / (4 * (1 + θ⁻¹)))
    have hε_pos : 0 < ε := by positivity
    obtain ⟨K₀, hK₀⟩ := hconv_u0 ε hε_pos
    have hk_conv := hK₀ K₀ le_rfl
    have hk_mass : δ < ∫ ξ in S_c, ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ‖ ^ 2 :=
      (hspec (φ K₀)).2.2.2.2.2.2.2.2.2.2.2.2.2
    have hdiff_Sc : ∫ ξ in S_c, ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ - uhat0 ξ‖ ^ 2 ≤ ε / c_cut ^ 2 := by
      have hint_d : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ - uhat0 ξ‖ ^ 2) volume := by
        rw [hg_eq (φ K₀)]
        have hdom := ((OMA.ScaleRescale3D.integrable_norm_sq_mul_fourier_sq (g (φ K₀))).add hu0_int).const_mul 2
        refine hdom.mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul
          (((OMA.ScaleRescale3D.schwartzFourier (g (φ K₀))).continuous.aestronglyMeasurable.sub hu0_meas).norm.pow 2))
          (ae_of_all _ fun ξ => by
            rw [Real.norm_of_nonneg (by positivity)]
            have h1 : ‖fourier (g (φ K₀) : R3 → ℂ) ξ - uhat0 ξ‖ ^ 2 ≤
                2 * ‖fourier (g (φ K₀) : R3 → ℂ) ξ‖ ^ 2 + 2 * ‖uhat0 ξ‖ ^ 2 := by
              have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (fourier (g (φ K₀) : R3 → ℂ) ξ) (uhat0 ξ)) 2
              nlinarith [sq_nonneg (‖fourier (g (φ K₀) : R3 → ℂ) ξ‖ - ‖uhat0 ξ‖)]
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ‖ξ‖])
      have hi_Sc : IntegrableOn (fun ξ : R3 => ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ - uhat0 ξ‖ ^ 2) S_c volume := by
        refine (hint_d.integrableOn.const_mul (c_cut ^ 2)⁻¹).mono' ?_ ?_
        · rw [hg_eq (φ K₀)]
          exact (((OMA.ScaleRescale3D.schwartzFourier (g (φ K₀))).continuous.aestronglyMeasurable.sub hu0_meas).norm.pow 2).restrict
        · filter_upwards [ae_restrict_mem hSc_m] with ξ hξ
          rw [Real.norm_of_nonneg (sq_nonneg _), inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hc_cut), mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc_cut.le hξ 2) (sq_nonneg _)
      have h1 := setIntegral_mono_on hi_Sc (hint_d.integrableOn.const_mul (c_cut ^ 2)⁻¹) hSc_m fun ξ hξ => by
        rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hc_cut), mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc_cut.le hξ 2) (sq_nonneg _)
      rw [integral_const_mul, inv_mul_eq_div] at h1
      exact h1.trans (div_le_div_of_nonneg_right ((setIntegral_le_integral hint_d (ae_of_all _ fun _ => by positivity)).trans hk_conv) (sq_nonneg _))
    have hpt_split : ∀ ξ : R3, ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ‖ ^ 2 ≤
        (1 + θ) * ‖uhat0 ξ‖ ^ 2 + (1 + θ⁻¹) * ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ - uhat0 ξ‖ ^ 2 := fun ξ => by
      set a : ℝ := ‖uhat0 ξ‖
      set b : ℝ := ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ - uhat0 ξ‖
      have htri : ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ‖ ≤ a + b := by
        have := norm_add_le (fourier ((s (φ K₀)).u (τ (φ K₀))) ξ - uhat0 ξ) (uhat0 ξ)
        rw [sub_add_cancel] at this; linarith
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have ham : 2 * a * b ≤ θ * a ^ 2 + θ⁻¹ * b ^ 2 := by
        have h1 : 0 ≤ (Real.sqrt θ * a - (Real.sqrt θ)⁻¹ * b) ^ 2 := sq_nonneg _
        have hsr : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ_pos.le
        have hsr2 : ((Real.sqrt θ)⁻¹) ^ 2 = θ⁻¹ := by rw [inv_pow, hsr]
        have hsr3 : Real.sqrt θ * (Real.sqrt θ)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hθ_pos).ne'
        nlinarith
      nlinarith
    have hi_lhs : IntegrableOn (fun ξ : R3 => ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ‖ ^ 2) S_c volume := by
      rw [hg_eq (φ K₀)]
      exact ((memLp_two_iff_integrable_sq_norm (OMA.ScaleRescale3D.schwartzFourier (g (φ K₀))).continuous.aestronglyMeasurable).mp
        ((OMA.ScaleRescale3D.schwartzFourier (g (φ K₀))).memLp 2 volume)).integrableOn
    have hi_diff_Sc : IntegrableOn (fun ξ : R3 => ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ - uhat0 ξ‖ ^ 2) S_c volume := by
      have hi1 : IntegrableOn (fun ξ : R3 => 2 * ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ‖ ^ 2 + 2 * ‖uhat0 ξ‖ ^ 2) S_c volume :=
        (hi_lhs.const_mul 2).add (hu0_Sc.const_mul 2)
      refine hi1.mono' ?_ (ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (fourier ((s (φ K₀)).u (τ (φ K₀))) ξ) (uhat0 ξ)) 2
        nlinarith [sq_nonneg (‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ‖ - ‖uhat0 ξ‖)])
      rw [hg_eq (φ K₀)]
      exact (((OMA.ScaleRescale3D.schwartzFourier (g (φ K₀))).continuous.aestronglyMeasurable.sub hu0_meas).norm.pow 2).restrict
    have hmono := setIntegral_mono_on hi_lhs ((hu0_Sc.const_mul (1 + θ)).add (hi_diff_Sc.const_mul (1 + θ⁻¹))) hSc_m fun ξ _ => hpt_split ξ
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hu0_Sc.const_mul _) (hi_diff_Sc.const_mul _), integral_const_mul, integral_const_mul] at hmono
    have h1 : θ * ∫ ξ in S_c, ‖uhat0 ξ‖ ^ 2 ≤ gap / 2 := by
      have hle : ∫ ξ in S_c, ‖uhat0 ξ‖ ^ 2 ≤ δ + 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle hθ_pos.le
      have heq : θ * (δ + 1) = gap / 2 := by dsimp only [θ]; field_simp [(by positivity : (δ + 1 : ℝ) ≠ 0)]
      linarith
    have h2 : (1 + θ⁻¹) * ∫ ξ in S_c, ‖fourier ((s (φ K₀)).u (τ (φ K₀))) ξ - uhat0 ξ‖ ^ 2 ≤ gap / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hdiff_Sc (by positivity : (0 : ℝ) ≤ 1 + θ⁻¹)
      have heq : (1 + θ⁻¹) * (ε / c_cut ^ 2) = gap / 4 := by dsimp only [ε]; field_simp [hc_cut.ne', (by positivity : (1 + θ⁻¹ : ℝ) ≠ 0)]
      linarith
    dsimp only [gap] at h1 h2; linarith
  -- Step 7: Package `(uhat0, l ∘ φ, τ ∘ φ, b ∘ φ, s ∘ φ, N ∘ φ)`!
  refine ⟨uhat0, l ∘ φ, τ ∘ φ, b ∘ φ, fun k => s (φ k), fun k => N (φ k), ⟨hu0_meas, hu0_int⟩, fun k => ?_, hconv_u0, hmass_u0⟩
  have hk := hspec (φ k)
  refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1,
    hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.1, ?_, hk.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  · have hle : ((k : ℝ) + 1) ≤ ((φ k : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1
    exact hle.trans hk.2.2.2.2.2.2.2.2.2.1
  · intro η hη t ht
    have hη' : min (((φ k : ℝ) + 1)⁻¹) (E / 5) ≤ η :=
      (min_le_left _ _).trans ((inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1)).trans hη)
    exact hk.2.2.2.2.2.2.2.2.2.2.2.1 η hη' t ht

end OMA.CascadeH2H1

/-- Final proof of Leaf 10 (`Cascade.H2.R1.H1`): Rescaling + initial-data precompactness in Fourier `H¹`. -/
theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro E K₁ c_cut δ hE hK₁ hc_cut hδ R hR
  dsimp only
  intro hneg
  have hstep := fun k : ℕ => OMA.CascadeH2H1.rescaled_shifted_seq_step hE hK₁ hc_cut hδ R hR hneg k
  exact OMA.CascadeH2H1.cascade_h2_h1_extract hE hK₁ hc_cut hδ R hR
    (fun k => (hstep k).choose)
    (fun k => (hstep k).choose_spec.choose)
    (fun k => (hstep k).choose_spec.choose_spec.choose)
    (fun k => (hstep k).choose_spec.choose_spec.choose_spec.choose)
    (fun k => (hstep k).choose_spec.choose_spec.choose_spec.choose_spec.choose)
    (fun k => (hstep k).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec)

