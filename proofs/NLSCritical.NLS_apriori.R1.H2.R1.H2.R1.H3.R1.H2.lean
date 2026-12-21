import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1

/-!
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
namespace OMA.NoExpBlowup3D

open Set Filter Topology MeasureTheory OMA.Energy3D
open scoped ENNReal NNReal BigOperators ContDiff Laplacian

/- ### Section 1: Plancherel Kinetic Identity & Compactly Supported Schwartz Cutoff -/

noncomputable def schwartzFourier (ψ : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  FourierTransform.fourier ψ

lemma schwartzFourier_apply (ψ : SchwartzMap R3 ℂ) (ξ : R3) :
    (schwartzFourier ψ : R3 → ℂ) ξ = FourierTransform.fourier (ψ : R3 → ℂ) ξ :=
  congrFun (SchwartzMap.fourier_coe ψ) ξ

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
    exact (((EuclideanSpace.proj j).continuous.pow 2).mul
      ((schwartzFourier ψ).continuous.norm.pow 2)).aestronglyMeasurable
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

lemma kinetic_lower_of_energy {E : ℝ} (hE : 0 < E) (ψ : SchwartzMap R3 ℂ)
    (hEge : (4 / 5) * E ≤ NLSCritical.energy (ψ : R3 → ℂ)) :
    min (E / 2) (1 / 100) ≤ ∑ j : Fin 3, ∫ x : R3, ‖pdc j (ψ : R3 → ℂ) x‖ ^ 2 := by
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
  have hS := sobolev_L6_le_H1 ψ
  have hEub : (4 / 5) * E ≤ (1 / 2) * G + (4096 / 6) * G ^ 3 := by linarith
  by_contra hlt
  push Not at hlt
  have hG_E : G < E / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hG_100 : G < 1 / 100 := lt_of_lt_of_le hlt (min_le_right _ _)
  have hG2 : G ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
  have hG3 : (4096 / 6) * G ^ 3 ≤ (1 / 2) * G := by nlinarith
  linarith

noncomputable def compactToSchwartz {f : R3 → ℂ} (hcd : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    SchwartzMap R3 ℂ where
  toFun := f
  smooth' := hcd
  decay' k n := by
    have hcd_n : ContDiff ℝ n f := hcd.of_le (WithTop.coe_le_coe.mpr le_top)
    have hcont : Continuous (fun x : R3 => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (continuous_norm.pow k).mul (hcd_n.continuous_iteratedFDeriv le_rfl).norm
    obtain ⟨C, hC⟩ := hcs.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · have h1 := hC x hx
      rw [Real.norm_of_nonneg (by positivity)] at h1
      exact le_trans h1 (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ n f x = 0 := by
        by_contra hne
        exact hx ((support_iteratedFDeriv_subset (𝕜 := ℝ) (n := n) (f := f)) hne)
      rw [hzero, norm_zero, mul_zero]
      exact le_max_right _ _

/- ### Section 2: Shifted Radial Cutoff, Ball Volume & Elementary Hölder / Cauchy-Schwarz -/

noncomputable def phi (x₀ : R3) (r : ℝ) (y : R3) : ℝ :=
  cutoffFun r (y - x₀)

lemma contDiff_phi (x₀ : R3) (r : ℝ) : ContDiff ℝ ∞ (phi x₀ r) :=
  (contDiff_cutoffFun r).comp (contDiff_id.sub contDiff_const)

lemma phi_nonneg (x₀ : R3) (r : ℝ) (y : R3) : 0 ≤ phi x₀ r y :=
  cutoffFun_nonneg r (y - x₀)

lemma phi_le_one (x₀ : R3) (r : ℝ) (y : R3) : phi x₀ r y ≤ 1 :=
  cutoffFun_le_one r (y - x₀)

lemma phi_eq_one_of_norm_le {x₀ : R3} {r : ℝ} (hr : 0 < r) {y : R3} (hy : ‖y - x₀‖ ≤ r) :
    phi x₀ r y = 1 :=
  cutoffFun_eq_one_of_norm_le hr hy

lemma phi_eq_zero_of_le_norm {x₀ : R3} {r : ℝ} (hr : 0 < r) {y : R3} (hy : 2 * r ≤ ‖y - x₀‖) :
    phi x₀ r y = 0 :=
  cutoffFun_eq_zero_of_le_norm hr hy

lemma hasCompactSupport_phi {x₀ : R3} {r : ℝ} (hr : 0 < r) : HasCompactSupport (phi x₀ r) := by
  have h1 : HasCompactSupport (cutoffFun r) := hasCompactSupport_cutoffFun hr
  exact h1.comp_homeomorph (Homeomorph.subRight x₀)

lemma pd_phi_eq (x₀ : R3) (r : ℝ) (j : Fin 3) (y : R3) :
    pd j (phi x₀ r) y = pd j (cutoffFun r) (y - x₀) := by
  unfold pd phi
  have hsub : HasFDerivAt (fun z : R3 => z - x₀) (ContinuousLinearMap.id ℝ R3) y :=
    (hasFDerivAt_id y).sub_const x₀
  have hdiff : DifferentiableAt ℝ (cutoffFun r) (y - x₀) :=
    ((contDiff_cutoffFun r).differentiable (by simp)) (y - x₀)
  have hcomp := hdiff.hasFDerivAt.comp y hsub
  change fderiv ℝ (cutoffFun r ∘ fun z : R3 => z - x₀) y (e3 j) = _
  rw [hcomp.fderiv]
  simp

lemma pd_phi_eq_zero_of_norm_lt {x₀ : R3} {r : ℝ} (hr : 0 < r) (j : Fin 3) {y : R3}
    (hy : ‖y - x₀‖ < r) : pd j (phi x₀ r) y = 0 := by
  have hopen : IsOpen {z : R3 | ‖z - x₀‖ < r} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have hev : phi x₀ r =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact phi_eq_one_of_norm_le hr hz.le
  unfold pd
  rw [hev.fderiv_eq, fderiv_const_apply]
  simp

lemma pd_phi_eq_zero_of_two_mul_lt {x₀ : R3} {r : ℝ} (hr : 0 < r) (j : Fin 3) {y : R3}
    (hy : 2 * r < ‖y - x₀‖) : pd j (phi x₀ r) y = 0 := by
  have hopen : IsOpen {z : R3 | 2 * r < ‖z - x₀‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hev : phi x₀ r =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact phi_eq_zero_of_le_norm hr hz.le
  unfold pd
  rw [hev.fderiv_eq, fderiv_const_apply]
  simp

lemma pd_phi_bound : ∃ C : ℝ, 0 < C ∧ ∀ x₀ : R3, ∀ r : ℝ, 0 < r → ∀ j : Fin 3, ∀ y : R3,
    ‖pd j (phi x₀ r) y‖ ≤ C / r := by
  obtain ⟨C, hC_pos, hC⟩ := cutoffFun_pd_bound
  refine ⟨C, hC_pos, fun x₀ r hr j y => ?_⟩
  rw [pd_phi_eq]
  exact hC r hr j (y - x₀)

lemma volume_closedBall_le (x₀ : R3) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume {y : R3 | ‖y - x₀‖ ≤ ρ} ≤ ENNReal.ofReal ((2 * ρ) ^ 3) := by
  let B3 : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc (x₀ 0 - ρ) (x₀ 0 + ρ) ×ˢ
      (Set.Icc (x₀ 1 - ρ) (x₀ 1 + ρ) ×ˢ Set.Icc (x₀ 2 - ρ) (x₀ 2 + ρ))
  let Q : Set R3 := r3EquivProd ⁻¹' B3
  have hsub : {y : R3 | ‖y - x₀‖ ≤ ρ} ⊆ Q := by
    intro y hy
    have hcoord : ∀ i : Fin 3, |y i - x₀ i| ≤ ρ := fun i => by
      have h1 : ‖(y - x₀) i‖ ≤ ‖y - x₀‖ := PiLp.norm_apply_le (y - x₀) i
      simpa [Real.norm_eq_abs] using le_trans h1 hy
    have h0 := abs_le.mp (hcoord 0)
    have h1 := abs_le.mp (hcoord 1)
    have h2 := abs_le.mp (hcoord 2)
    change y 0 ∈ Icc (x₀ 0 - ρ) (x₀ 0 + ρ) ∧
      y 1 ∈ Icc (x₀ 1 - ρ) (x₀ 1 + ρ) ∧ y 2 ∈ Icc (x₀ 2 - ρ) (x₀ 2 + ρ)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving r3EquivProd volume (volume.prod (volume.prod volume)) := r3EquivProd_mp
  have hB3_meas : MeasurableSet B3 :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hvolQ : volume Q = ENNReal.ofReal ((2 * ρ) ^ 3) := by
    have hpre := hmp.measure_preimage hB3_meas.nullMeasurableSet
    dsimp only [Q, B3] at hpre ⊢
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
    have hsub0 : x₀ 0 + ρ - (x₀ 0 - ρ) = 2 * ρ := by ring
    have hsub1 : x₀ 1 + ρ - (x₀ 1 - ρ) = 2 * ρ := by ring
    have hsub2 : x₀ 2 + ρ - (x₀ 2 - ρ) = 2 * ρ := by ring
    rw [hsub0, hsub1, hsub2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  exact le_trans (measure_mono hsub) hvolQ.le

lemma young_sq_pow6 {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam) :
    a ^ 2 ≤ (2 / 3) * lam + (1 / 3) * (a ^ 6 / lam ^ 2) := by
  have h : 0 ≤ (a ^ 2 - lam) ^ 2 * (a ^ 2 + 2 * lam) := by positivity
  have h1 : 3 * lam ^ 2 * a ^ 2 ≤ 2 * lam ^ 3 + a ^ 6 := by nlinarith
  have hpos : 0 < 3 * lam ^ 2 := by positivity
  rw [le_iff_lt_or_eq]
  have h2 : a ^ 2 ≤ (2 * lam ^ 3 + a ^ 6) / (3 * lam ^ 2) :=
    (le_div_iff₀ hpos).mpr (by linarith)
  have h3 : (2 * lam ^ 3 + a ^ 6) / (3 * lam ^ 2) = (2 / 3) * lam + (1 / 3) * (a ^ 6 / lam ^ 2) := by
    field_simp
  rw [← h3]
  exact le_iff_lt_or_eq.mp h2

lemma integral_sq_le_ball_pow6 {f : R3 → ℂ} {x₀ : R3} {ρ : ℝ} {S : Set R3}
    (hρ : 0 < ρ) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ {y : R3 | ‖y - x₀‖ ≤ ρ})
    (hf2 : IntegrableOn (fun y => ‖f y‖ ^ 2) S volume)
    (hf6 : IntegrableOn (fun y => ‖f y‖ ^ 6) S volume) :
    ∫ y in S, ‖f y‖ ^ 2 ≤ 4 * ρ ^ 2 * (∫ y in S, ‖f y‖ ^ 6) ^ (1 / 3 : ℝ) := by
  have hvol : volume S ≤ ENNReal.ofReal ((2 * ρ) ^ 3) :=
    le_trans (measure_mono hS_sub) (volume_closedBall_le x₀ hρ.le)
  have hfin : volume S < ⊤ := lt_of_le_of_lt hvol ENNReal.ofReal_lt_top
  have hvol_real : (volume S).toReal ≤ (2 * ρ) ^ 3 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  set I6 : ℝ := ∫ y in S, ‖f y‖ ^ 6
  have hI6_nn : 0 ≤ I6 := setIntegral_nonneg hS_meas fun _ _ => by positivity
  have hstep : ∀ lam : ℝ, 0 < lam →
      ∫ y in S, ‖f y‖ ^ 2 ≤ (2 / 3) * lam * (2 * ρ) ^ 3 + (1 / 3) * (I6 / lam ^ 2) := by
    intro lam hlam
    have hconst_int : IntegrableOn (fun _ : R3 => (2 / 3 : ℝ) * lam) S volume :=
      integrableOn_const hfin.ne
    have h6_int : IntegrableOn (fun y : R3 => (1 / 3 : ℝ) * (‖f y‖ ^ 6 / lam ^ 2)) S volume :=
      (hf6.div_const (lam ^ 2)).const_mul (1 / 3)
    have hle := setIntegral_mono_on hf2 (hconst_int.add h6_int) hS_meas
      fun y _ => young_sq_pow6 (norm_nonneg (f y)) hlam
    simp only [Pi.add_apply] at hle
    rw [integral_add hconst_int h6_int, setIntegral_const, Measure.real_def, smul_eq_mul,
      integral_const_mul, integral_div] at hle
    have h1 : (volume S).toReal * ((2 / 3) * lam) ≤ (2 * ρ) ^ 3 * ((2 / 3) * lam) :=
      mul_le_mul_of_nonneg_right hvol_real (by positivity)
    linarith
  by_cases hI6_zero : I6 = 0
  · have hle0 : ∫ y in S, ‖f y‖ ^ 2 ≤ 0 := by
      by_contra hpos; push Not at hpos
      let lam := (∫ y in S, ‖f y‖ ^ 2) / (2 * (2 * ρ) ^ 3)
      have hlam_pos : 0 < lam := div_pos hpos (by positivity)
      have h := hstep lam hlam_pos
      rw [hI6_zero, zero_div, mul_zero, add_zero] at h
      have hcalc : (2 / 3 : ℝ) * lam * (2 * ρ) ^ 3 = (1 / 3) * ∫ y in S, ‖f y‖ ^ 2 := by
        dsimp only [lam]; field_simp
      linarith
    have hrhs_nn : 0 ≤ 4 * ρ ^ 2 * I6 ^ (1 / 3 : ℝ) := by positivity
    linarith
  · have hI6_pos : 0 < I6 := lt_of_le_of_ne hI6_nn (Ne.symm hI6_zero)
    let lam : ℝ := (I6 / (2 * ρ) ^ 3) ^ (1 / 3 : ℝ)
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos hI6_pos (by positivity)) _
    have hlam3 : lam ^ 3 = I6 / (2 * ρ) ^ 3 := by
      dsimp only [lam]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h := hstep lam hlam_pos
    have hterm1 : lam * (2 * ρ) ^ 3 = 4 * ρ ^ 2 * I6 ^ (1 / 3 : ℝ) := by
      dsimp only [lam]
      rw [Real.div_rpow hI6_nn (by positivity),
        show ((2 * ρ) ^ 3) ^ (1 / 3 : ℝ) = 2 * ρ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num]
      field_simp; ring
    have hterm2 : I6 / lam ^ 2 = lam * (2 * ρ) ^ 3 := by
      have hne : lam ^ 2 ≠ 0 := by positivity
      rw [div_eq_iff hne]
      have h1 : lam * (2 * ρ) ^ 3 * lam ^ 2 = lam ^ 3 * (2 * ρ) ^ 3 := by ring
      rw [h1, hlam3]; field_simp
    rw [hterm2, hterm1] at h
    linarith

lemma integral_mul_le_cs {f g : R3 → ℝ} {S : Set R3} (hS : MeasurableSet S)
    (hf : ∀ y ∈ S, 0 ≤ f y) (hg : ∀ y ∈ S, 0 ≤ g y)
    (hfg : IntegrableOn (fun y => f y * g y) S volume)
    (hf2 : IntegrableOn (fun y => f y ^ 2) S volume)
    (hg2 : IntegrableOn (fun y => g y ^ 2) S volume) :
    ∫ y in S, f y * g y ≤ Real.sqrt (∫ y in S, f y ^ 2) * Real.sqrt (∫ y in S, g y ^ 2) := by
  set A := ∫ y in S, f y ^ 2
  set B := ∫ y in S, g y ^ 2
  have hAnn : 0 ≤ A := setIntegral_nonneg hS fun _ _ => sq_nonneg _
  have hBnn : 0 ≤ B := setIntegral_nonneg hS fun _ _ => sq_nonneg _
  have hstep : ∀ t : ℝ, 0 < t → ∫ y in S, f y * g y ≤ (1 / 2) * (t * A + t⁻¹ * B) := by
    intro t ht
    have hle := setIntegral_mono_on hfg (((hf2.const_mul t).add (hg2.const_mul t⁻¹)).const_mul (1 / 2)) hS
      fun y hy => by
        have hsq : 0 ≤ (Real.sqrt t * f y - (Real.sqrt t)⁻¹ * g y) ^ 2 := sq_nonneg _
        have h1 : (Real.sqrt t * f y) ^ 2 = t * f y ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]
        have h2 : ((Real.sqrt t)⁻¹ * g y) ^ 2 = t⁻¹ * g y ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt ht.le]
        have h3 : Real.sqrt t * f y * ((Real.sqrt t)⁻¹ * g y) = f y * g y := by
          have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
          field_simp
        change f y * g y ≤ (1 / 2) * (t * f y ^ 2 + t⁻¹ * g y ^ 2)
        nlinarith
    simp only [Pi.add_apply] at hle
    rw [integral_const_mul, integral_add (hf2.const_mul t) (hg2.const_mul t⁻¹),
      integral_const_mul, integral_const_mul] at hle
    exact hle
  by_cases hA0 : A = 0
  · have hle0 : ∫ y in S, f y * g y ≤ 0 := by
      by_contra hpos; push Not at hpos
      by_cases hB0 : B = 0
      · have := hstep 1 one_pos; rw [hA0, hB0] at this; linarith
      · have hBpos : 0 < B := lt_of_le_of_ne hBnn (Ne.symm hB0)
        have := hstep (B / ∫ y in S, f y * g y) (div_pos hBpos hpos)
        rw [hA0, mul_zero, zero_add, inv_div] at this
        have hcalc : (∫ y in S, f y * g y) / B * B = ∫ y in S, f y * g y := div_mul_cancel₀ _ hBpos.ne'
        rw [hcalc] at this; linarith
    rw [hA0, Real.sqrt_zero, zero_mul]; exact hle0
  · by_cases hB0 : B = 0
    · have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
      have hle0 : ∫ y in S, f y * g y ≤ 0 := by
        by_contra hpos; push Not at hpos
        have := hstep ((∫ y in S, f y * g y) / A) (div_pos hpos hApos)
        rw [hB0, mul_zero, add_zero] at this
        have hcalc : (∫ y in S, f y * g y) / A * A = ∫ y in S, f y * g y := div_mul_cancel₀ _ hApos.ne'
        rw [hcalc] at this; linarith
      rw [hB0, Real.sqrt_zero, mul_zero]; exact hle0
    · have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hBnn (Ne.symm hB0)
      have h := hstep (Real.sqrt B / Real.sqrt A) (div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos))
      have hcalc : (1 / 2) * (Real.sqrt B / Real.sqrt A * A + (Real.sqrt B / Real.sqrt A)⁻¹ * B) =
          Real.sqrt A * Real.sqrt B := by
        have hAsq : A = Real.sqrt A * Real.sqrt A := (Real.mul_self_sqrt hAnn).symm
        have hBsq : B = Real.sqrt B * Real.sqrt B := (Real.mul_self_sqrt hBnn).symm
        have hAne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
        have hBne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
        have h1 : Real.sqrt B / Real.sqrt A * A = Real.sqrt A * Real.sqrt B := by
          calc Real.sqrt B / Real.sqrt A * A
              = Real.sqrt B / Real.sqrt A * (Real.sqrt A * Real.sqrt A) := by rw [← hAsq]
            _ = Real.sqrt B * Real.sqrt A := by rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hAne]
            _ = Real.sqrt A * Real.sqrt B := mul_comm _ _
        have h2 : (Real.sqrt B / Real.sqrt A)⁻¹ * B = Real.sqrt A * Real.sqrt B := by
          rw [inv_div]
          calc Real.sqrt A / Real.sqrt B * B
              = Real.sqrt A / Real.sqrt B * (Real.sqrt B * Real.sqrt B) := by rw [← hBsq]
            _ = Real.sqrt A * Real.sqrt B := by rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hBne]
        rw [h1, h2]; ring
      linarith

/- ### Section 3: Local Mass Conservation Identity & Scale-Invariant Flux Bounds -/

noncomputable def localMass {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    (x₀ : R3) (r : ℝ) (t : ℝ) : ℝ :=
  ∫ y : R3, phi x₀ r y * ‖s.u t y‖ ^ 2

noncomputable def localMassDeriv {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    (x₀ : R3) (r : ℝ) (t : ℝ) : ℝ :=
  2 * ∑ j : Fin 3, ∫ y : R3, pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im

lemma continuousOn_localMass {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    (x₀ : R3) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (localMass s x₀ r) (Icc (-l) l) := by
  let K : Set R3 := tsupport (phi x₀ r)
  have hK : IsCompact K := (hasCompactSupport_phi hr).isCompact
  have hcont : ContinuousOn (fun p : ℝ × R3 => phi x₀ r p.2 * ‖s.u p.1 p.2‖ ^ 2)
      (Icc (-l) l ×ˢ univ) :=
    ((contDiff_phi x₀ r).continuous.comp continuous_snd).continuousOn.mul
      ((s.smooth.continuousOn.norm).pow 2)
  have hsupp : ∀ t ∈ Icc (-l) l, ∀ y : R3, y ∉ K → phi x₀ r y * ‖s.u t y‖ ^ 2 = 0 := by
    intro t _ y hy
    have h0 : phi x₀ r y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [h0]
  exact continuousOn_integral_compact hK hK.measurableSet hK.measure_lt_top.ne hcont hsupp

lemma hasDerivAt_localMass {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    (x₀ : R3) {r : ℝ} (hr : 0 < r) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-l) l) :
    HasDerivAt (localMass s x₀ r) (localMassDeriv s x₀ r t₀) t₀ := by
  let K : Set R3 := tsupport (phi x₀ r)
  have hK : IsCompact K := (hasCompactSupport_phi hr).isCompact
  let F : ℝ → R3 → ℝ := fun t y => phi x₀ r y * ‖s.u t y‖ ^ 2
  let F' : ℝ → R3 → ℝ := fun t y =>
    2 * phi x₀ r y * (starRingEnd ℂ (s.u t y) * deriv (fun τ => s.u τ y) t).re
  have hF_c : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ) :=
    ((contDiff_phi x₀ r).continuous.comp continuous_snd).continuousOn.mul
      ((s.smooth.continuousOn.norm).pow 2)
  have hdu_c : ContinuousOn (fun p : ℝ × R3 => deriv (fun τ => s.u τ p.2) p.1)
      (Ioo (-l) l ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => fderiv ℝ (Function.uncurry s.u) p (1, 0))
        (Ioo (-l) l ×ˢ univ) := by
      have hfd := (s.smooth.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).fderiv_of_isOpen
        (isOpen_Ioo.prod isOpen_univ) (m := ∞) (by simp)
      exact hfd.clm_apply contDiffOn_const
    refine h1.continuousOn.congr fun p hp => ?_
    have hdiff : DifferentiableAt ℝ (Function.uncurry s.u) p :=
      (sol_contDiffAt_open s hp.1 p.2).differentiableAt (by simp)
    have hline : HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : R3)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
  have hF'_c_open : ContinuousOn (Function.uncurry F') (Ioo (-l) l ×ˢ univ) := by
    refine (((continuousOn_const.mul ((contDiff_phi x₀ r).continuous.comp continuous_snd).continuousOn).mul ?_))
    exact Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn
        (s.smooth.continuousOn.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))).mul hdu_c)
  -- Shrink to a compact subinterval [t₀ - δ, t₀ + δ] ⊂ (-l, l) so F' is ContinuousOn Icc × univ
  let δ : ℝ := min (t₀ - (-l)) (l - t₀) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h1 : 0 < t₀ - (-l) := by linarith [ht₀.1]
    have h2 : 0 < l - t₀ := by linarith [ht₀.2]
    positivity
  have hsub_oo : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo (-l) l := by
    intro t ht
    have h1 : δ ≤ (t₀ - (-l)) / 2 := by dsimp only [δ]; linarith [min_le_left (t₀ - (-l)) (l - t₀)]
    have h2 : δ ≤ (l - t₀) / 2 := by dsimp only [δ]; linarith [min_le_right (t₀ - (-l)) (l - t₀)]
    exact ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
  have hderiv_pt : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ y : R3, HasDerivAt (fun τ => F τ y) (F' t y) t := by
    intro t ht y
    have ht_oo : t ∈ Ioo (-l) l := hsub_oo (Ioo_subset_Icc_self ht)
    have hdiff : DifferentiableAt ℝ (Function.uncurry s.u) (t, y) :=
      (sol_contDiffAt_open s ht_oo y).differentiableAt (by simp)
    have hdt : DifferentiableAt ℝ (fun τ => s.u τ y) t := by
      change DifferentiableAt ℝ (Function.uncurry s.u ∘ fun τ : ℝ => (τ, y)) t
      exact (hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).differentiableAt
    have hhd : HasDerivAt (fun τ => s.u τ y) (deriv (fun τ => s.u τ y) t) t := hdt.hasDerivAt
    have hconj : HasDerivAt (fun τ => starRingEnd ℂ (s.u τ y))
        (starRingEnd ℂ (deriv (fun τ => s.u τ y) t)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hhd
    have hmul : HasDerivAt (fun τ => (starRingEnd ℂ (s.u τ y) * s.u τ y).re)
        ((starRingEnd ℂ (deriv (fun τ => s.u τ y) t) * s.u t y +
          starRingEnd ℂ (s.u t y) * deriv (fun τ => s.u τ y) t).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hconj.mul hhd)
    have hnorm_eq : (fun τ => ‖s.u τ y‖ ^ 2) = fun τ => (starRingEnd ℂ (s.u τ y) * s.u τ y).re := by
      ext τ; rw [Complex.conj_mul']; norm_cast
    have hre_eq : (starRingEnd ℂ (deriv (fun τ => s.u τ y) t) * s.u t y +
        starRingEnd ℂ (s.u t y) * deriv (fun τ => s.u τ y) t).re =
        2 * (starRingEnd ℂ (s.u t y) * deriv (fun τ => s.u τ y) t).re := by
      have h1 : (starRingEnd ℂ (deriv (fun τ => s.u τ y) t) * s.u t y).re =
          (starRingEnd ℂ (s.u t y) * deriv (fun τ => s.u τ y) t).re := by
        have := Complex.conj_re (starRingEnd ℂ (s.u t y) * deriv (fun τ => s.u τ y) t)
        simpa [map_mul, mul_comm] using this.symm
      rw [Complex.add_re, h1]; ring
    have hnsq : HasDerivAt (fun τ => ‖s.u τ y‖ ^ 2)
        (2 * (starRingEnd ℂ (s.u t y) * deriv (fun τ => s.u τ y) t).re) t := by
      rw [hnorm_eq, ← hre_eq]; exact hmul
    simpa only [F, F', mul_assoc, mul_left_comm] using hnsq.const_mul (phi x₀ r y)
  have hshift_deriv : HasDerivAt (fun h : ℝ => ∫ y : R3, F (t₀ + h) y)
      (∫ y : R3, F' t₀ y) 0 := by
    have hF_sh : ContinuousOn (Function.uncurry (fun h y => F (t₀ + h) y)) (Icc (-δ) δ ×ˢ univ) := by
      have hmap : MapsTo (fun p : ℝ × R3 => (t₀ + p.1, p.2)) (Icc (-δ) δ ×ˢ univ) (Icc (-l) l ×ˢ univ) := by
        intro p hp
        have h1 : t₀ + p.1 ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        exact ⟨Ioo_subset_Icc_self (hsub_oo h1), mem_univ _⟩
      exact hF_c.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn hmap
    have hF'_sh : ContinuousOn (Function.uncurry (fun h y => F' (t₀ + h) y)) (Icc (-δ) δ ×ˢ univ) := by
      have hmap : MapsTo (fun p : ℝ × R3 => (t₀ + p.1, p.2)) (Icc (-δ) δ ×ˢ univ) (Ioo (-l) l ×ˢ univ) := by
        intro p hp
        have h1 : t₀ + p.1 ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        exact ⟨hsub_oo h1, mem_univ _⟩
      exact hF'_c_open.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn hmap
    have hhd_sh : ∀ h ∈ Ioo (-δ) δ, ∀ y : R3,
        HasDerivAt (fun τ => F (t₀ + τ) y) (F' (t₀ + h) y) h := by
      intro h hh y
      have h1 : t₀ + h ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
      have hadd : HasDerivAt (fun τ : ℝ => t₀ + τ) 1 h := (hasDerivAt_id h).const_add t₀
      have hcomp := (hderiv_pt (t₀ + h) h1 y).comp h hadd
      simpa only [Function.comp_def, mul_one] using hcomp
    have hsupp_both : ∀ h ∈ Icc (-δ) δ, ∀ y : R3, y ∉ K → F (t₀ + h) y = 0 ∧ F' (t₀ + h) y = 0 :=
      fun h _ y hy => ⟨by simp [F, image_eq_zero_of_notMem_tsupport hy],
        by simp [F', image_eq_zero_of_notMem_tsupport hy]⟩
    have h0 := hasDerivAt_integral_compact hK hK.measurableSet (hK.measure_lt_top (μ := volume)).ne
      hF_sh hF'_sh hsupp_both hhd_sh ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
    simpa only [add_zero] using h0
  have hraw : HasDerivAt (localMass s x₀ r) (∫ y : R3, F' t₀ y) t₀ := by
    have hsub_d : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have hcomp := HasDerivAt.comp (h₂ := fun h : ℝ => ∫ y : R3, F (t₀ + h) y)
      (h := fun t : ℝ => t - t₀) t₀ (by simpa only [sub_self] using hshift_deriv) hsub_d
    have hfun : ((fun h : ℝ => ∫ y : R3, F (t₀ + h) y) ∘ fun t : ℝ => t - t₀) = localMass s x₀ r := by
      ext t; simp [F, localMass]
    rw [hfun, mul_one] at hcomp
    exact hcomp
  -- Now simplify ∫ F' t₀ y using the PDE and spatial IBP
  have hC2 : ContDiff ℝ 2 (s.u t₀) :=
    (sol_contDiff_space s (Ioo_subset_Icc_self ht₀)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hC1 : ContDiff ℝ 1 (s.u t₀) := hC2.of_le (by norm_num)
  have hF'_eq : ∀ y : R3, F' t₀ y =
      2 * ∑ j : Fin 3, ((phi x₀ r y : ℂ) * starRingEnd ℂ (s.u t₀ y) *
        (Complex.I * pdc j (pdc j (s.u t₀)) y)).re := by
    intro y
    have hpde := s.solution t₀ (Ioo_subset_Icc_self ht₀) y
    have hdt_eq : deriv (fun τ => s.u τ y) t₀ =
        Complex.I * (Δ (s.u t₀) y - ((‖s.u t₀ y‖ : ℂ) ^ 4 * s.u t₀ y)) := by
      have h1 : Complex.I * deriv (fun τ => s.u τ y) t₀ =
          ((‖s.u t₀ y‖ : ℂ) ^ 4 * s.u t₀ y) - Δ (s.u t₀) y := by
        linear_combination hpde
      calc deriv (fun τ => s.u τ y) t₀
          = -Complex.I * (Complex.I * deriv (fun τ => s.u τ y) t₀) := by
            rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        _ = -Complex.I * (((‖s.u t₀ y‖ : ℂ) ^ 4 * s.u t₀ y) - Δ (s.u t₀) y) := by rw [h1]
        _ = Complex.I * (Δ (s.u t₀) y - ((‖s.u t₀ y‖ : ℂ) ^ 4 * s.u t₀ y)) := by ring
    have hnl_zero : (starRingEnd ℂ (s.u t₀ y) *
        (Complex.I * ((‖s.u t₀ y‖ : ℂ) ^ 4 * s.u t₀ y))).re = 0 := by
      have h1 : starRingEnd ℂ (s.u t₀ y) *
          (Complex.I * ((‖s.u t₀ y‖ : ℂ) ^ 4 * s.u t₀ y)) =
          ((‖s.u t₀ y‖ ^ 6 : ℝ) : ℂ) * Complex.I := by
        have hcs : starRingEnd ℂ (s.u t₀ y) * s.u t₀ y = (‖s.u t₀ y‖ : ℂ) ^ 2 := by
          rw [Complex.conj_mul']
        calc starRingEnd ℂ (s.u t₀ y) * (Complex.I * ((‖s.u t₀ y‖ : ℂ) ^ 4 * s.u t₀ y))
            = (starRingEnd ℂ (s.u t₀ y) * s.u t₀ y) * ((‖s.u t₀ y‖ : ℂ) ^ 4 * Complex.I) := by ring
          _ = (‖s.u t₀ y‖ : ℂ) ^ 2 * ((‖s.u t₀ y‖ : ℂ) ^ 4 * Complex.I) := by rw [hcs]
          _ = ((‖s.u t₀ y‖ ^ 6 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    have hre_dt : (starRingEnd ℂ (s.u t₀ y) * deriv (fun τ => s.u τ y) t₀).re =
        (starRingEnd ℂ (s.u t₀ y) * (Complex.I * Δ (s.u t₀) y)).re := by
      rw [hdt_eq, mul_sub, mul_sub, Complex.sub_re, hnl_zero, sub_zero]
    dsimp only [F']
    rw [hre_dt, laplacian_eq_sum_pdc hC2 y, Finset.mul_sum, Finset.mul_sum, Complex.re_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfactor : phi x₀ r y * (starRingEnd ℂ (s.u t₀ y) * (Complex.I * pdc j (pdc j (s.u t₀)) y)).re =
        ((phi x₀ r y : ℂ) * starRingEnd ℂ (s.u t₀ y) * (Complex.I * pdc j (pdc j (s.u t₀)) y)).re := by
      rw [mul_assoc, Complex.mul_re]
      simp
    rw [← hfactor]; ring
  have hint_eq : ∫ y : R3, F' t₀ y = localMassDeriv s x₀ r t₀ := by
    simp_rw [hF'_eq]
    rw [integral_const_mul]
    have hint_j : ∀ j : Fin 3, Integrable (fun y : R3 =>
        ((phi x₀ r y : ℂ) * starRingEnd ℂ (s.u t₀ y) *
          (Complex.I * pdc j (pdc j (s.u t₀)) y)).re) volume := by
      intro j
      have hcd_pdc2 : Continuous (pdc j (pdc j (s.u t₀))) := by
        have hcd1 : ContDiff ℝ 1 (pdc j (s.u t₀)) :=
          (hC2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
        exact (hcd1.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const
      have hcont : Continuous (fun y : R3 =>
          ((phi x₀ r y : ℂ) * starRingEnd ℂ (s.u t₀ y) *
            (Complex.I * pdc j (pdc j (s.u t₀)) y)).re) :=
        Complex.continuous_re.comp (((Complex.continuous_ofReal.comp (contDiff_phi x₀ r).continuous).mul
          (Complex.continuous_conj.comp hC1.continuous)).mul (continuous_const.mul hcd_pdc2))
      have hcs : HasCompactSupport (fun y : R3 =>
          ((phi x₀ r y : ℂ) * starRingEnd ℂ (s.u t₀ y) *
            (Complex.I * pdc j (pdc j (s.u t₀)) y)).re) := by
        refine HasCompactSupport.of_support_subset_isCompact hK fun y hy => ?_
        by_contra hnot
        have h0 : phi x₀ r y = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [h0] at hy
      exact hcont.integrable_of_hasCompactSupport hcs
    rw [integral_finset_sum Finset.univ (fun j _ => hint_j j)]
    unfold localMassDeriv
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    let g : R3 → ℂ := fun y => (phi x₀ r y : ℂ) * starRingEnd ℂ (s.u t₀ y)
    let f : R3 → ℂ := fun y => Complex.I * pdc j (s.u t₀) y
    have hg_cd : ContDiff ℝ 1 g :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_phi x₀ r)).of_le (by simp) |>.mul
        (Complex.conjCLE.contDiff.comp hC1)
    have hg_cs : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact hK fun y hy => ?_
      by_contra hnot
      have h0 : phi x₀ r y = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [g, h0] at hy
    have hf_cd : ContDiff ℝ 1 f :=
      contDiff_const.mul ((hC2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
    have hf_pdc : ∀ y : R3, pdc j f y = Complex.I * pdc j (pdc j (s.u t₀)) y := by
      intro y
      have hdiff : DifferentiableAt ℝ (pdc j (s.u t₀)) y :=
        ((hC2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero y
      have h1 : HasFDerivAt f (Complex.I • fderiv ℝ (pdc j (s.u t₀)) y) y :=
        hdiff.hasFDerivAt.const_mul Complex.I
      change fderiv ℝ f y (e3 j) = _
      rw [h1.fderiv]; rfl
    have hg_pdc : ∀ y : R3, pdc j g y =
        (pd j (phi x₀ r) y : ℂ) * starRingEnd ℂ (s.u t₀ y) +
          (phi x₀ r y : ℂ) * starRingEnd ℂ (pdc j (s.u t₀) y) := by
      intro y
      have hda : DifferentiableAt ℝ (phi x₀ r) y := ((contDiff_phi x₀ r).differentiable (by simp)) y
      have hdu : DifferentiableAt ℝ (s.u t₀) y := hC1.differentiable one_ne_zero y
      have hdc : DifferentiableAt ℝ (fun z => starRingEnd ℂ (s.u t₀ z)) y :=
        Complex.conjCLE.differentiableAt.comp y hdu
      have h1 := pdc_ofReal_mul j hda hdc
      have h2 : pdc j (fun z => starRingEnd ℂ (s.u t₀ z)) y = starRingEnd ℂ (pdc j (s.u t₀) y) := by
        have hcomp := Complex.conjCLE.hasFDerivAt.comp y hdu.hasFDerivAt
        change fderiv ℝ (Complex.conjCLE ∘ s.u t₀) y (e3 j) = _
        rw [hcomp.fderiv]; rfl
      rw [h1, h2]
    have hibp := ibp_coord_complex_re hg_cd hg_cs hf_cd j
    have hlhs : (fun y : R3 => (g y * pdc j f y).re) =
        fun y => ((phi x₀ r y : ℂ) * starRingEnd ℂ (s.u t₀ y) *
          (Complex.I * pdc j (pdc j (s.u t₀)) y)).re := by
      ext y; rw [hf_pdc]
    have hrhs : (fun y : R3 => -(pdc j g y * f y).re) =
        fun y => pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t₀ y) * pdc j (s.u t₀) y).im := by
      ext y
      rw [hg_pdc]
      dsimp only [f]
      have hkill : ((phi x₀ r y : ℂ) * starRingEnd ℂ (pdc j (s.u t₀) y) *
          (Complex.I * pdc j (s.u t₀) y)).re = 0 := by
        have hcs' : starRingEnd ℂ (pdc j (s.u t₀) y) * pdc j (s.u t₀) y =
            (‖pdc j (s.u t₀) y‖ : ℂ) ^ 2 := by
          rw [Complex.conj_mul']
        have h1 : (phi x₀ r y : ℂ) * starRingEnd ℂ (pdc j (s.u t₀) y) *
            (Complex.I * pdc j (s.u t₀) y) =
            ((phi x₀ r y * ‖pdc j (s.u t₀) y‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
          calc (phi x₀ r y : ℂ) * starRingEnd ℂ (pdc j (s.u t₀) y) * (Complex.I * pdc j (s.u t₀) y)
              = (phi x₀ r y : ℂ) * (starRingEnd ℂ (pdc j (s.u t₀) y) * pdc j (s.u t₀) y) * Complex.I := by ring
            _ = (phi x₀ r y : ℂ) * (‖pdc j (s.u t₀) y‖ : ℂ) ^ 2 * Complex.I := by rw [hcs']
            _ = ((phi x₀ r y * ‖pdc j (s.u t₀) y‖ ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [add_mul, Complex.add_re, hkill, add_zero]
      have h2 : ((pd j (phi x₀ r) y : ℂ) * starRingEnd ℂ (s.u t₀ y) *
          (Complex.I * pdc j (s.u t₀) y)).re =
          -(pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t₀ y) * pdc j (s.u t₀) y).im) := by
        have h3 : (pd j (phi x₀ r) y : ℂ) * starRingEnd ℂ (s.u t₀ y) *
            (Complex.I * pdc j (s.u t₀) y) =
            (pd j (phi x₀ r) y : ℂ) * (Complex.I * (starRingEnd ℂ (s.u t₀ y) * pdc j (s.u t₀) y)) := by ring
        rw [h3]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [h2, neg_neg]
    rw [← hlhs, hibp]
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun y => congrFun hrhs y)
  rwa [hint_eq] at hraw

lemma localMassDeriv_bound {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {C_bump : ℝ} (hC_pos : 0 < C_bump)
    (hC_bd : ∀ x₀ : R3, ∀ r : ℝ, 0 < r → ∀ j : Fin 3, ∀ y : R3, ‖pd j (phi x₀ r) y‖ ≤ C_bump / r)
    (x₀ : R3) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (-l) l)
    {S : Set R3} (hS_meas : MeasurableSet S)
    (hS_ann : {y : R3 | r ≤ ‖y - x₀‖ ∧ ‖y - x₀‖ ≤ 2 * r} ⊆ S) :
    |localMassDeriv s x₀ r t| ≤
      24 * C_bump * (∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 6 : ℝ) *
        Real.sqrt (∑ j : Fin 3, ∫ y in S, ‖pdc j (s.u t) y‖ ^ 2) := by
  obtain ⟨ψ, hψ⟩ := s.schwartz t ht
  let A : Set R3 := {y : R3 | r ≤ ‖y - x₀‖ ∧ ‖y - x₀‖ ≤ 2 * r}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable).inter
      (measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const)
  have hA_ball : A ⊆ {y : R3 | ‖y - x₀‖ ≤ 2 * r} := fun _ hy => hy.2
  have hu2_int : Integrable (fun y : R3 => ‖s.u t y‖ ^ 2) volume := by
    rw [hψ]; exact schwartz_integrable_pow ψ 2 (by norm_num)
  have hu6_int : Integrable (fun y : R3 => ‖s.u t y‖ ^ 6) volume := by
    rw [hψ]; exact schwartz_integrable_pow ψ 6 (by norm_num)
  have hdu2_int : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (s.u t) y‖ ^ 2) volume := fun j => by
    have h1 : (fun y : R3 => ‖pdc j (s.u t) y‖ ^ 2) = fun y => ‖(schwartzPdc j ψ : R3 → ℂ) y‖ ^ 2 := by
      ext y; rw [hψ]; rfl
    rw [h1]; exact schwartz_integrable_pow (schwartzPdc j ψ) 2 (by norm_num)
  have hterm : ∀ j : Fin 3,
      |∫ y : R3, pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im| ≤
        (4 * C_bump) * (∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 6 : ℝ) *
          Real.sqrt (∫ y in S, ‖pdc j (s.u t) y‖ ^ 2) := by
    intro j
    have hzero : ∀ y : R3, y ∉ A →
        pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im = 0 := by
      intro y hy
      simp only [A, mem_setOf_eq, not_and_or, not_le] at hy
      rcases hy with hlt | hgt
      · rw [pd_phi_eq_zero_of_norm_lt hr j hlt, zero_mul]
      · rw [pd_phi_eq_zero_of_two_mul_lt hr j hgt, zero_mul]
    have heqA : ∫ y : R3, pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im =
        ∫ y in A, pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im := by
      rw [← integral_indicator hA_meas]
      congr 1; ext y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, hzero y hy]
    rw [heqA]
    have hmul_int : Integrable (fun y : R3 => ‖s.u t y‖ * ‖pdc j (s.u t) y‖) volume := by
      have h1 : (fun y : R3 => ‖s.u t y‖ * ‖pdc j (s.u t) y‖) =
          fun y => ‖(ψ : R3 → ℂ) y‖ * ‖(schwartzPdc j ψ : R3 → ℂ) y‖ := by
        ext y; rw [hψ]; rfl
      rw [h1]; exact schwartz_integrable_mul_norm ψ (schwartzPdc j ψ)
    have habs_le : |∫ y in A, pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im| ≤
        (C_bump / r) * ∫ y in A, ‖s.u t y‖ * ‖pdc j (s.u t) y‖ := by
      calc |∫ y in A, pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im|
          ≤ ∫ y in A, ‖pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ y in A, (C_bump / r) * (‖s.u t y‖ * ‖pdc j (s.u t) y‖) := by
            apply setIntegral_mono_on
            · have hint_raw : IntegrableOn (fun y : R3 =>
                  pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im) A volume := by
                refine (hmul_int.integrableOn.const_mul (C_bump / r)).mono' ?_
                  (Eventually.of_forall fun y => ?_)
                · have hcont : Continuous (fun y : R3 =>
                      pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im) := by
                    have hpd_c : Continuous (pd j (phi x₀ r)) :=
                      ((contDiff_phi x₀ r).fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
                    have hu_c : Continuous (s.u t) := by rw [hψ]; exact ψ.continuous
                    have hdu_c : Continuous (pdc j (s.u t)) := by
                      have : pdc j (s.u t) = (schwartzPdc j ψ : R3 → ℂ) := by ext y; rw [hψ]; rfl
                      rw [this]; exact (schwartzPdc j ψ).continuous
                    exact hpd_c.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp hu_c).mul hdu_c))
                  exact hcont.aestronglyMeasurable
                · rw [Real.norm_eq_abs, abs_mul]
                  have h1 : |pd j (phi x₀ r) y| ≤ C_bump / r := by
                    simpa [Real.norm_eq_abs] using hC_bd x₀ r hr j y
                  have h2 : |(starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im| ≤
                      ‖s.u t y‖ * ‖pdc j (s.u t) y‖ := by
                    calc |(starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im|
                        ≤ ‖starRingEnd ℂ (s.u t y) * pdc j (s.u t) y‖ := Complex.abs_im_le_norm _
                      _ = ‖s.u t y‖ * ‖pdc j (s.u t) y‖ := by rw [norm_mul, Complex.norm_conj]
                  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              exact hint_raw.norm
            · exact hmul_int.integrableOn.const_mul (C_bump / r)
            · exact hA_meas
            · intro y _
              rw [Real.norm_eq_abs, abs_mul]
              have h1 : |pd j (phi x₀ r) y| ≤ C_bump / r := by
                simpa [Real.norm_eq_abs] using hC_bd x₀ r hr j y
              have h2 : |(starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im| ≤
                  ‖s.u t y‖ * ‖pdc j (s.u t) y‖ := by
                calc |(starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im|
                    ≤ ‖starRingEnd ℂ (s.u t y) * pdc j (s.u t) y‖ := Complex.abs_im_le_norm _
                  _ = ‖s.u t y‖ * ‖pdc j (s.u t) y‖ := by rw [norm_mul, Complex.norm_conj]
              exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (C_bump / r) * ∫ y in A, ‖s.u t y‖ * ‖pdc j (s.u t) y‖ := integral_const_mul _ _
    have hcs := integral_mul_le_cs hA_meas (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
      hmul_int.integrableOn hu2_int.integrableOn (hdu2_int j).integrableOn
    have hL2 := integral_sq_le_ball_pow6 (x₀ := x₀) (ρ := 2 * r) (by positivity) hA_meas hA_ball
      hu2_int.integrableOn hu6_int.integrableOn
    have hA_le_S6 : ∫ y in A, ‖s.u t y‖ ^ 6 ≤ ∫ y in S, ‖s.u t y‖ ^ 6 :=
      setIntegral_mono_set hu6_int.integrableOn (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall hS_ann)
    have hA_le_S2 : ∫ y in A, ‖pdc j (s.u t) y‖ ^ 2 ≤ ∫ y in S, ‖pdc j (s.u t) y‖ ^ 2 :=
      setIntegral_mono_set (hdu2_int j).integrableOn (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall hS_ann)
    have hsqrt_L2 : Real.sqrt (∫ y in A, ‖s.u t y‖ ^ 2) ≤
        (4 * r) * (∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 6 : ℝ) := by
      have h1 : ∫ y in A, ‖s.u t y‖ ^ 2 ≤ 16 * r ^ 2 * (∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 3 : ℝ) := by
        have hmono : (∫ y in A, ‖s.u t y‖ ^ 6) ^ (1 / 3 : ℝ) ≤ (∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (setIntegral_nonneg hA_meas fun _ _ => by positivity) hA_le_S6 (by norm_num)
        calc ∫ y in A, ‖s.u t y‖ ^ 2
            ≤ 4 * (2 * r) ^ 2 * (∫ y in A, ‖s.u t y‖ ^ 6) ^ (1 / 3 : ℝ) := hL2
          _ = 16 * r ^ 2 * (∫ y in A, ‖s.u t y‖ ^ 6) ^ (1 / 3 : ℝ) := by ring
          _ ≤ 16 * r ^ 2 * (∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
      calc Real.sqrt (∫ y in A, ‖s.u t y‖ ^ 2)
          ≤ Real.sqrt (16 * r ^ 2 * (∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 3 : ℝ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (16 * r ^ 2) * Real.sqrt ((∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 3 : ℝ)) :=
            Real.sqrt_mul (by positivity) _
        _ = (4 * r) * (∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 6 : ℝ) := by
            congr 1
            · rw [show 16 * r ^ 2 = (4 * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
            · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (setIntegral_nonneg hS_meas fun _ _ => by positivity)]
              norm_num
    have hsqrt_du : Real.sqrt (∫ y in A, ‖pdc j (s.u t) y‖ ^ 2) ≤
        Real.sqrt (∫ y in S, ‖pdc j (s.u t) y‖ ^ 2) := Real.sqrt_le_sqrt hA_le_S2
    calc |∫ y in A, pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im|
        ≤ (C_bump / r) * ∫ y in A, ‖s.u t y‖ * ‖pdc j (s.u t) y‖ := habs_le
      _ ≤ (C_bump / r) * (Real.sqrt (∫ y in A, ‖s.u t y‖ ^ 2) *
            Real.sqrt (∫ y in A, ‖pdc j (s.u t) y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (C_bump / r) * ((4 * r * (∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 6 : ℝ)) *
            Real.sqrt (∫ y in S, ‖pdc j (s.u t) y‖ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hsqrt_L2 hsqrt_du (Real.sqrt_nonneg _) (by positivity)
      _ = (4 * C_bump) * (∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 6 : ℝ) *
            Real.sqrt (∫ y in S, ‖pdc j (s.u t) y‖ ^ 2) := by
          field_simp
  unfold localMassDeriv
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum_abs : |∑ j : Fin 3, ∫ y : R3, pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im| ≤
      ∑ j : Fin 3, |∫ y : R3, pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsum_le : ∑ j : Fin 3, |∫ y : R3, pd j (phi x₀ r) y * (starRingEnd ℂ (s.u t y) * pdc j (s.u t) y).im| ≤
      ∑ _j : Fin 3, (4 * C_bump) * (∫ y in S, ‖s.u t y‖ ^ 6) ^ (1 / 6 : ℝ) *
        Real.sqrt (∑ i : Fin 3, ∫ y in S, ‖pdc i (s.u t) y‖ ^ 2) := by
    refine Finset.sum_le_sum fun j _ => le_trans (hterm j) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun i : Fin 3 => ∫ y in S, ‖pdc i (s.u t) y‖ ^ 2)
      (fun i _ => setIntegral_nonneg hS_meas fun _ _ => sq_nonneg _)
      (Finset.mem_univ j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum_le
  linarith

lemma localMass_lip {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
    (x₀ : R3) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {u v : ℝ} (hu : -l ≤ u) (huv : u ≤ v) (hv : v ≤ l)
    (hderiv : ∀ t ∈ Ioo u v, |localMassDeriv s x₀ r t| ≤ M) :
    |localMass s x₀ r v - localMass s x₀ r u| ≤ M * (v - u) := by
  have hcont : ContinuousOn (localMass s x₀ r) (Icc u v) :=
    (continuousOn_localMass s x₀ hr).mono (Icc_subset_Icc hu hv)
  have h1 : MonotoneOn (fun t => M * t - localMass s x₀ r t) (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
    · exact (continuousOn_const.mul continuousOn_id).sub hcont
    · intro t ht
      rw [interior_Icc] at ht
      have hd := hasDerivAt_localMass hl s x₀ hr ⟨lt_of_le_of_lt hu ht.1, lt_of_lt_of_le ht.2 hv⟩
      exact (((hasDerivAt_id t).const_mul M).sub hd).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd := hasDerivAt_localMass hl s x₀ hr ⟨lt_of_le_of_lt hu ht.1, lt_of_lt_of_le ht.2 hv⟩
      have hdd : HasDerivAt (fun τ => M * τ - localMass s x₀ r τ) (M * 1 - localMassDeriv s x₀ r t) t :=
        ((hasDerivAt_id t).const_mul M).sub hd
      rw [hdd.deriv, mul_one]
      have hbd := (abs_le.mp (hderiv t ht)).2
      linarith
  have h2 : MonotoneOn (fun t => localMass s x₀ r t + M * t) (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
    · exact hcont.add (continuousOn_const.mul continuousOn_id)
    · intro t ht
      rw [interior_Icc] at ht
      have hd := hasDerivAt_localMass hl s x₀ hr ⟨lt_of_le_of_lt hu ht.1, lt_of_lt_of_le ht.2 hv⟩
      exact (hd.add ((hasDerivAt_id t).const_mul M)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd := hasDerivAt_localMass hl s x₀ hr ⟨lt_of_le_of_lt hu ht.1, lt_of_lt_of_le ht.2 hv⟩
      have hdd : HasDerivAt (fun τ => localMass s x₀ r τ + M * τ) (localMassDeriv s x₀ r t + M * 1) t :=
        hd.add ((hasDerivAt_id t).const_mul M)
      rw [hdd.deriv, mul_one]
      have hbd := (abs_le.mp (hderiv t ht)).1
      linarith
  have hm1 := h1 (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  have hm2 := h2 (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/- ### Section 4: Pointwise Local Mass Lower Bound -/

lemma norm_add_sq_le (z w : ℂ) : ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := norm_add_le z w
  nlinarith [sq_nonneg (‖z‖ - ‖w‖), norm_nonneg (z + w)]

lemma norm_sub_sq_le (z w : ℂ) : ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := norm_sub_le z w
  nlinarith [sq_nonneg (‖z‖ - ‖w‖), norm_nonneg (z - w)]

lemma localMass_lower_bound {C_bump : ℝ} (hC_pos : 0 < C_bump)
    (hC_bd : ∀ x₀ : R3, ∀ r : ℝ, 0 < r → ∀ j : Fin 3, ∀ y : R3, ‖pd j (phi x₀ r) y‖ ≤ C_bump / r)
    {E : ℝ} (hE : 0 < E) :
    ∃ η₁ > 0, ∃ c₀ > 0,
      ∀ ψ : SchwartzMap R3 ℂ, (4 / 5) * E ≤ NLSCritical.energy (ψ : R3 → ℂ) →
      ∀ x : R3, ∀ N R : ℝ, 0 < N → 1 ≤ R →
      (∫ y in {y : R3 | R / N ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) + (1 / 6) * ‖(ψ : R3 → ℂ) y‖ ^ 6) ≤ η₁) →
      (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 ≤ η₁) →
      c₀ / (R ^ 2 * N ^ 2) ≤ ∫ y : R3, phi x (R / N) y * ‖(ψ : R3 → ℂ) y‖ ^ 2 := by
  let k₀ : ℝ := min (E / 2) (1 / 100)
  have hk₀_pos : 0 < k₀ := lt_min (by positivity) (by norm_num)
  let c₀ : ℝ := k₀ / (64 * Real.pi ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  -- Choose η₁ so that error terms are tiny compared to √k₀ / (4π)
  let A : ℝ := Real.sqrt k₀ / (8 * Real.pi)
  have hA_pos : 0 < A := by positivity
  let η₁ : ℝ := min (min (A ^ 2 / 4) ((Real.sqrt k₀ / (16 * Real.sqrt 2)) ^ 2))
    (((Real.sqrt k₀ / (64 * C_bump)) ^ 6) / 6)
  have hη₁_pos : 0 < η₁ := by positivity
  refine ⟨η₁, hη₁_pos, c₀, hc₀_pos, fun ψ hEψ x N R hN hR hphys hfreq => ?_⟩
  let r : ℝ := R / N
  have hr_pos : 0 < r := div_pos (by linarith) hN
  let χ : R3 → ℝ := phi x r
  let g_fun : R3 → ℂ := fun y => (χ y : ℂ) * ψ y
  have hg_cd : ContDiff ℝ ∞ g_fun :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_phi x r)).mul ψ.smooth'
  have hg_cs : HasCompactSupport g_fun := by
    refine HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_phi (x₀ := x) hr_pos).isCompact fun y hy => ?_
    by_contra hnot
    have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [g_fun, h0] at hy
  let g : SchwartzMap R3 ℂ := compactToSchwartz hg_cd hg_cs
  let h : SchwartzMap R3 ℂ := ψ - g
  -- Step 1: Bound ∑_j ∫ ‖pdc j h‖^2
  have hh_pdc : ∀ j : Fin 3, ∀ y : R3,
      pdc j (h : R3 → ℂ) y = ((1 - χ y : ℝ) : ℂ) * pdc j (ψ : R3 → ℂ) y -
        (pd j χ y : ℂ) * ψ y := by
    intro j y
    have hfun : (h : R3 → ℂ) = fun z => ((1 - χ z : ℝ) : ℂ) * ψ z := by
      ext z; change ψ z - (χ z : ℂ) * ψ z = _; push_cast; ring
    rw [hfun]
    have hda : DifferentiableAt ℝ (fun z => 1 - χ z) y :=
      (differentiableAt_const 1).sub (((contDiff_phi x r).differentiable (by simp)) y)
    have hdu : DifferentiableAt ℝ (ψ : R3 → ℂ) y := ψ.differentiableAt
    rw [pdc_ofReal_mul j hda hdu]
    have hpd_sub : pd j (fun z => 1 - χ z) y = -pd j χ y := by
      unfold pd
      have hdiff_χ : DifferentiableAt ℝ χ y := ((contDiff_phi x r).differentiable (by simp)) y
      have h1 : HasFDerivAt (fun z => 1 - χ z) (0 - fderiv ℝ χ y) y :=
        (hasFDerivAt_const (1 : ℝ) y).sub hdiff_χ.hasFDerivAt
      rw [h1.fderiv]; simp
    rw [hpd_sub]; push_cast; ring
  let S_out : Set R3 := {y : R3 | r ≤ ‖y - x‖}
  have hS_out_meas : MeasurableSet S_out :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  let S_ann : Set R3 := {y : R3 | r ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * r}
  have hS_ann_meas : MeasurableSet S_ann :=
    hS_out_meas.inter (measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const)
  have hkin_int : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) volume := fun j => by
    have h1 : (fun y : R3 => ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) = fun y => ‖(schwartzPdc j ψ : R3 → ℂ) y‖ ^ 2 := rfl
    rw [h1]; exact schwartz_integrable_pow (schwartzPdc j ψ) 2 (by norm_num)
  have hpot_int : Integrable (fun y : R3 => ‖(ψ : R3 → ℂ) y‖ ^ 6) volume :=
    schwartz_integrable_pow ψ 6 (by norm_num)
  have hpot_out : ∫ y in S_out, ‖(ψ : R3 → ℂ) y‖ ^ 6 ≤ 6 * η₁ := by
    have hle : ∫ y in S_out, (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6 ≤ η₁ := by
      have h1 : IntegrableOn (fun y : R3 =>
          (1 / 2) * (∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) + (1 / 6) * ‖(ψ : R3 → ℂ) y‖ ^ 6)
          S_out volume :=
        ((integrable_finset_sum Finset.univ (fun j _ => hkin_int j)).const_mul _ |>.add
          (hpot_int.const_mul _)).integrableOn
      have hmono := setIntegral_mono_on (hpot_int.const_mul (1 / 6)).integrableOn h1 hS_out_meas
        fun y _ => by
          have : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 := by positivity
          linarith
      exact le_trans hmono hphys
    rw [integral_const_mul] at hle; linarith
  have hkin_out : ∑ j : Fin 3, ∫ y in S_out, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 ≤ 2 * η₁ := by
    have hle : ∫ y in S_out, (1 / 2 : ℝ) * ∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 ≤ η₁ := by
      have h1 : IntegrableOn (fun y : R3 =>
          (1 / 2) * (∑ j : Fin 3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) + (1 / 6) * ‖(ψ : R3 → ℂ) y‖ ^ 6)
          S_out volume :=
        ((integrable_finset_sum Finset.univ (fun j _ => hkin_int j)).const_mul _ |>.add
          (hpot_int.const_mul _)).integrableOn
      have hmono := setIntegral_mono_on
        ((integrable_finset_sum Finset.univ (fun j _ => hkin_int j)).const_mul (1 / 2)).integrableOn
        h1 hS_out_meas fun y _ => by
          have : 0 ≤ (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6 := by positivity
          linarith
      exact le_trans hmono hphys
    rw [integral_const_mul, integral_finset_sum Finset.univ (fun j _ => (hkin_int j).integrableOn)] at hle
    linarith
  have hL2_ann : ∫ y in S_ann, ‖(ψ : R3 → ℂ) y‖ ^ 2 ≤ 16 * r ^ 2 * (6 * η₁) ^ (1 / 3 : ℝ) := by
    have h1 := integral_sq_le_ball_pow6 (f := (ψ : R3 → ℂ)) (x₀ := x) (ρ := 2 * r) (by positivity)
      hS_ann_meas (fun _ hy => hy.2) (schwartz_integrable_pow ψ 2 (by norm_num)).integrableOn
      hpot_int.integrableOn
    have h2 : ∫ y in S_ann, ‖(ψ : R3 → ℂ) y‖ ^ 6 ≤ 6 * η₁ :=
      le_trans (setIntegral_mono_set hpot_int.integrableOn (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun _ hy => hy.1)) hpot_out
    have h3 : (∫ y in S_ann, ‖(ψ : R3 → ℂ) y‖ ^ 6) ^ (1 / 3 : ℝ) ≤ (6 * η₁) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (setIntegral_nonneg hS_ann_meas fun _ _ => by positivity) h2 (by norm_num)
    calc ∫ y in S_ann, ‖(ψ : R3 → ℂ) y‖ ^ 2
        ≤ 4 * (2 * r) ^ 2 * (∫ y in S_ann, ‖(ψ : R3 → ℂ) y‖ ^ 6) ^ (1 / 3 : ℝ) := h1
      _ = 16 * r ^ 2 * (∫ y in S_ann, ‖(ψ : R3 → ℂ) y‖ ^ 6) ^ (1 / 3 : ℝ) := by ring
      _ ≤ 16 * r ^ 2 * (6 * η₁) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hh_kin_j : ∀ j : Fin 3, ∫ y : R3, ‖pdc j (h : R3 → ℂ) y‖ ^ 2 ≤
      2 * (∫ y in S_out, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) +
        2 * (C_bump / r) ^ 2 * (∫ y in S_ann, ‖(ψ : R3 → ℂ) y‖ ^ 2) := by
    intro j
    have hint_h : Integrable (fun y : R3 => ‖pdc j (h : R3 → ℂ) y‖ ^ 2) volume := by
      have : (fun y : R3 => ‖pdc j (h : R3 → ℂ) y‖ ^ 2) = fun y => ‖(schwartzPdc j h : R3 → ℂ) y‖ ^ 2 := rfl
      rw [this]; exact schwartz_integrable_pow (schwartzPdc j h) 2 (by norm_num)
    have hint_rhs : Integrable (fun y : R3 =>
        S_out.indicator (fun y => 2 * ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) y +
        S_ann.indicator (fun y => 2 * (C_bump / r) ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2) y) volume :=
      ((hkin_int j).const_mul 2).indicator hS_out_meas |>.add
        (((schwartz_integrable_pow ψ 2 (by norm_num)).const_mul _).indicator hS_ann_meas)
    have hpt : ∀ y : R3, ‖pdc j (h : R3 → ℂ) y‖ ^ 2 ≤
        S_out.indicator (fun y => 2 * ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) y +
        S_ann.indicator (fun y => 2 * (C_bump / r) ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2) y := by
      intro y
      rw [hh_pdc j y]
      have hsq : ‖((1 - χ y : ℝ) : ℂ) * pdc j (ψ : R3 → ℂ) y - (pd j χ y : ℂ) * ψ y‖ ^ 2 ≤
          2 * ‖((1 - χ y : ℝ) : ℂ) * pdc j (ψ : R3 → ℂ) y‖ ^ 2 + 2 * ‖(pd j χ y : ℂ) * ψ y‖ ^ 2 := by
        have htri : ‖((1 - χ y : ℝ) : ℂ) * pdc j (ψ : R3 → ℂ) y - (pd j χ y : ℂ) * ψ y‖ ≤
            ‖((1 - χ y : ℝ) : ℂ) * pdc j (ψ : R3 → ℂ) y‖ + ‖(pd j χ y : ℂ) * ψ y‖ :=
          norm_sub_le _ _
        nlinarith [sq_nonneg (‖((1 - χ y : ℝ) : ℂ) * pdc j (ψ : R3 → ℂ) y‖ - ‖(pd j χ y : ℂ) * ψ y‖),
          norm_nonneg (((1 - χ y : ℝ) : ℂ) * pdc j (ψ : R3 → ℂ) y - (pd j χ y : ℂ) * ψ y)]
      have ht1 : 2 * ‖((1 - χ y : ℝ) : ℂ) * pdc j (ψ : R3 → ℂ) y‖ ^ 2 ≤
          S_out.indicator (fun y => 2 * ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) y := by
        by_cases hy : y ∈ S_out
        · rw [indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          have h01 : |1 - χ y| ≤ 1 := by
            rw [abs_le]; exact ⟨by linarith [phi_le_one x r y], by linarith [phi_nonneg x r y]⟩
          have hsq1 : |1 - χ y| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (1 - χ y)]
          nlinarith [sq_nonneg ‖pdc j (ψ : R3 → ℂ) y‖]
        · rw [indicator_of_notMem hy]
          have hlt : ‖y - x‖ < r := by simpa [S_out] using hy
          rw [show χ y = 1 from phi_eq_one_of_norm_le hr_pos hlt.le]; simp
      have ht2 : 2 * ‖(pd j χ y : ℂ) * ψ y‖ ^ 2 ≤
          S_ann.indicator (fun y => 2 * (C_bump / r) ^ 2 * ‖(ψ : R3 → ℂ) y‖ ^ 2) y := by
        by_cases hy : y ∈ S_ann
        · rw [indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          have hbd : |pd j χ y| ≤ C_bump / r := by simpa [Real.norm_eq_abs] using hC_bd x r hr_pos j y
          have hsqb : |pd j χ y| ^ 2 ≤ (C_bump / r) ^ 2 := by nlinarith [abs_nonneg (pd j χ y)]
          nlinarith [sq_nonneg ‖(ψ : R3 → ℂ) y‖]
        · rw [indicator_of_notMem hy]
          simp only [S_ann, mem_setOf_eq, not_and_or, not_le] at hy
          rcases hy with hlt | hgt
          · rw [pd_phi_eq_zero_of_norm_lt hr_pos j hlt]; simp
          · rw [pd_phi_eq_zero_of_two_mul_lt hr_pos j hgt]; simp
      linarith
    have hint_le := integral_mono hint_h hint_rhs hpt
    have hadd_int := integral_add (((hkin_int j).const_mul 2).indicator hS_out_meas)
      ((((schwartz_integrable_pow ψ 2 (by norm_num)).const_mul (2 * (C_bump / r) ^ 2)).indicator hS_ann_meas))
    rw [hadd_int, integral_indicator hS_out_meas, integral_indicator hS_ann_meas,
      integral_const_mul, integral_const_mul] at hint_le
    exact hint_le
  have hh_kin_sum : ∑ j : Fin 3, ∫ y : R3, ‖pdc j (h : R3 → ℂ) y‖ ^ 2 ≤
      4 * η₁ + 96 * C_bump ^ 2 * (6 * η₁) ^ (1 / 3 : ℝ) := by
    have h1 : ∑ j : Fin 3, ∫ y : R3, ‖pdc j (h : R3 → ℂ) y‖ ^ 2 ≤
        (∑ j : Fin 3, 2 * ∫ y in S_out, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2) +
        (∑ _j : Fin 3, 2 * (C_bump / r) ^ 2 * ∫ y in S_ann, ‖(ψ : R3 → ℂ) y‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hh_kin_j j
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at h1
    have h2 : 3 * (2 * (C_bump / r) ^ 2 * ∫ y in S_ann, ‖(ψ : R3 → ℂ) y‖ ^ 2) ≤
        96 * C_bump ^ 2 * (6 * η₁) ^ (1 / 3 : ℝ) := by
      have hcalc : 3 * (2 * (C_bump / r) ^ 2 * (16 * r ^ 2 * (6 * η₁) ^ (1 / 3 : ℝ))) =
          96 * C_bump ^ 2 * (6 * η₁) ^ (1 / 3 : ℝ) := by field_simp; ring
      rw [← hcalc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2_ann (by positivity)) (by norm_num)
    linarith
  -- Step 2: Combine Fourier kinetic identity for g = ψ - h with frequency tightness
  have hh_kin_small : ∑ j : Fin 3, ∫ y : R3, ‖pdc j (h : R3 → ℂ) y‖ ^ 2 ≤ k₀ / 16 := by
    have h1 : 4 * η₁ ≤ k₀ / 32 := by
      have hle : η₁ ≤ (Real.sqrt k₀ / (16 * Real.sqrt 2)) ^ 2 :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      have hcalc : 4 * (Real.sqrt k₀ / (16 * Real.sqrt 2)) ^ 2 = k₀ / 128 := by
        rw [div_pow, Real.sq_sqrt hk₀_pos.le, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      nlinarith
    have h2 : 96 * C_bump ^ 2 * (6 * η₁) ^ (1 / 3 : ℝ) ≤ k₀ / 32 := by
      have hle : 6 * η₁ ≤ (Real.sqrt k₀ / (64 * C_bump)) ^ 6 := by
        have := min_le_right (min (A ^ 2 / 4) ((Real.sqrt k₀ / (16 * Real.sqrt 2)) ^ 2))
          (((Real.sqrt k₀ / (64 * C_bump)) ^ 6) / 6)
        linarith
      have hrp : (6 * η₁) ^ (1 / 3 : ℝ) ≤ (Real.sqrt k₀ / (64 * C_bump)) ^ 2 := by
        calc (6 * η₁) ^ (1 / 3 : ℝ)
            ≤ ((Real.sqrt k₀ / (64 * C_bump)) ^ 6) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hle (by norm_num)
          _ = (Real.sqrt k₀ / (64 * C_bump)) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
      have hcalc : 96 * C_bump ^ 2 * (Real.sqrt k₀ / (64 * C_bump)) ^ 2 = (3 / 128) * k₀ := by
        rw [div_pow, Real.sq_sqrt hk₀_pos.le, mul_pow]
        field_simp; ring
      have hle2 := mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ 96 * C_bump ^ 2)
      linarith
    linarith
  -- Step 3: Lower bound ∫_{|ξ| ≤ R*N} ‖ξ‖^2 ‖𝓕 g ξ‖^2 via triangle inequality in L^2
  have hF_lin : ∀ ξ : R3, FourierTransform.fourier (g : R3 → ℂ) ξ =
      FourierTransform.fourier (ψ : R3 → ℂ) ξ - FourierTransform.fourier (h : R3 → ℂ) ξ := by
    intro ξ
    have hsub : (g : R3 → ℂ) = fun y => ψ y - h y := by ext y; change g y = ψ y - (ψ y - g y); ring
    rw [hsub, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    have hi1 : Integrable (fun y : R3 => Real.fourierChar (-inner ℝ y ξ) • ψ y) volume := by
      have hfun : (fun y : R3 => Real.fourierChar (-inner ℝ y ξ) • ψ y) =
          fun y => Complex.exp (((2 * Real.pi * (-inner ℝ y ξ) : ℝ) : ℂ) * Complex.I) * ψ y := by
        ext y; simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      rw [hfun]
      refine (ψ.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const).neg)).mul continuous_const)).mul
          ψ.continuous).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hi2 : Integrable (fun y : R3 => Real.fourierChar (-inner ℝ y ξ) • h y) volume := by
      have hfun : (fun y : R3 => Real.fourierChar (-inner ℝ y ξ) • h y) =
          fun y => Complex.exp (((2 * Real.pi * (-inner ℝ y ξ) : ℝ) : ℂ) * Complex.I) * h y := by
        ext y; simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      rw [hfun]
      refine (h.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const).neg)).mul continuous_const)).mul
          h.continuous).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← integral_sub hi1 hi2]
    congr 1; ext y; exact smul_sub _ _ _
  -- On |ξ| ≥ R * N: ‖ξ‖^2 ‖𝓕 g ξ‖^2 ≤ 2 ‖ξ‖^2 ‖𝓕 ψ ξ‖^2 + 2 ‖ξ‖^2 ‖𝓕 h ξ‖^2
  let S_hi : Set R3 := {ξ : R3 | R * N ≤ ‖ξ‖}
  let S_lo : Set R3 := {ξ : R3 | ‖ξ‖ < R * N}
  have hS_hi_meas : MeasurableSet S_hi := measurableSet_le measurable_const continuous_norm.measurable
  have hS_lo_meas : MeasurableSet S_lo := measurableSet_lt continuous_norm.measurable measurable_const
  have hg_hi : ∫ ξ in S_hi, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 ≤
      2 * η₁ + 2 * (1 / (4 * Real.pi ^ 2)) * (k₀ / 16) := by
    have hpt : ∀ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 ≤
        2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) +
        2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (h : R3 → ℂ) ξ‖ ^ 2) := by
      intro ξ
      rw [hF_lin ξ]
      have hsq := norm_sub_sq_le (FourierTransform.fourier (ψ : R3 → ℂ) ξ) (FourierTransform.fourier (h : R3 → ℂ) ξ)
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖ξ‖)
      linarith
    have hle := setIntegral_mono_on (integrable_norm_sq_mul_fourier_sq g).integrableOn
      (((integrable_norm_sq_mul_fourier_sq ψ).const_mul 2).add
        ((integrable_norm_sq_mul_fourier_sq h).const_mul 2)).integrableOn hS_hi_meas fun ξ _ => hpt ξ
    simp only [Pi.add_apply] at hle
    rw [integral_add ((integrable_norm_sq_mul_fourier_sq ψ).const_mul 2).integrableOn
      ((integrable_norm_sq_mul_fourier_sq h).const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul] at hle
    have hψ_hi : ∫ ξ in S_hi, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 ≤ η₁ :=
      le_trans (setIntegral_mono_set (integrable_norm_sq_mul_fourier_sq ψ).integrableOn
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ hξ => Or.inr hξ)) hfreq
    have hh_hi : ∫ ξ in S_hi, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (h : R3 → ℂ) ξ‖ ^ 2 ≤
        (1 / (4 * Real.pi ^ 2)) * (k₀ / 16) := by
      have h1 : ∫ ξ in S_hi, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (h : R3 → ℂ) ξ‖ ^ 2 ≤
          ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (h : R3 → ℂ) ξ‖ ^ 2 :=
        setIntegral_le_integral (integrable_norm_sq_mul_fourier_sq h) (Eventually.of_forall fun _ => by positivity)
      rw [plancherel_kinetic_schwartz h] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hh_kin_small (by positivity))
    linarith
  -- Total kinetic of g: √(kin g) ≥ √(kin ψ) - √(kin h) ≥ √k₀ - √k₀/4 = (3/4)√k₀, so kin g ≥ (9/16) k₀
  -- Even simpler: kin ψ ≤ 2 * kin g + 2 * kin h, so kin g ≥ (1/2) kin ψ - kin h ≥ (1/2) k₀ - (1/16) k₀ = (7/16) k₀!
  have hg_kin_ge : (7 / 16) * k₀ ≤ ∑ j : Fin 3, ∫ y : R3, ‖pdc j (g : R3 → ℂ) y‖ ^ 2 := by
    have hψ_ge : k₀ ≤ ∑ j : Fin 3, ∫ y : R3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 :=
      kinetic_lower_of_energy hE ψ hEψ
    have htri_sum : ∑ j : Fin 3, ∫ y : R3, ‖pdc j (ψ : R3 → ℂ) y‖ ^ 2 ≤
        2 * (∑ j : Fin 3, ∫ y : R3, ‖pdc j (g : R3 → ℂ) y‖ ^ 2) +
        2 * (∑ j : Fin 3, ∫ y : R3, ‖pdc j (h : R3 → ℂ) y‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hint_g : Integrable (fun y : R3 => ‖pdc j (g : R3 → ℂ) y‖ ^ 2) volume := by
        have : (fun y : R3 => ‖pdc j (g : R3 → ℂ) y‖ ^ 2) = fun y => ‖(schwartzPdc j g : R3 → ℂ) y‖ ^ 2 := rfl
        rw [this]; exact schwartz_integrable_pow (schwartzPdc j g) 2 (by norm_num)
      have hint_h : Integrable (fun y : R3 => ‖pdc j (h : R3 → ℂ) y‖ ^ 2) volume := by
        have : (fun y : R3 => ‖pdc j (h : R3 → ℂ) y‖ ^ 2) = fun y => ‖(schwartzPdc j h : R3 → ℂ) y‖ ^ 2 := rfl
        rw [this]; exact schwartz_integrable_pow (schwartzPdc j h) 2 (by norm_num)
      have hle := integral_mono (hkin_int j) ((hint_g.const_mul 2).add (hint_h.const_mul 2)) fun y => by
        have hadd : pdc j (ψ : R3 → ℂ) y = pdc j (g : R3 → ℂ) y + pdc j (h : R3 → ℂ) y := by
          have : (ψ : R3 → ℂ) = (g : R3 → ℂ) + (h : R3 → ℂ) := by
            ext z; change ψ z = g z + (ψ z - g z); ring
          rw [this]; unfold pdc
          rw [fderiv_add g.differentiableAt h.differentiableAt]; rfl
        rw [hadd]
        exact norm_add_sq_le (pdc j (g : R3 → ℂ) y) (pdc j (h : R3 → ℂ) y)
      simp only [Pi.add_apply] at hle
      rw [integral_add (hint_g.const_mul 2) (hint_h.const_mul 2), integral_const_mul, integral_const_mul] at hle
      exact hle
    linarith
  have hg_split : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 =
      (∫ ξ in S_lo, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) +
      (∫ ξ in S_hi, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
    have hunion : S_lo ∪ S_hi = univ := by
      ext ξ; simp [S_lo, S_hi, lt_or_ge]
    have hdisj : Disjoint S_lo S_hi :=
      disjoint_left.mpr fun ξ (h1 : ‖ξ‖ < R * N) (h2 : R * N ≤ ‖ξ‖) => not_lt.mpr h2 h1
    rw [← setIntegral_univ, ← hunion, setIntegral_union hdisj hS_hi_meas
      (integrable_norm_sq_mul_fourier_sq g).integrableOn
      (integrable_norm_sq_mul_fourier_sq g).integrableOn]
  have hlo_ge : c₀ ≤ ∫ ξ in S_lo, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 := by
    have htot := plancherel_kinetic_schwartz g
    have htot_ge : (1 / (4 * Real.pi ^ 2)) * ((7 / 16) * k₀) ≤
        ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 := by
      rw [htot]; exact mul_le_mul_of_nonneg_left hg_kin_ge (by positivity)
    have hη_small : 2 * η₁ ≤ (1 / (4 * Real.pi ^ 2)) * (k₀ / 16) := by
      have h1 : η₁ ≤ A ^ 2 / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hcalc : 2 * (A ^ 2 / 4) = k₀ / (128 * Real.pi ^ 2) := by
        dsimp only [A]; rw [div_pow, Real.sq_sqrt hk₀_pos.le]; ring
      have h2 : k₀ / (128 * Real.pi ^ 2) ≤ (1 / (4 * Real.pi ^ 2)) * (k₀ / 16) := by
        have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
        have hrhs : (1 / (4 * Real.pi ^ 2)) * (k₀ / 16) = k₀ / (64 * Real.pi ^ 2) := by ring
        rw [hrhs]
        exact div_le_div_of_nonneg_left hk₀_pos.le (by positivity) (by linarith)
      linarith
    have hcalc : (1 / (4 * Real.pi ^ 2)) * ((7 / 16) * k₀) -
        ((1 / (4 * Real.pi ^ 2)) * (k₀ / 16) + 2 * (1 / (4 * Real.pi ^ 2)) * (k₀ / 16)) =
        k₀ / (16 * Real.pi ^ 2) := by ring
    have hc₀_le : c₀ ≤ k₀ / (16 * Real.pi ^ 2) := by
      dsimp only [c₀]
      have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      exact div_le_div_of_nonneg_left hk₀_pos.le (by positivity) (by linarith)
    linarith
  have hlo_le : ∫ ξ in S_lo, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 ≤
      (R * N) ^ 2 * ∫ y : R3, χ y * ‖(ψ : R3 → ℂ) y‖ ^ 2 := by
    have h1 : ∫ ξ in S_lo, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 ≤
        (R * N) ^ 2 * ∫ ξ in S_lo, ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on (integrable_norm_sq_mul_fourier_sq g).integrableOn
      · have hint_F : Integrable (fun ξ : R3 => ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) volume := by
          simp_rw [← schwartzFourier_apply]
          exact schwartz_integrable_pow (schwartzFourier g) 2 (by norm_num)
        exact (hint_F.const_mul _).integrableOn
      · exact hS_lo_meas
      · intro ξ (hξ : ‖ξ‖ < R * N)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg ξ) hξ.le 2) (sq_nonneg _)
    have h2 : ∫ ξ in S_lo, ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 ≤
        ∫ ξ : R3, ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 := by
      have hint_F : Integrable (fun ξ : R3 => ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) volume := by
        simp_rw [← schwartzFourier_apply]
        exact schwartz_integrable_pow (schwartzFourier g) 2 (by norm_num)
      exact setIntegral_le_integral hint_F (Eventually.of_forall fun _ => sq_nonneg _)
    have h3 : ∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ 2 ≤ ∫ y : R3, χ y * ‖(ψ : R3 → ℂ) y‖ ^ 2 := by
      have hint_rhs : Integrable (fun y : R3 => χ y * ‖(ψ : R3 → ℂ) y‖ ^ 2) volume := by
        refine (schwartz_integrable_pow ψ 2 (by norm_num)).mono'
          (((contDiff_phi x r).continuous.mul (ψ.continuous.norm.pow 2)).aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (phi_nonneg x r y) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (phi_le_one x r y)
      apply integral_mono (schwartz_integrable_pow g 2 (by norm_num)) hint_rhs
      intro y
      change ‖(χ y : ℂ) * ψ y‖ ^ 2 ≤ χ y * ‖(ψ : R3 → ℂ) y‖ ^ 2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (phi_nonneg x r y), mul_pow]
      have hsq : χ y ^ 2 ≤ χ y := by
        have h0 : 0 ≤ χ y := phi_nonneg x r y
        have h1 : χ y ≤ 1 := phi_le_one x r y
        calc χ y ^ 2 = χ y * χ y := sq _
          _ ≤ χ y * 1 := mul_le_mul_of_nonneg_left h1 h0
          _ = χ y := mul_one _
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    rw [plancherel_schwartz g] at h2
    calc ∫ ξ in S_lo, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2
        ≤ (R * N) ^ 2 * ∫ ξ in S_lo, ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 := h1
      _ ≤ (R * N) ^ 2 * ∫ y : R3, ‖(g : R3 → ℂ) y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ (R * N) ^ 2 * ∫ y : R3, χ y * ‖(ψ : R3 → ℂ) y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hRN2_pos : 0 < R ^ 2 * N ^ 2 := by positivity
  rw [div_le_iff₀ hRN2_pos]
  have hRN_eq : (R * N) ^ 2 = R ^ 2 * N ^ 2 := by ring
  rw [hRN_eq] at hlo_le
  exact le_trans hlo_ge (by simpa only [mul_comm] using hlo_le)

/- ### Section 5: Exponential Growth Time Bound, Center Drift Bound, and Final Contradiction -/

lemma exp_growth_time_bound {a b K₀ N_a : ℝ} (hab : a < b) (hK₀ : 0 < K₀) (hNa : 0 < N_a)
    {N : ℝ → ℝ} (hN_cont : ContinuousOn N (Icc a b)) (hN_pos : ∀ t ∈ Icc a b, 0 < N t)
    (hexp : ∀ t ∈ Icc a b, N_a * Real.exp ((∫ τ in Icc a t, N τ ^ 2) / K₀ - 1) ≤ N t) :
    b - a ≤ K₀ * Real.exp 2 / (2 * N_a ^ 2) := by
  have hN2_cont : ContinuousOn (fun τ => N τ ^ 2) (Icc a b) := hN_cont.pow 2
  have hN2_int : IntegrableOn (fun τ => N τ ^ 2) (Icc a b) := hN2_cont.integrableOn_Icc
  let S : ℝ → ℝ := fun t => ∫ τ in a..t, N τ ^ 2
  have hS_eq : ∀ t ∈ Icc a b, S t = ∫ τ in Icc a t, N τ ^ 2 := fun t ht => by
    rw [show S t = ∫ τ in a..t, N τ ^ 2 from rfl,
      intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  have hS_a : S a = 0 := intervalIntegral.integral_same
  let G : ℝ → ℝ := fun t => -Real.exp (-(2 * S t / K₀))
  have hS_ii : IntervalIntegrable (fun τ => N τ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hN2_int
  have hS_cont : ContinuousOn S (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hS_ii (left_mem_uIcc (a := a) (b := b))
    simpa only [uIcc_of_le hab.le, S] using h
  have hG_cont : ContinuousOn G (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn (((continuousOn_const.mul hS_cont).div_const K₀).neg)).neg
  have hG_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt G ((2 / K₀) * Real.exp (-(2 * S t / K₀)) * N t ^ 2) t := by
    intro t ht
    have hS_d : HasDerivAt S (N t ^ 2) t := by
      have h1 : IntervalIntegrable (fun τ => N τ ^ 2) volume a b := hS_ii
      have hsm : StronglyMeasurableAtFilter (fun τ => N τ ^ 2) (𝓝 t) volume := by
        have h := hN2_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t
        rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)] at h
      exact intervalIntegral.integral_hasDerivAt_right
        (h1.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht)))
        hsm (hN2_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hlin : HasDerivAt (fun τ => -(2 * S τ / K₀)) (-(2 * N t ^ 2 / K₀)) t :=
      ((hS_d.const_mul 2).div_const K₀).neg
    have hexp_d : HasDerivAt (fun τ => Real.exp (-(2 * S τ / K₀)))
        (Real.exp (-(2 * S t / K₀)) * -(2 * N t ^ 2 / K₀)) t := hlin.exp
    have hneg_d := hexp_d.neg
    have heq : -(Real.exp (-(2 * S t / K₀)) * -(2 * N t ^ 2 / K₀)) =
        (2 / K₀) * Real.exp (-(2 * S t / K₀)) * N t ^ 2 := by ring
    rwa [heq] at hneg_d
  have hG_deriv_ge : ∀ t ∈ Ioo a b,
      2 * N_a ^ 2 / (K₀ * Real.exp 2) ≤ (2 / K₀) * Real.exp (-(2 * S t / K₀)) * N t ^ 2 := by
    intro t ht
    have h1 := hexp t (Ioo_subset_Icc_self ht)
    rw [← hS_eq t (Ioo_subset_Icc_self ht)] at h1
    have hsq : (N_a * Real.exp (S t / K₀ - 1)) ^ 2 ≤ N t ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hcalc : (N_a * Real.exp (S t / K₀ - 1)) ^ 2 = N_a ^ 2 * Real.exp (2 * S t / K₀ - 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 1; congr 1; push_cast; ring
    rw [hcalc] at hsq
    have hprod : (2 / K₀) * Real.exp (-(2 * S t / K₀)) * (N_a ^ 2 * Real.exp (2 * S t / K₀ - 2)) =
        2 * N_a ^ 2 / (K₀ * Real.exp 2) := by
      have he : Real.exp (-(2 * S t / K₀)) * Real.exp (2 * S t / K₀ - 2) = (Real.exp 2)⁻¹ := by
        rw [← Real.exp_add, show -(2 * S t / K₀) + (2 * S t / K₀ - 2) = -(2 : ℝ) by ring, Real.exp_neg]
      calc (2 / K₀) * Real.exp (-(2 * S t / K₀)) * (N_a ^ 2 * Real.exp (2 * S t / K₀ - 2))
          = (2 / K₀) * N_a ^ 2 * (Real.exp (-(2 * S t / K₀)) * Real.exp (2 * S t / K₀ - 2)) := by ring
        _ = (2 / K₀) * N_a ^ 2 * (Real.exp 2)⁻¹ := by rw [he]
        _ = 2 * N_a ^ 2 / (K₀ * Real.exp 2) := by field_simp
    have hle := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (2 / K₀) * Real.exp (-(2 * S t / K₀)))
    linarith
  -- MVT on G(t) - c * t
  let c : ℝ := 2 * N_a ^ 2 / (K₀ * Real.exp 2)
  have hH_mono : MonotoneOn (fun t => G t - c * t) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact hG_cont.sub (continuousOn_const.mul continuousOn_id)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hG_deriv t ht).sub ((hasDerivAt_id t).const_mul c)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hdd : HasDerivAt (fun τ => G τ - c * τ)
          ((2 / K₀) * Real.exp (-(2 * S t / K₀)) * N t ^ 2 - c * 1) t :=
        (hG_deriv t ht).sub ((hasDerivAt_id t).const_mul c)
      rw [hdd.deriv, mul_one]
      linarith [hG_deriv_ge t ht]
  have hle_ab := hH_mono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have hGa : G a = -1 := by simp [G, hS_a]
  have hGb : G b < 0 := by dsimp only [G]; linarith [Real.exp_pos (-(2 * S b / K₀))]
  have hc_ba : c * (b - a) ≤ 1 := by linarith
  have hc_pos : 0 < c := by positivity
  calc b - a ≤ 1 / c := (le_div_iff₀ hc_pos).mpr (by linarith)
    _ = K₀ * Real.exp 2 / (2 * N_a ^ 2) := by dsimp only [c]; field_simp

lemma exp_growth_center_drift {a b K₀ δ₁ R₁ R₂ : ℝ}
    (hab : a < b) (hK₀ : 0 < K₀) (hδ₁_pos : 0 < δ₁) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    {N : ℝ → ℝ} (hN_cont : ContinuousOn N (Icc a b)) (hN_pos : ∀ t ∈ Icc a b, 0 < N t)
    (hexp : ∀ t ∈ Icc a b, N a * Real.exp ((∫ τ in Icc a t, N τ ^ 2) / K₀ - 1) ≤ N t)
    {x₁ : ℝ → R3}
    (hstep_drift : ∀ t₀ t : ℝ, t₀ ∈ Icc a b → t ∈ Icc a b → |t - t₀| ≤ δ₁ / N t₀ ^ 2 →
      ‖x₁ t - x₁ t₀‖ ≤ 2 * R₁ / N t₀ + (R₁ + 2 * R₂) / N t) :
    ∀ t ∈ Icc a b, ‖x₁ t - x₁ a‖ ≤
      (Real.exp 1 * (6 * R₁ + 4 * R₂) / (1 - Real.exp (-(δ₁ / K₀))) +
        Real.exp 1 * (6 * R₁ + 4 * R₂)) / N a := by
  let q : ℝ := Real.exp (-(δ₁ / K₀))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [div_pos hδ₁_pos hK₀])
  let step_const : ℝ := 6 * R₁ + 4 * R₂
  have hstep_pos : 0 < step_const := by positivity
  let D_max : ℝ := Real.exp 1 * step_const / (1 - q) + Real.exp 1 * step_const
  have hNa_pos : 0 < N a := hN_pos a (left_mem_Icc.mpr hab.le)
  have hN2_cont : ContinuousOn (fun τ => N τ ^ 2) (Icc a b) := hN_cont.pow 2
  have hN2_int : IntegrableOn (fun τ => N τ ^ 2) (Icc a b) := hN2_cont.integrableOn_Icc
  have hN2_ii : IntervalIntegrable (fun τ => N τ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hN2_int
  let S : ℝ → ℝ := fun t => ∫ τ in a..t, N τ ^ 2
  have hS_eq : ∀ t ∈ Icc a b, S t = ∫ τ in Icc a t, N τ ^ 2 := fun t ht => by
    rw [show S t = ∫ τ in a..t, N τ ^ 2 from rfl,
      intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  have hS_sub : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ∫ τ in Icc u v, N τ ^ 2 = S v - S u := by
    intro u v hu hv huv
    have h1 : IntervalIntegrable (fun τ => N τ ^ 2) volume a u :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
        (hN2_int.mono_set (Icc_subset_Icc le_rfl hu.2))
    have h2 : IntervalIntegrable (fun τ => N τ ^ 2) volume u v :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
        (hN2_int.mono_set (Icc_subset_Icc hu.1 hv.2))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
    dsimp only [S]; linarith
  have hS_cont : ContinuousOn S (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hN2_ii (left_mem_uIcc (a := a) (b := b))
    simpa only [uIcc_of_le hab.le, S] using h
  have hS_a : S a = 0 := intervalIntegral.integral_same
  have hS_mono : MonotoneOn S (Icc a b) := by
    intro u hu v hv huv
    have h := hS_sub hu hv huv
    have hnn : 0 ≤ ∫ τ in Icc u v, N τ ^ 2 := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    linarith
  have hsub_drift : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u ≤ v → S v - S u ≤ δ₁ →
      ‖x₁ v - x₁ u‖ ≤ (Real.exp 1 * step_const / N a) * Real.exp (-(S u / K₀)) := by
    intro u v hu hv huv hS_le
    obtain ⟨t_m, htm_uv, htm_min⟩ := isCompact_Icc.exists_isMinOn ⟨u, le_rfl, huv⟩
      (hN_cont.mono (Icc_subset_Icc hu.1 hv.2))
    have htm_ab : t_m ∈ Icc a b := ⟨le_trans hu.1 htm_uv.1, le_trans htm_uv.2 hv.2⟩
    have hNtm_pos : 0 < N t_m := hN_pos t_m htm_ab
    have hlen : v - u ≤ δ₁ / N t_m ^ 2 := by
      have h1 : (v - u) * N t_m ^ 2 ≤ ∫ τ in Icc u v, N τ ^ 2 := by
        have hconst : ∫ _ in Icc u v, N t_m ^ 2 = (v - u) * N t_m ^ 2 := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
            smul_eq_mul]
        rw [← hconst]
        exact setIntegral_mono_on (integrableOn_const (by simp))
          (hN2_int.mono_set (Icc_subset_Icc hu.1 hv.2)) measurableSet_Icc
          fun τ hτ => pow_le_pow_left₀ hNtm_pos.le (htm_min hτ) 2
      rw [hS_sub hu hv huv] at h1
      exact (le_div_iff₀ (sq_pos_of_pos hNtm_pos)).mpr (by linarith)
    have hdu : |u - t_m| ≤ δ₁ / N t_m ^ 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr htm_uv.1)]; linarith [htm_uv.2]
    have hdv : |v - t_m| ≤ δ₁ / N t_m ^ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr htm_uv.2)]; linarith [htm_uv.1]
    have hd1 := hstep_drift t_m u htm_ab hu hdu
    have hd2 := hstep_drift t_m v htm_ab hv hdv
    have hNu_ge : N t_m ≤ N u := htm_min (left_mem_Icc.mpr huv)
    have hNv_ge : N t_m ≤ N v := htm_min (right_mem_Icc.mpr huv)
    have htri : ‖x₁ v - x₁ u‖ ≤ ‖x₁ v - x₁ t_m‖ + ‖x₁ u - x₁ t_m‖ := by
      have := norm_add_le (x₁ v - x₁ t_m) (x₁ t_m - x₁ u)
      rw [sub_add_sub_cancel, norm_sub_rev (x₁ t_m) (x₁ u)] at this
      exact this
    have hbound1 : ‖x₁ v - x₁ u‖ ≤ step_const / N t_m := by
      have h1 : (R₁ + 2 * R₂) / N u ≤ (R₁ + 2 * R₂) / N t_m :=
        div_le_div_of_nonneg_left (by positivity) hNtm_pos hNu_ge
      have h2 : (R₁ + 2 * R₂) / N v ≤ (R₁ + 2 * R₂) / N t_m :=
        div_le_div_of_nonneg_left (by positivity) hNtm_pos hNv_ge
      have hsum : (2 * R₁ / N t_m + (R₁ + 2 * R₂) / N t_m) + (2 * R₁ / N t_m + (R₁ + 2 * R₂) / N t_m) =
          step_const / N t_m := by dsimp only [step_const]; ring
      linarith
    have hNtm_exp : N a * Real.exp (S u / K₀ - 1) ≤ N t_m := by
      have hSu_le : S u ≤ S t_m := hS_mono hu htm_ab htm_uv.1
      have h1 := hexp t_m htm_ab
      rw [← hS_eq t_m htm_ab] at h1
      exact le_trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [div_le_div_of_nonneg_right hSu_le hK₀.le])) hNa_pos.le) h1
    have hinv : step_const / N t_m ≤ step_const / (N a * Real.exp (S u / K₀ - 1)) :=
      div_le_div_of_nonneg_left hstep_pos.le (by positivity) hNtm_exp
    have hcalc : step_const / (N a * Real.exp (S u / K₀ - 1)) =
        (Real.exp 1 * step_const / N a) * Real.exp (-(S u / K₀)) := by
      rw [Real.exp_sub, div_eq_mul_inv (Real.exp (S u / K₀)), Real.exp_neg]
      have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have he2 : Real.exp (S u / K₀) ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    linarith
  intro t ht
  have hSt_nn : 0 ≤ S t := by rw [← hS_a]; exact hS_mono (left_mem_Icc.mpr hab.le) ht ht.1
  let m : ℕ := Nat.floor (S t / δ₁)
  have hSt_lt : S t < ((m : ℝ) + 1) * δ₁ := (div_lt_iff₀ hδ₁_pos).mp (Nat.lt_floor_add_one _)
  have hgrid : ∀ k : ℕ, k ≤ m → ∃ τ ∈ Icc a t, S τ = (k : ℝ) * δ₁ := by
    intro k hk
    have hm_le : (m : ℝ) * δ₁ ≤ S t := (le_div_iff₀ hδ₁_pos).mp (Nat.floor_le (div_nonneg hSt_nn hδ₁_pos.le))
    have hk_le : (k : ℝ) * δ₁ ≤ S t := by
      have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
      nlinarith
    have hmem : (k : ℝ) * δ₁ ∈ Icc (S a) (S t) := ⟨by rw [hS_a]; positivity, hk_le⟩
    exact intermediate_value_Icc ht.1 (hS_cont.mono (Icc_subset_Icc le_rfl ht.2)) hmem
  let tk : ℕ → ℝ := fun k => if h : k ≤ m then (if k = 0 then a else (hgrid k h).choose) else t
  have htk_at : ∀ k ≤ m, tk k ∈ Icc a t ∧ S (tk k) = (k : ℝ) * δ₁ := by
    intro k hk
    simp only [tk, dif_pos hk]
    by_cases hk0 : k = 0
    · subst hk0; simp [ht.1, hS_a]
    · simp only [if_neg hk0]; exact (hgrid k hk).choose_spec
  have htk_sum : ∀ k ≤ m, ‖x₁ (tk k) - x₁ a‖ ≤
      (Real.exp 1 * step_const / N a) * ∑ i ∈ Finset.range k, q ^ i := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : tk 0 = a := by simp [tk]
      rw [h0, sub_self, norm_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
    | succ j ih =>
      intro hjm
      have hjm' : j ≤ m := Nat.le_of_succ_le hjm
      have hj_spec := htk_at j hjm'
      have hj1_spec := htk_at (j + 1) hjm
      have hle_j : tk j ≤ tk (j + 1) := by
        by_contra hgt; push Not at hgt
        have h1 := hS_mono (Icc_subset_Icc le_rfl ht.2 hj1_spec.1) (Icc_subset_Icc le_rfl ht.2 hj_spec.1) hgt.le
        rw [hj_spec.2, hj1_spec.2] at h1
        have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
        rw [hcast] at h1; linarith
      have hstep := hsub_drift (tk j) (tk (j + 1)) (Icc_subset_Icc le_rfl ht.2 hj_spec.1)
        (Icc_subset_Icc le_rfl ht.2 hj1_spec.1) hle_j (by
          rw [hj_spec.2, hj1_spec.2]; push_cast; linarith)
      have hq_eq : Real.exp (-(S (tk j) / K₀)) = q ^ j := by
        rw [hj_spec.2]
        dsimp only [q]
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [hq_eq] at hstep
      have htri : ‖x₁ (tk (j + 1)) - x₁ a‖ ≤ ‖x₁ (tk (j + 1)) - x₁ (tk j)‖ + ‖x₁ (tk j) - x₁ a‖ := by
        have := norm_add_le (x₁ (tk (j + 1)) - x₁ (tk j)) (x₁ (tk j) - x₁ a)
        rwa [sub_add_sub_cancel] at this
      have hih := ih hjm'
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have hm_spec := htk_at m le_rfl
  have hlast := hsub_drift (tk m) t (Icc_subset_Icc le_rfl ht.2 hm_spec.1) ht hm_spec.1.2 (by
    rw [hm_spec.2]; linarith)
  have hexp_le1 : Real.exp (-(S (tk m) / K₀)) ≤ 1 := by
    rw [Real.exp_le_one_iff, hm_spec.2]; linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg m) hδ₁_pos.le) hK₀.le]
  have hlast' : ‖x₁ t - x₁ (tk m)‖ ≤ Real.exp 1 * step_const / N a :=
    le_trans hlast (mul_le_of_le_one_right (by positivity) hexp_le1)
  have hgeom : ∑ i ∈ Finset.range m, q ^ i ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq_lt1.ne]
    have h1 : 1 - q ^ m ≤ 1 := by linarith [pow_nonneg hq_pos.le m]
    have h2 : 0 < 1 - q := by linarith
    have hq1_ne : q - 1 ≠ 0 := by linarith
    have hq2_ne : 1 - q ≠ 0 := by linarith
    have heq_div : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
      rw [div_eq_div_iff hq1_ne hq2_ne]; ring
    rw [heq_div]
    exact div_le_div_of_nonneg_right h1 h2.le
  have hsum_le := htk_sum m le_rfl
  have htri : ‖x₁ t - x₁ a‖ ≤ ‖x₁ t - x₁ (tk m)‖ + ‖x₁ (tk m) - x₁ a‖ := by
    have := norm_add_le (x₁ t - x₁ (tk m)) (x₁ (tk m) - x₁ a)
    rwa [sub_add_sub_cancel] at this
  have hD_eq : (Real.exp 1 * step_const / N a) * (1 / (1 - q)) + Real.exp 1 * step_const / N a =
      D_max / N a := by
    dsimp only [D_max]
    have h1q : 1 - q ≠ 0 := by linarith
    field_simp
  have hmul_g := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ Real.exp 1 * step_const / N a)
  calc ‖x₁ t - x₁ a‖
      ≤ ‖x₁ t - x₁ (tk m)‖ + ‖x₁ (tk m) - x₁ a‖ := htri
    _ ≤ Real.exp 1 * step_const / N a + (Real.exp 1 * step_const / N a) * ∑ i ∈ Finset.range m, q ^ i :=
        add_le_add hlast' hsum_le
    _ ≤ Real.exp 1 * step_const / N a + (Real.exp 1 * step_const / N a) * (1 / (1 - q)) :=
        add_le_add le_rfl hmul_g
    _ = D_max / N a := by rw [add_comm, hD_eq]

lemma energy_ball_intersect {l E : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (htl : t ∈ Icc (-l) l) (hE_lo : (4 / 5) * E ≤ NLSCritical.energy (s.u t))
    {xa xb : R3} {ra rb ηa ηb : ℝ} (hηa : ηa ≤ E / 10) (hηb : ηb ≤ E / 10)
    (hta : ∫ y in {y | ra ≤ ‖y - xa‖},
      ((1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) y‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ ηa)
    (htb : ∫ y in {y | rb ≤ ‖y - xb‖},
      ((1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) y‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ ηb)
    (hE : 0 < E) : ‖xa - xb‖ ≤ ra + rb := by
  by_contra hgt; push Not at hgt
  obtain ⟨ψ, hψ⟩ := s.schwartz t htl
  let ed : R3 → ℝ := fun y => (1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) y‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6
  have hed_nn : ∀ y : R3, 0 ≤ ed y := fun y => by dsimp only [ed]; positivity
  have hed_int : Integrable ed volume := by
    have h1 : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (s.u t) y‖ ^ 2) volume := fun j => by
      have : (fun y : R3 => ‖pdc j (s.u t) y‖ ^ 2) = fun y => ‖(schwartzPdc j ψ : R3 → ℂ) y‖ ^ 2 := by
        ext y; rw [hψ]; rfl
      rw [this]; exact schwartz_integrable_pow (schwartzPdc j ψ) 2 (by norm_num)
    have h2 : Integrable (fun y : R3 => ‖s.u t y‖ ^ 6) volume := by
      rw [hψ]; exact schwartz_integrable_pow ψ 6 (by norm_num)
    exact ((integrable_finset_sum Finset.univ (fun j _ => h1 j)).const_mul _).add (h2.const_mul _)
  let Sa : Set R3 := {y | ra ≤ ‖y - xa‖}
  let Sb : Set R3 := {y | rb ≤ ‖y - xb‖}
  have hSa_m : MeasurableSet Sa := measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hSb_m : MeasurableSet Sb := measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hcov : univ ⊆ Sa ∪ Sb := by
    intro y _
    by_cases hya : ra ≤ ‖y - xa‖
    · exact Or.inl hya
    · push Not at hya; right
      have htri : ‖xa - xb‖ ≤ ‖xa - y‖ + ‖y - xb‖ := by
        have := norm_add_le (xa - y) (y - xb)
        rwa [sub_add_sub_cancel] at this
      rw [norm_sub_rev xa y] at htri
      change rb ≤ ‖y - xb‖
      linarith
  have hE_le : NLSCritical.energy (s.u t) ≤ (∫ y in Sa, ed y) + (∫ y in Sb, ed y) := by
    have h1 : NLSCritical.energy (s.u t) = ∫ y in (univ : Set R3), ed y := by
      rw [setIntegral_univ]; rfl
    rw [h1]
    have h2 : ∫ y in (univ : Set R3), ed y ≤ ∫ y in Sa ∪ Sb, ed y :=
      setIntegral_mono_set hed_int.integrableOn (Eventually.of_forall hed_nn) (Eventually.of_forall hcov)
    have h3 : ∫ y in Sa ∪ Sb, ed y ≤ (∫ y in Sa, ed y) + (∫ y in Sb, ed y) := by
      have hdisj : Disjoint Sa (Sb \ Sa) := disjoint_sdiff_self_right
      have hun : Sa ∪ Sb = Sa ∪ (Sb \ Sa) := by ext y; simp
      rw [hun, setIntegral_union hdisj (hSb_m.diff hSa_m) hed_int.integrableOn hed_int.integrableOn]
      have hsub : ∫ y in Sb \ Sa, ed y ≤ ∫ y in Sb, ed y :=
        setIntegral_mono_set hed_int.integrableOn (Eventually.of_forall hed_nn)
          (Eventually.of_forall diff_subset)
      linarith
    linarith
  linarith

lemma localMass_lip_global {l C_bump E_hi : ℝ} (hl : 0 < l) (hC_pos : 0 < C_bump) (hE_hi : 0 < E_hi)
    (hC_bd : ∀ x₀ : R3, ∀ r : ℝ, 0 < r → ∀ j : Fin 3, ∀ y : R3, ‖pd j (phi x₀ r) y‖ ≤ C_bump / r)
    (s : NLSCritical.LocalSchwartzSolution l)
    (hE_all : ∀ t ∈ Icc (-l) l, NLSCritical.energy (s.u t) ≤ E_hi)
    (x₀ : R3) {r u v : ℝ} (hr : 0 < r) (hu : -l ≤ u) (huv : u ≤ v) (hv : v ≤ l) :
    |localMass s x₀ r v - localMass s x₀ r u| ≤
      24 * C_bump * (6 * E_hi) ^ (1 / 6 : ℝ) * Real.sqrt (2 * E_hi) * (v - u) := by
  apply localMass_lip hl s x₀ hr (by positivity) hu huv hv
  intro t ht
  have htl : t ∈ Icc (-l) l := ⟨le_trans hu ht.1.le, le_trans ht.2.le hv⟩
  have hbd := localMassDeriv_bound s hC_pos hC_bd x₀ hr htl MeasurableSet.univ (fun _ _ => mem_univ _)
  obtain ⟨ψ, hψ⟩ := s.schwartz t htl
  have hE_t := hE_all t htl
  have hkin_int : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (s.u t) y‖ ^ 2) volume := fun j => by
    have : (fun y : R3 => ‖pdc j (s.u t) y‖ ^ 2) = fun y => ‖(schwartzPdc j ψ : R3 → ℂ) y‖ ^ 2 := by
      ext y; rw [hψ]; rfl
    rw [this]; exact schwartz_integrable_pow (schwartzPdc j ψ) 2 (by norm_num)
  have hpot_int : Integrable (fun y : R3 => ‖s.u t y‖ ^ 6) volume := by
    rw [hψ]; exact schwartz_integrable_pow ψ 6 (by norm_num)
  have hE_eq : NLSCritical.energy (s.u t) =
      (1 / 2) * (∑ j : Fin 3, ∫ y : R3, ‖pdc j (s.u t) y‖ ^ 2) + (1 / 6) * ∫ y : R3, ‖s.u t y‖ ^ 6 := by
    unfold NLSCritical.energy
    change ∫ y : R3, ((1 / 2) * ∑ j : Fin 3, ‖pdc j (s.u t) y‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6 = _
    rw [integral_add ((integrable_finset_sum Finset.univ (fun j _ => hkin_int j)).const_mul _)
      (hpot_int.const_mul _), integral_const_mul, integral_const_mul,
      integral_finset_sum Finset.univ (fun j _ => hkin_int j)]
  have hkin_nn : 0 ≤ ∑ j : Fin 3, ∫ y : R3, ‖pdc j (s.u t) y‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _
  have hpot_nn : 0 ≤ ∫ y : R3, ‖s.u t y‖ ^ 6 := integral_nonneg fun _ => by positivity
  have h6_le : ∫ y in (univ : Set R3), ‖s.u t y‖ ^ 6 ≤ 6 * E_hi := by
    rw [setIntegral_univ]; linarith
  have h2_le : ∑ j : Fin 3, ∫ y in (univ : Set R3), ‖pdc j (s.u t) y‖ ^ 2 ≤ 2 * E_hi := by
    simp_rw [setIntegral_univ]; linarith
  have hp1 : (∫ y in (univ : Set R3), ‖s.u t y‖ ^ 6) ^ (1 / 6 : ℝ) ≤ (6 * E_hi) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (by rw [setIntegral_univ]; exact hpot_nn) h6_le (by norm_num)
  have hp2 : Real.sqrt (∑ j : Fin 3, ∫ y in (univ : Set R3), ‖pdc j (s.u t) y‖ ^ 2) ≤ Real.sqrt (2 * E_hi) :=
    Real.sqrt_le_sqrt h2_le
  calc |localMassDeriv s x₀ r t|
      ≤ 24 * C_bump * (∫ y in (univ : Set R3), ‖s.u t y‖ ^ 6) ^ (1 / 6 : ℝ) *
          Real.sqrt (∑ j : Fin 3, ∫ y in (univ : Set R3), ‖pdc j (s.u t) y‖ ^ 2) := hbd
    _ ≤ 24 * C_bump * (6 * E_hi) ^ (1 / 6 : ℝ) * Real.sqrt (2 * E_hi) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by positivity)) hp2 (Real.sqrt_nonneg _) (by positivity)

lemma localMass_step_drift {l E c₀ M_glob δ₁ R₁ R₂ η₂ : ℝ}
    (hE : 0 < E) (hc₀_pos : 0 < c₀) (hM_glob_pos : 0 < M_glob) (hR₁ : 1 ≤ R₁)
    (hδ₁_eq : δ₁ = c₀ / (4 * M_glob))
    (hη₂_pos : 0 < η₂) (hη₂_le : 6 * η₂ ≤ (c₀ / (32 * R₁ ^ 2)) ^ 3)
    (s : NLSCritical.LocalSchwartzSolution l)
    {t₀ t : ℝ} (ht₀_l : t₀ ∈ Icc (-l) l) (ht_l : t ∈ Icc (-l) l)
    {Nt₀ Nt : ℝ} (hNt₀ : 0 < Nt₀) (hNt : 0 < Nt)
    (hdt : |t - t₀| ≤ δ₁ / Nt₀ ^ 2)
    (hmass_lip : ∀ x₀ : R3, ∀ r > 0, ∀ u v : ℝ, -l ≤ u → u ≤ v → v ≤ l →
      |localMass s x₀ r v - localMass s x₀ r u| ≤ M_glob * (v - u))
    {x₁t₀ x₂ : R3}
    (hlow0 : c₀ / Nt₀ ^ 2 ≤ localMass s x₁t₀ (R₁ / Nt₀) t₀)
    (hx₂_phys : ∫ y in {y : R3 | R₂ / Nt ≤ ‖y - x₂‖},
      ((1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) y‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η₂) :
    ‖x₂ - x₁t₀‖ ≤ 2 * R₁ / Nt₀ + R₂ / Nt := by
  by_contra hgt; push Not at hgt
  have hdiff_m : |localMass s x₁t₀ (R₁ / Nt₀) t - localMass s x₁t₀ (R₁ / Nt₀) t₀| ≤
      c₀ / (4 * Nt₀ ^ 2) := by
    have hlip : |localMass s x₁t₀ (R₁ / Nt₀) t - localMass s x₁t₀ (R₁ / Nt₀) t₀| ≤
        M_glob * |t - t₀| := by
      rcases le_total t₀ t with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hmass_lip x₁t₀ (R₁ / Nt₀) (by positivity) t₀ t ht₀_l.1 hle ht_l.2
      · rw [abs_sub_comm (localMass s x₁t₀ (R₁ / Nt₀) t), abs_sub_comm t t₀,
          abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hmass_lip x₁t₀ (R₁ / Nt₀) (by positivity) t t₀ ht_l.1 hle ht₀_l.2
    calc |localMass s x₁t₀ (R₁ / Nt₀) t - localMass s x₁t₀ (R₁ / Nt₀) t₀|
        ≤ M_glob * |t - t₀| := hlip
      _ ≤ M_glob * (δ₁ / Nt₀ ^ 2) := mul_le_mul_of_nonneg_left hdt hM_glob_pos.le
      _ = c₀ / (4 * Nt₀ ^ 2) := by rw [hδ₁_eq]; field_simp
  have hm_t_ge : (3 / 4) * (c₀ / Nt₀ ^ 2) ≤ localMass s x₁t₀ (R₁ / Nt₀) t := by
    have hq : c₀ / (4 * Nt₀ ^ 2) = (1 / 4) * (c₀ / Nt₀ ^ 2) := by ring
    have := (abs_le.mp hdiff_m).1; linarith
  obtain ⟨ψt, hψt⟩ := s.schwartz t ht_l
  let B0 : Set R3 := {y : R3 | ‖y - x₁t₀‖ ≤ 2 * R₁ / Nt₀}
  have hB0_m : MeasurableSet B0 :=
    measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const
  have hB0_sub : B0 ⊆ {y : R3 | R₂ / Nt ≤ ‖y - x₂‖} := by
    intro y hy
    have htri : ‖x₂ - x₁t₀‖ ≤ ‖x₂ - y‖ + ‖y - x₁t₀‖ := by
      have := norm_add_le (x₂ - y) (y - x₁t₀); rwa [sub_add_sub_cancel] at this
    rw [norm_sub_rev x₂ y] at htri
    have hy' : ‖y - x₁t₀‖ ≤ 2 * R₁ / Nt₀ := hy
    change R₂ / Nt ≤ ‖y - x₂‖
    linarith
  have hm_le_B0 : localMass s x₁t₀ (R₁ / Nt₀) t ≤ ∫ y in B0, ‖s.u t y‖ ^ 2 := by
    unfold localMass
    have hu2 : Integrable (fun y : R3 => ‖s.u t y‖ ^ 2) volume := by
      rw [hψt]; exact schwartz_integrable_pow ψt 2 (by norm_num)
    have h1 : ∫ y : R3, phi x₁t₀ (R₁ / Nt₀) y * ‖s.u t y‖ ^ 2 =
        ∫ y in B0, phi x₁t₀ (R₁ / Nt₀) y * ‖s.u t y‖ ^ 2 := by
      rw [← integral_indicator hB0_m]
      congr 1; ext y
      by_cases hy : y ∈ B0
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        have hge' : 2 * (R₁ / Nt₀) ≤ ‖y - x₁t₀‖ := by
          have hnot : ¬ ‖y - x₁t₀‖ ≤ 2 * R₁ / Nt₀ := hy
          have heq2 : 2 * (R₁ / Nt₀) = 2 * R₁ / Nt₀ := by ring
          linarith
        rw [phi_eq_zero_of_le_norm (by positivity) hge', zero_mul]
    rw [h1]
    have hphi_int : IntegrableOn (fun y : R3 => phi x₁t₀ (R₁ / Nt₀) y * ‖s.u t y‖ ^ 2) B0 volume := by
      refine hu2.integrableOn.mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact ((contDiff_phi x₁t₀ (R₁ / Nt₀)).continuous.mul
          (by rw [hψt]; exact ψt.continuous.norm.pow 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (phi_nonneg _ _ _) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (phi_le_one _ _ _)
    exact setIntegral_mono_on hphi_int hu2.integrableOn hB0_m fun y _ =>
      mul_le_of_le_one_left (sq_nonneg _) (phi_le_one _ _ _)
  have hu6_int : Integrable (fun y : R3 => ‖s.u t y‖ ^ 6) volume := by
    rw [hψt]; exact schwartz_integrable_pow ψt 6 (by norm_num)
  have h6_B0 : ∫ y in B0, ‖s.u t y‖ ^ 6 ≤ 6 * η₂ := by
    have h1 : ∫ y in B0, ‖s.u t y‖ ^ 6 ≤ ∫ y in {y : R3 | R₂ / Nt ≤ ‖y - x₂‖}, ‖s.u t y‖ ^ 6 :=
      setIntegral_mono_set hu6_int.integrableOn (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall hB0_sub)
    have h2 : ∫ y in {y : R3 | R₂ / Nt ≤ ‖y - x₂‖}, (1 / 6 : ℝ) * ‖s.u t y‖ ^ 6 ≤ η₂ := by
      have hkin : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (s.u t) y‖ ^ 2) volume := fun j => by
        have : (fun y : R3 => ‖pdc j (s.u t) y‖ ^ 2) = fun y => ‖(schwartzPdc j ψt : R3 → ℂ) y‖ ^ 2 := by
          ext y; rw [hψt]; rfl
        rw [this]; exact schwartz_integrable_pow (schwartzPdc j ψt) 2 (by norm_num)
      have hS2_m : MeasurableSet {y : R3 | R₂ / Nt ≤ ‖y - x₂‖} :=
        measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
      exact le_trans (setIntegral_mono_on (hu6_int.const_mul (1 / 6)).integrableOn
        (((integrable_finset_sum Finset.univ (fun j _ => hkin j)).const_mul _).add
          (hu6_int.const_mul _)).integrableOn hS2_m fun _ _ => le_add_of_nonneg_left (by positivity)) hx₂_phys
    rw [integral_const_mul] at h2; linarith
  have hu2_B0 := integral_sq_le_ball_pow6 (f := s.u t) (x₀ := x₁t₀) (ρ := 2 * R₁ / Nt₀)
    (by positivity) hB0_m Subset.rfl
    (by rw [hψt]; exact (schwartz_integrable_pow ψt 2 (by norm_num)).integrableOn)
    hu6_int.integrableOn
  have hrp : (∫ y in B0, ‖s.u t y‖ ^ 6) ^ (1 / 3 : ℝ) ≤ c₀ / (32 * R₁ ^ 2) := by
    calc (∫ y in B0, ‖s.u t y‖ ^ 6) ^ (1 / 3 : ℝ)
        ≤ (6 * η₂) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (setIntegral_nonneg hB0_m fun _ _ => by positivity) h6_B0 (by norm_num)
      _ ≤ ((c₀ / (32 * R₁ ^ 2)) ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hη₂_le (by norm_num)
      _ = c₀ / (32 * R₁ ^ 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hm_t_le : localMass s x₁t₀ (R₁ / Nt₀) t ≤ (1 / 2) * (c₀ / Nt₀ ^ 2) := by
    have hcalc : 4 * (2 * R₁ / Nt₀) ^ 2 * (c₀ / (32 * R₁ ^ 2)) = (1 / 2) * (c₀ / Nt₀ ^ 2) := by
      field_simp; ring
    calc localMass s x₁t₀ (R₁ / Nt₀) t
        ≤ ∫ y in B0, ‖s.u t y‖ ^ 2 := hm_le_B0
      _ ≤ 4 * (2 * R₁ / Nt₀) ^ 2 * (∫ y in B0, ‖s.u t y‖ ^ 6) ^ (1 / 3 : ℝ) := hu2_B0
      _ ≤ 4 * (2 * R₁ / Nt₀) ^ 2 * (c₀ / (32 * R₁ ^ 2)) := mul_le_mul_of_nonneg_left hrp (by positivity)
      _ = (1 / 2) * (c₀ / Nt₀ ^ 2) := hcalc
  have hc0N_pos : 0 < c₀ / Nt₀ ^ 2 := by positivity
  linarith

lemma localMass_upper_at_end {l c₀ r_fac η₄ R₄ E_hi Na Nb B_big : ℝ}
    (hc₀_pos : 0 < c₀) (hr_fac_pos : 0 < r_fac) (hη₄_pos : 0 < η₄) (hR₄ : 1 ≤ R₄)
    (hE_hi_pos : 0 < E_hi) (hNa_pos : 0 < Na) (hNb_pos : 0 < Nb) (hB_big_pos : 0 < B_big)
    (hη₄_le : 6 * η₄ ≤ (c₀ / (64 * r_fac ^ 2)) ^ 3)
    (hNb_ge : Na * B_big ≤ Nb)
    (hB_sq : 32 * R₄ ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ) / c₀ ≤ B_big ^ 2)
    (s : NLSCritical.LocalSchwartzSolution l) {b : ℝ} (hb_l : b ∈ Icc (-l) l)
    (hEb : NLSCritical.energy (s.u b) ≤ E_hi) (x₁a x₄ : R3)
    (hx₄_phys : ∫ y in {y : R3 | R₄ / Nb ≤ ‖y - x₄‖},
      ((1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u b) y‖ ^ 2) + (1 / 6) * ‖s.u b y‖ ^ 6) ≤ η₄) :
    localMass s x₁a (r_fac / Na) b ≤ c₀ / (2 * Na ^ 2) := by
  let r : ℝ := r_fac / Na
  have hr_pos : 0 < r := by positivity
  obtain ⟨ψb, hψb⟩ := s.schwartz b hb_l
  let B_r : Set R3 := {y : R3 | ‖y - x₁a‖ ≤ 2 * r}
  let B_in : Set R3 := {y : R3 | ‖y - x₄‖ ≤ R₄ / Nb}
  let S_out4 : Set R3 := {y : R3 | R₄ / Nb ≤ ‖y - x₄‖}
  have hBr_m : MeasurableSet B_r := measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const
  have hBin_m : MeasurableSet B_in := measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const
  have hSout4_m : MeasurableSet S_out4 := measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hu2_int : Integrable (fun y : R3 => ‖s.u b y‖ ^ 2) volume := by
    rw [hψb]; exact schwartz_integrable_pow ψb 2 (by norm_num)
  have hu6_int : Integrable (fun y : R3 => ‖s.u b y‖ ^ 6) volume := by
    rw [hψb]; exact schwartz_integrable_pow ψb 6 (by norm_num)
  have hm_le_Br : localMass s x₁a r b ≤ ∫ y in B_r, ‖s.u b y‖ ^ 2 := by
    unfold localMass
    have h1 : ∫ y : R3, phi x₁a r y * ‖s.u b y‖ ^ 2 = ∫ y in B_r, phi x₁a r y * ‖s.u b y‖ ^ 2 := by
      rw [← integral_indicator hBr_m]; congr 1; ext y
      by_cases hy : y ∈ B_r
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        have hge' : 2 * r ≤ ‖y - x₁a‖ := by have : ¬ ‖y - x₁a‖ ≤ 2 * r := hy; linarith
        rw [phi_eq_zero_of_le_norm hr_pos hge', zero_mul]
    rw [h1]
    have hphi_int : IntegrableOn (fun y : R3 => phi x₁a r y * ‖s.u b y‖ ^ 2) B_r volume := by
      refine hu2_int.integrableOn.mono' ((contDiff_phi _ _).continuous.mul
        (by rw [hψb]; exact ψb.continuous.norm.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (phi_nonneg _ _ _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (phi_le_one _ _ _)
    exact setIntegral_mono_on hphi_int hu2_int.integrableOn hBr_m fun _ _ =>
      mul_le_of_le_one_left (sq_nonneg _) (phi_le_one _ _ _)
  have hBr_split : ∫ y in B_r, ‖s.u b y‖ ^ 2 ≤
      (∫ y in B_r ∩ S_out4, ‖s.u b y‖ ^ 2) + (∫ y in B_in, ‖s.u b y‖ ^ 2) := by
    have hcov : B_r ⊆ (B_r ∩ S_out4) ∪ B_in := by
      intro y hy
      by_cases h4 : R₄ / Nb ≤ ‖y - x₄‖
      · exact Or.inl ⟨hy, h4⟩
      · push Not at h4; exact Or.inr h4.le
    have h1 : ∫ y in B_r, ‖s.u b y‖ ^ 2 ≤ ∫ y in (B_r ∩ S_out4) ∪ B_in, ‖s.u b y‖ ^ 2 :=
      setIntegral_mono_set hu2_int.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall hcov)
    have hun : (B_r ∩ S_out4) ∪ B_in = (B_r ∩ S_out4) ∪ (B_in \ (B_r ∩ S_out4)) := by
      ext y; simp
    rw [hun, setIntegral_union disjoint_sdiff_self_right (hBin_m.diff (hBr_m.inter hSout4_m))
      hu2_int.integrableOn hu2_int.integrableOn] at h1
    have h2 : ∫ y in B_in \ (B_r ∩ S_out4), ‖s.u b y‖ ^ 2 ≤ ∫ y in B_in, ‖s.u b y‖ ^ 2 :=
      setIntegral_mono_set hu2_int.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall diff_subset)
    linarith
  have hpart1 : ∫ y in B_r ∩ S_out4, ‖s.u b y‖ ^ 2 ≤ c₀ / (4 * Na ^ 2) := by
    have hL2 := integral_sq_le_ball_pow6 (f := s.u b) (x₀ := x₁a) (ρ := 2 * r) (by positivity)
      (hBr_m.inter hSout4_m) inter_subset_left hu2_int.integrableOn hu6_int.integrableOn
    have h6_out4 : ∫ y in B_r ∩ S_out4, ‖s.u b y‖ ^ 6 ≤ 6 * η₄ := by
      have h1 : ∫ y in B_r ∩ S_out4, ‖s.u b y‖ ^ 6 ≤ ∫ y in S_out4, ‖s.u b y‖ ^ 6 :=
        setIntegral_mono_set hu6_int.integrableOn (Eventually.of_forall fun _ => by positivity)
          (Eventually.of_forall inter_subset_right)
      have hkin : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (s.u b) y‖ ^ 2) volume := fun j => by
        have : (fun y : R3 => ‖pdc j (s.u b) y‖ ^ 2) = fun y => ‖(schwartzPdc j ψb : R3 → ℂ) y‖ ^ 2 := by
          ext y; rw [hψb]; rfl
        rw [this]; exact schwartz_integrable_pow (schwartzPdc j ψb) 2 (by norm_num)
      have h2 : ∫ y in S_out4, (1 / 6 : ℝ) * ‖s.u b y‖ ^ 6 ≤ η₄ :=
        le_trans (setIntegral_mono_on (hu6_int.const_mul (1 / 6)).integrableOn
          (((integrable_finset_sum Finset.univ (fun j _ => hkin j)).const_mul _).add
            (hu6_int.const_mul _)).integrableOn hSout4_m fun _ _ => le_add_of_nonneg_left (by positivity)) hx₄_phys
      rw [integral_const_mul] at h2; linarith
    have hrp : (∫ y in B_r ∩ S_out4, ‖s.u b y‖ ^ 6) ^ (1 / 3 : ℝ) ≤ c₀ / (64 * r_fac ^ 2) := by
      calc (∫ y in B_r ∩ S_out4, ‖s.u b y‖ ^ 6) ^ (1 / 3 : ℝ)
          ≤ (6 * η₄) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow
              (setIntegral_nonneg (hBr_m.inter hSout4_m) fun _ _ => by positivity) h6_out4 (by norm_num)
        _ ≤ ((c₀ / (64 * r_fac ^ 2)) ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hη₄_le (by norm_num)
        _ = c₀ / (64 * r_fac ^ 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hcalc : 4 * (2 * r) ^ 2 * (c₀ / (64 * r_fac ^ 2)) = c₀ / (4 * Na ^ 2) := by
      dsimp only [r]; field_simp; ring
    calc ∫ y in B_r ∩ S_out4, ‖s.u b y‖ ^ 2
        ≤ 4 * (2 * r) ^ 2 * (∫ y in B_r ∩ S_out4, ‖s.u b y‖ ^ 6) ^ (1 / 3 : ℝ) := hL2
      _ ≤ 4 * (2 * r) ^ 2 * (c₀ / (64 * r_fac ^ 2)) := mul_le_mul_of_nonneg_left hrp (by positivity)
      _ = c₀ / (4 * Na ^ 2) := hcalc
  have hpart2 : ∫ y in B_in, ‖s.u b y‖ ^ 2 ≤ c₀ / (4 * Na ^ 2) := by
    have hL2 := integral_sq_le_ball_pow6 (f := s.u b) (x₀ := x₄) (ρ := R₄ / Nb) (by positivity)
      hBin_m Subset.rfl hu2_int.integrableOn hu6_int.integrableOn
    have h6_all : ∫ y in B_in, ‖s.u b y‖ ^ 6 ≤ 6 * E_hi := by
      have h1 : ∫ y in B_in, ‖s.u b y‖ ^ 6 ≤ ∫ y : R3, ‖s.u b y‖ ^ 6 :=
        setIntegral_le_integral hu6_int (Eventually.of_forall fun _ => by positivity)
      have hkin : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (s.u b) y‖ ^ 2) volume := fun j => by
        have : (fun y : R3 => ‖pdc j (s.u b) y‖ ^ 2) = fun y => ‖(schwartzPdc j ψb : R3 → ℂ) y‖ ^ 2 := by
          ext y; rw [hψb]; rfl
        rw [this]; exact schwartz_integrable_pow (schwartzPdc j ψb) 2 (by norm_num)
      have hE_eq : NLSCritical.energy (s.u b) =
          (1 / 2) * (∑ j : Fin 3, ∫ y : R3, ‖pdc j (s.u b) y‖ ^ 2) + (1 / 6) * ∫ y : R3, ‖s.u b y‖ ^ 6 := by
        unfold NLSCritical.energy
        change ∫ y : R3, ((1 / 2) * ∑ j : Fin 3, ‖pdc j (s.u b) y‖ ^ 2) + (1 / 6) * ‖s.u b y‖ ^ 6 = _
        rw [integral_add ((integrable_finset_sum Finset.univ (fun j _ => hkin j)).const_mul _)
          (hu6_int.const_mul _), integral_const_mul, integral_const_mul,
          integral_finset_sum Finset.univ (fun j _ => hkin j)]
      have hkin_nn : 0 ≤ ∑ j : Fin 3, ∫ y : R3, ‖pdc j (s.u b) y‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _
      linarith
    have hNb_sq : (Na * B_big) ^ 2 ≤ Nb ^ 2 := pow_le_pow_left₀ (by positivity) hNb_ge 2
    have hrp : (∫ y in B_in, ‖s.u b y‖ ^ 6) ^ (1 / 3 : ℝ) ≤ (6 * E_hi) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (setIntegral_nonneg hBin_m fun _ _ => by positivity) h6_all (by norm_num)
    have hfin : 4 * (R₄ / Nb) ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ) ≤ c₀ / (4 * Na ^ 2) := by
      have h1 : 4 * (R₄ / Nb) ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ) ≤
          4 * (R₄ / (Na * B_big)) ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [div_pow, div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg R₄) (by positivity) hNb_sq
      have h2 : 4 * (R₄ / (Na * B_big)) ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ) ≤ c₀ / (4 * Na ^ 2) := by
        have h3 : 32 * R₄ ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ) ≤ B_big ^ 2 * c₀ :=
          (div_le_iff₀ hc₀_pos).mp hB_sq
        have hlhs : 4 * (R₄ / (Na * B_big)) ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ) =
            (4 * R₄ ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ)) / (Na ^ 2 * B_big ^ 2) := by
          rw [div_pow, mul_pow]; ring
        rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hNa_pos]
      linarith
    calc ∫ y in B_in, ‖s.u b y‖ ^ 2
        ≤ 4 * (R₄ / Nb) ^ 2 * (∫ y in B_in, ‖s.u b y‖ ^ 6) ^ (1 / 3 : ℝ) := hL2
      _ ≤ 4 * (R₄ / Nb) ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hrp (by positivity)
      _ ≤ c₀ / (4 * Na ^ 2) := hfin
  have hadd : c₀ / (4 * Na ^ 2) + c₀ / (4 * Na ^ 2) = c₀ / (2 * Na ^ 2) := by ring
  linarith

lemma no_exp_blowup_forward
    {E K₀ : ℝ} (hE : 0 < E) (hK₀ : 0 < K₀)
    {R : ℝ → ℝ} (hR1 : ∀ η > 0, 1 ≤ R η)
    (hfam : ∀ η₀ > 0, ∀ L : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      ∃ a b : ℝ, -l ≤ a ∧ a < b ∧ b ≤ l ∧
      ∃ N : ℝ → ℝ, ContinuousOn N (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < N t) ∧
        (4 / 5) * E ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ (6 / 5) * E ∧
        L ≤ ∫ t in Icc a b, N t ^ 2 ∧
        (∀ t ∈ Icc a b, N a * Real.exp ((∫ τ in Icc a t, N τ ^ 2) / K₀ - 1) ≤ N t) ∧
        ∀ η ≥ η₀, ∀ t ∈ Icc a b, ∃ x : R3,
          (∫ y in {y | R η / N t ≤ ‖y - x‖},
            ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (e3 j)‖ ^ 2) +
              (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
          (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
            ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) :
    False := by
  obtain ⟨C_bump, hC_pos, hC_bd⟩ := pd_phi_bound
  obtain ⟨η₁, hη₁_pos, c₀_raw, hc₀_raw_pos, hlow_mass⟩ := localMass_lower_bound hC_pos hC_bd hE
  -- Ensure η₁ ≤ E / 10 so any two tight balls at tolerances ≤ η₁ intersect!
  let η₁' : ℝ := min η₁ (E / 10)
  have hη₁'_pos : 0 < η₁' := lt_min hη₁_pos (by positivity)
  let R₁ : ℝ := R η₁'
  have hR₁ : 1 ≤ R₁ := hR1 η₁' hη₁'_pos
  let c₀ : ℝ := c₀_raw / R₁ ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  -- Global flux constant M_glob for energy ≤ (6/5) * E
  let E_hi : ℝ := (6 / 5) * E
  have hE_hi_pos : 0 < E_hi := by positivity
  let M_glob : ℝ := 24 * C_bump * (6 * E_hi) ^ (1 / 6 : ℝ) * Real.sqrt (2 * E_hi)
  have hM_glob_pos : 0 < M_glob := by positivity
  let δ₁ : ℝ := c₀ / (4 * M_glob)
  have hδ₁_pos : 0 < δ₁ := by positivity
  -- Tolerance η₂ for step center-drift bound: 16 * R₁^2 * (6 * η₂)^(1/3) < (3/4) * c₀
  let η₂ : ℝ := min η₁' (((c₀ / (32 * R₁ ^ 2)) ^ 3) / 6)
  have hη₂_pos : 0 < η₂ := by positivity
  let R₂ : ℝ := R η₂
  have hR₂ : 1 ≤ R₂ := hR1 η₂ hη₂_pos
  -- Uniform center drift constant D_max (scaled by 1 / N_a)
  let q : ℝ := Real.exp (-(δ₁ / K₀))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [div_pos hδ₁_pos hK₀])
  let step_const : ℝ := 6 * R₁ + 4 * R₂
  have hstep_pos : 0 < step_const := by positivity
  let D_max : ℝ := Real.exp 1 * step_const / (1 - q) + Real.exp 1 * step_const
  have hD_pos : 0 < D_max := by positivity
  -- Tolerance η₃ for annulus flux bound: 24 * C_bump * (6 η₃)^(1/6) * √(2 η₃) * (K₀ e^2 / 2) ≤ c₀ / 4
  let C_flux : ℝ := 24 * C_bump * (6 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt 2 * (K₀ * Real.exp 2 / 2)
  have hC_flux_pos : 0 < C_flux := by positivity
  let η₃ : ℝ := min η₂ ((c₀ / (4 * C_flux)) ^ (3 / 2 : ℝ))
  have hη₃_pos : 0 < η₃ := by positivity
  let R₃ : ℝ := R η₃
  have hR₃ : 1 ≤ R₃ := hR1 η₃ hη₃_pos
  -- Radius factor r_fac (so r = r_fac / N_a): B(x₃(t), R₃ / N(t)) ⊆ B(x₁(a), r) for all t ∈ [a, b]
  let r_fac : ℝ := D_max + Real.exp 1 * (R₁ + 2 * R₃) + R₁
  have hr_fac_pos : 0 < r_fac := by positivity
  -- Tolerance η₄ for tail mass at t = b: 16 * r_fac^2 * (6 * η₄)^(1/3) ≤ c₀ / 4
  let η₄ : ℝ := min η₃ (((c₀ / (64 * r_fac ^ 2)) ^ 3) / 6)
  have hη₄_pos : 0 < η₄ := by positivity
  let R₄ : ℝ := R η₄
  have hR₄ : 1 ≤ R₄ := hR1 η₄ hη₄_pos
  -- Choose L large enough that 4 * (R₄ / exp(L/K₀ - 1))^2 * (6 * E_hi)^(1/3) ≤ c₀ / 4
  let B_big : ℝ := max 1 (Real.sqrt (32 * R₄ ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ) / c₀))
  have hB_big_pos : 0 < B_big := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let L : ℝ := K₀ * (Real.log B_big + 2)
  -- Invoke hfam with η₀ = η₄ and L
  obtain ⟨l, hl, s, a, b, hla, hab, hbl, N, hN_cont, hN_pos, hE_lo, hE_hi, hL_ge, hexp, htight⟩ :=
    hfam η₄ hη₄_pos L
  have hE_all : ∀ t ∈ Icc (-l) l, (4 / 5) * E ≤ NLSCritical.energy (s.u t) ∧
      NLSCritical.energy (s.u t) ≤ E_hi := fun t ht => by
    rw [energy_conservation hl s ht]; exact ⟨hE_lo, hE_hi⟩
  have hNa_pos : 0 < N a := hN_pos a (left_mem_Icc.mpr hab.le)
  have hN_lower : ∀ t ∈ Icc a b, N a / Real.exp 1 ≤ N t := by
    intro t ht
    have hSnn : 0 ≤ ∫ τ in Icc a t, N τ ^ 2 := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have h1 : Real.exp (-1) ≤ Real.exp ((∫ τ in Icc a t, N τ ^ 2) / K₀ - 1) :=
      Real.exp_le_exp.mpr (by linarith [div_nonneg hSnn hK₀.le])
    have h2 := hexp t ht
    rw [Real.exp_neg] at h1
    calc N a / Real.exp 1 = N a * (Real.exp 1)⁻¹ := div_eq_mul_inv _ _
      _ ≤ N a * Real.exp ((∫ τ in Icc a t, N τ ^ 2) / K₀ - 1) :=
          mul_le_mul_of_nonneg_left h1 hNa_pos.le
      _ ≤ N t := h2
  -- Pick centers for η₁', η₂, η₃, η₄ at every t ∈ [a, b]
  have hη₄_le_η₃ : η₄ ≤ η₃ := min_le_left _ _
  have hη₃_le_η₂ : η₃ ≤ η₂ := min_le_left _ _
  have hη₂_le_η₁' : η₂ ≤ η₁' := min_le_left _ _
  have hη₁'_le_η₁ : η₁' ≤ η₁ := min_le_left _ _
  have hη₁'_le_E : η₁' ≤ E / 10 := min_le_right _ _
  have hpick1 : ∀ t ∈ Icc a b, ∃ x : R3,
      (∫ y in {y | R₁ / N t ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) y‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η₁') ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R₁ ∨ R₁ * N t ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η₁') :=
    fun t ht => htight η₁' (le_trans hη₄_le_η₃ (le_trans hη₃_le_η₂ hη₂_le_η₁')) t ht
  let x₁ : ℝ → R3 := fun t => if h : t ∈ Icc a b then (hpick1 t h).choose else 0
  have hx₁_spec : ∀ t ∈ Icc a b,
      (∫ y in {y | R₁ / N t ≤ ‖y - x₁ t‖},
        ((1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) y‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η₁') ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R₁ ∨ R₁ * N t ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η₁') := by
    intro t ht; simp only [x₁, dif_pos ht]; exact (hpick1 t ht).choose_spec
  -- Energy intersection lemma: any two tight balls at tolerances ≤ E / 10 intersect
  have hintersect : ∀ t ∈ Icc a b, ∀ xa xb : R3, ∀ ra rb ηa ηb : ℝ,
      ηa ≤ E / 10 → ηb ≤ E / 10 →
      (∫ y in {y | ra ≤ ‖y - xa‖},
        ((1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) y‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ ηa) →
      (∫ y in {y | rb ≤ ‖y - xb‖},
        ((1 / 2) * (∑ j : Fin 3, ‖pdc j (s.u t) y‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ ηb) →
      ‖xa - xb‖ ≤ ra + rb :=
    fun t ht _ _ _ _ _ _ hηa hηb hta htb =>
      energy_ball_intersect s ⟨le_trans hla ht.1, le_trans ht.2 hbl⟩
        (hE_all t ⟨le_trans hla ht.1, le_trans ht.2 hbl⟩).1 hηa hηb hta htb hE
  -- Step 1: Global Lipschitz bound on localMass
  have hmass_lip_glob : ∀ x₀ : R3, ∀ r > 0, ∀ u v : ℝ, -l ≤ u → u ≤ v → v ≤ l →
      |localMass s x₀ r v - localMass s x₀ r u| ≤ M_glob * (v - u) :=
    fun x₀ _ hr _ _ hu huv hv =>
      localMass_lip_global hl hC_pos hE_hi_pos hC_bd s (fun t ht => (hE_all t ht).2) x₀ hr hu huv hv
  -- Step 2: Single-step center drift bound
  have hstep_drift : ∀ t₀ t : ℝ, t₀ ∈ Icc a b → t ∈ Icc a b → |t - t₀| ≤ δ₁ / N t₀ ^ 2 →
      ‖x₁ t - x₁ t₀‖ ≤ (2 * R₁) / N t₀ + (R₁ + 2 * R₂) / N t := by
    intro t₀ t ht₀ ht hdt
    have ht₀_l : t₀ ∈ Icc (-l) l := ⟨le_trans hla ht₀.1, le_trans ht₀.2 hbl⟩
    have ht_l : t ∈ Icc (-l) l := ⟨le_trans hla ht.1, le_trans ht.2 hbl⟩
    have hNt₀ : 0 < N t₀ := hN_pos t₀ ht₀
    have hNt : 0 < N t := hN_pos t ht
    obtain ⟨x₂, hx₂_phys, _⟩ := htight η₂ (le_trans hη₄_le_η₃ hη₃_le_η₂) t ht
    have hx12 : ‖x₁ t - x₂‖ ≤ (R₁ + R₂) / N t := by
      have h := hintersect t ht (x₁ t) x₂ (R₁ / N t) (R₂ / N t) η₁' η₂ hη₁'_le_E
        (le_trans hη₂_le_η₁' hη₁'_le_E) (hx₁_spec t ht).1 hx₂_phys
      linarith [add_div R₁ R₂ (N t)]
    obtain ⟨ψ₀, hψ₀⟩ := s.schwartz t₀ ht₀_l
    have hEψ₀ : (4 / 5) * E ≤ NLSCritical.energy (ψ₀ : R3 → ℂ) := by
      rw [← hψ₀]; exact (hE_all t₀ ht₀_l).1
    have hlow0 : c₀ / N t₀ ^ 2 ≤ localMass s (x₁ t₀) (R₁ / N t₀) t₀ := by
      have h1 := hlow_mass ψ₀ hEψ₀ (x₁ t₀) (N t₀) R₁ hNt₀ hR₁
        (by rw [← hψ₀]; exact le_trans (hx₁_spec t₀ ht₀).1 hη₁'_le_η₁)
        (by rw [← hψ₀]; exact le_trans (hx₁_spec t₀ ht₀).2 hη₁'_le_η₁)
      have heq : c₀_raw / (R₁ ^ 2 * N t₀ ^ 2) = c₀ / N t₀ ^ 2 := by
        dsimp only [c₀]; field_simp
      rw [heq] at h1
      simpa only [localMass, hψ₀] using h1
    have hη₂_le : 6 * η₂ ≤ (c₀ / (32 * R₁ ^ 2)) ^ 3 := by
      have := min_le_right η₁' (((c₀ / (32 * R₁ ^ 2)) ^ 3) / 6); linarith
    have hx₂_t₀ : ‖x₂ - x₁ t₀‖ ≤ 2 * R₁ / N t₀ + R₂ / N t :=
      localMass_step_drift hE hc₀_pos hM_glob_pos hR₁ rfl hη₂_pos hη₂_le s ht₀_l ht_l
        hNt₀ hNt hdt hmass_lip_glob hlow0 hx₂_phys
    have htri : ‖x₁ t - x₁ t₀‖ ≤ ‖x₁ t - x₂‖ + ‖x₂ - x₁ t₀‖ := by
      have := norm_add_le (x₁ t - x₂) (x₂ - x₁ t₀); rwa [sub_add_sub_cancel] at this
    calc ‖x₁ t - x₁ t₀‖
        ≤ (R₁ + R₂) / N t + (2 * R₁ / N t₀ + R₂ / N t) := by linarith
      _ = 2 * R₁ / N t₀ + (R₁ + 2 * R₂) / N t := by ring
  -- Step 3: Partition [a, b] by S(t) = ∫_a^t N^2 in steps of δ₁ to prove uniform drift ‖x₁ t - x₁ a‖ ≤ D_max / N a
  have hdrift_all : ∀ t ∈ Icc a b, ‖x₁ t - x₁ a‖ ≤ D_max / N a :=
    exp_growth_center_drift hab hK₀ hδ₁_pos (by linarith) (by linarith) hN_cont hN_pos hexp hstep_drift
  -- Step 4: Final local mass contradiction on B(x₁ a, r) with r = r_fac / N a!
  let r : ℝ := r_fac / N a
  have hr_pos : 0 < r := by positivity
  -- (4a) Lower bound at t = a: c₀ / N a ^ 2 ≤ localMass s (x₁ a) r a
  have hm_a_ge : c₀ / N a ^ 2 ≤ localMass s (x₁ a) r a := by
    have ha_l : a ∈ Icc (-l) l := ⟨hla, le_trans hab.le hbl⟩
    obtain ⟨ψa, hψa⟩ := s.schwartz a ha_l
    have hEψa : (4 / 5) * E ≤ NLSCritical.energy (ψa : R3 → ℂ) := by
      rw [← hψa]; exact (hE_all a ha_l).1
    have hlow := hlow_mass ψa hEψa (x₁ a) (N a) R₁ hNa_pos hR₁
      (by rw [← hψa]; exact le_trans (hx₁_spec a (left_mem_Icc.mpr hab.le)).1 hη₁'_le_η₁)
      (by rw [← hψa]; exact le_trans (hx₁_spec a (left_mem_Icc.mpr hab.le)).2 hη₁'_le_η₁)
    have heq : c₀_raw / (R₁ ^ 2 * N a ^ 2) = c₀ / N a ^ 2 := by dsimp only [c₀]; field_simp
    rw [heq] at hlow
    have hphi_le : ∀ y : R3, phi (x₁ a) (R₁ / N a) y * ‖s.u a y‖ ^ 2 ≤ phi (x₁ a) r y * ‖s.u a y‖ ^ 2 := by
      intro y
      by_cases hy : ‖y - x₁ a‖ ≤ r
      · rw [phi_eq_one_of_norm_le hr_pos hy, one_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (phi_le_one _ _ _)
      · push Not at hy
        have h2R1 : 2 * (R₁ / N a) ≤ r := by
          dsimp only [r, r_fac]
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ hNa_pos.le
          have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          nlinarith [hD_pos, hR₁, hR₃]
        rw [phi_eq_zero_of_le_norm (by positivity) (le_trans h2R1 hy.le), zero_mul]
        exact mul_nonneg (phi_nonneg _ _ _) (sq_nonneg _)
    have hint1 : Integrable (fun y : R3 => phi (x₁ a) (R₁ / N a) y * ‖s.u a y‖ ^ 2) volume := by
      have hu2 : Integrable (fun y : R3 => ‖s.u a y‖ ^ 2) volume := by
        rw [hψa]; exact schwartz_integrable_pow ψa 2 (by norm_num)
      refine hu2.mono' ((contDiff_phi _ _).continuous.mul (by rw [hψa]; exact ψa.continuous.norm.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (phi_nonneg _ _ _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (phi_le_one _ _ _)
    have hint2 : Integrable (fun y : R3 => phi (x₁ a) r y * ‖s.u a y‖ ^ 2) volume := by
      have hu2 : Integrable (fun y : R3 => ‖s.u a y‖ ^ 2) volume := by
        rw [hψa]; exact schwartz_integrable_pow ψa 2 (by norm_num)
      refine hu2.mono' ((contDiff_phi _ _).continuous.mul (by rw [hψa]; exact ψa.continuous.norm.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (phi_nonneg _ _ _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (phi_le_one _ _ _)
    have hmono := integral_mono hint1 hint2 hphi_le
    unfold localMass
    rw [← hψa] at hlow
    linarith
  -- (4b) Annulus flux bound on [a, b]: |localMass b - localMass a| ≤ c₀ / (4 * N a ^ 2)
  have hm_flux : |localMass s (x₁ a) r b - localMass s (x₁ a) r a| ≤ c₀ / (4 * N a ^ 2) := by
    have hM3 : ∀ t ∈ Ioo a b, |localMassDeriv s (x₁ a) r t| ≤
        24 * C_bump * (6 * η₃) ^ (1 / 6 : ℝ) * Real.sqrt (2 * η₃) := by
      intro t ht
      have htab : t ∈ Icc a b := Ioo_subset_Icc_self ht
      have htl : t ∈ Icc (-l) l := ⟨le_trans hla htab.1, le_trans htab.2 hbl⟩
      have hNt : 0 < N t := hN_pos t htab
      obtain ⟨x₃, hx₃_phys, _⟩ := htight η₃ hη₄_le_η₃ t htab
      have hx13 : ‖x₁ t - x₃‖ ≤ (R₁ + R₃) / N t := by
        have h := hintersect t htab (x₁ t) x₃ (R₁ / N t) (R₃ / N t) η₁' η₃ hη₁'_le_E
          (le_trans hη₃_le_η₂ (le_trans hη₂_le_η₁' hη₁'_le_E)) (hx₁_spec t htab).1 hx₃_phys
        linarith [add_div R₁ R₃ (N t)]
      let S₃ : Set R3 := {y : R3 | R₃ / N t ≤ ‖y - x₃‖}
      have hS₃_m : MeasurableSet S₃ :=
        measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
      have hann_sub : {y : R3 | r ≤ ‖y - x₁ a‖ ∧ ‖y - x₁ a‖ ≤ 2 * r} ⊆ S₃ := by
        intro y hy
        have htri1 : ‖y - x₁ a‖ ≤ ‖y - x₃‖ + ‖x₃ - x₁ a‖ := by
          have := norm_add_le (y - x₃) (x₃ - x₁ a); rwa [sub_add_sub_cancel] at this
        have htri2 : ‖x₃ - x₁ a‖ ≤ ‖x₃ - x₁ t‖ + ‖x₁ t - x₁ a‖ := by
          have := norm_add_le (x₃ - x₁ t) (x₁ t - x₁ a); rwa [sub_add_sub_cancel] at this
        rw [norm_sub_rev x₃ (x₁ t)] at htri2
        have hNt_ge : N a / Real.exp 1 ≤ N t := hN_lower t htab
        have hinv_N : (R₁ + 2 * R₃) / N t ≤ Real.exp 1 * (R₁ + 2 * R₃) / N a := by
          have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ R₁ + 2 * R₃) (by positivity) hNt_ge
          have h2 : (R₁ + 2 * R₃) / (N a / Real.exp 1) = Real.exp 1 * (R₁ + 2 * R₃) / N a := by
            field_simp
          linarith
        have hdrift_t := hdrift_all t htab
        have hsum_eq : (R₁ + R₃) / N t + R₃ / N t = (R₁ + 2 * R₃) / N t := by ring
        have hy_ge : r ≤ ‖y - x₁ a‖ := hy.1
        have hr_ge : D_max / N a + Real.exp 1 * (R₁ + 2 * R₃) / N a ≤ r := by
          dsimp only [r, r_fac]
          have : (D_max + Real.exp 1 * (R₁ + 2 * R₃)) / N a ≤ (D_max + Real.exp 1 * (R₁ + 2 * R₃) + R₁) / N a :=
            div_le_div_of_nonneg_right (by linarith) hNa_pos.le
          linarith [add_div D_max (Real.exp 1 * (R₁ + 2 * R₃)) (N a)]
        change R₃ / N t ≤ ‖y - x₃‖
        linarith
      have hbd := localMassDeriv_bound s hC_pos hC_bd (x₁ a) hr_pos htl hS₃_m hann_sub
      obtain ⟨ψt, hψt⟩ := s.schwartz t htl
      have hkin : ∀ j : Fin 3, Integrable (fun y : R3 => ‖pdc j (s.u t) y‖ ^ 2) volume := fun j => by
        have : (fun y : R3 => ‖pdc j (s.u t) y‖ ^ 2) = fun y => ‖(schwartzPdc j ψt : R3 → ℂ) y‖ ^ 2 := by
          ext y; rw [hψt]; rfl
        rw [this]; exact schwartz_integrable_pow (schwartzPdc j ψt) 2 (by norm_num)
      have hpot : Integrable (fun y : R3 => ‖s.u t y‖ ^ 6) volume := by
        rw [hψt]; exact schwartz_integrable_pow ψt 6 (by norm_num)
      have h6_le : ∫ y in S₃, ‖s.u t y‖ ^ 6 ≤ 6 * η₃ := by
        have h1 : ∫ y in S₃, (1 / 6 : ℝ) * ‖s.u t y‖ ^ 6 ≤ η₃ :=
          le_trans (setIntegral_mono_on (hpot.const_mul (1 / 6)).integrableOn
            (((integrable_finset_sum Finset.univ (fun j _ => hkin j)).const_mul _).add
              (hpot.const_mul _)).integrableOn hS₃_m fun _ _ => le_add_of_nonneg_left (by positivity)) hx₃_phys
        rw [integral_const_mul] at h1; linarith
      have h2_le : ∑ j : Fin 3, ∫ y in S₃, ‖pdc j (s.u t) y‖ ^ 2 ≤ 2 * η₃ := by
        have h1 : ∫ y in S₃, (1 / 2 : ℝ) * ∑ j : Fin 3, ‖pdc j (s.u t) y‖ ^ 2 ≤ η₃ :=
          le_trans (setIntegral_mono_on
            ((integrable_finset_sum Finset.univ (fun j _ => hkin j)).const_mul (1 / 2)).integrableOn
            (((integrable_finset_sum Finset.univ (fun j _ => hkin j)).const_mul _).add
              (hpot.const_mul _)).integrableOn hS₃_m fun _ _ => le_add_of_nonneg_right (by positivity)) hx₃_phys
        rw [integral_const_mul, integral_finset_sum Finset.univ (fun j _ => (hkin j).integrableOn)] at h1
        linarith
      have hp1 : (∫ y in S₃, ‖s.u t y‖ ^ 6) ^ (1 / 6 : ℝ) ≤ (6 * η₃) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (setIntegral_nonneg hS₃_m fun _ _ => by positivity) h6_le (by norm_num)
      have hp2 : Real.sqrt (∑ j : Fin 3, ∫ y in S₃, ‖pdc j (s.u t) y‖ ^ 2) ≤ Real.sqrt (2 * η₃) :=
        Real.sqrt_le_sqrt h2_le
      calc |localMassDeriv s (x₁ a) r t|
          ≤ 24 * C_bump * (∫ y in S₃, ‖s.u t y‖ ^ 6) ^ (1 / 6 : ℝ) *
              Real.sqrt (∑ j : Fin 3, ∫ y in S₃, ‖pdc j (s.u t) y‖ ^ 2) := hbd
        _ ≤ 24 * C_bump * (6 * η₃) ^ (1 / 6 : ℝ) * Real.sqrt (2 * η₃) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by positivity)) hp2 (Real.sqrt_nonneg _) (by positivity)
    have hlip := localMass_lip hl s (x₁ a) hr_pos (by positivity) hla hab.le hbl hM3
    have htime := exp_growth_time_bound hab hK₀ hNa_pos hN_cont hN_pos hexp
    have hprod_eq : 24 * C_bump * (6 * η₃) ^ (1 / 6 : ℝ) * Real.sqrt (2 * η₃) * (K₀ * Real.exp 2 / (2 * N a ^ 2)) =
        (C_flux * η₃ ^ (2 / 3 : ℝ)) / N a ^ 2 := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hη₃_pos.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow η₃]
      have hpow : η₃ ^ (1 / 6 : ℝ) * η₃ ^ (1 / 2 : ℝ) = η₃ ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hη₃_pos]; norm_num
      dsimp only [C_flux]
      calc 24 * C_bump * (6 ^ (1 / 6 : ℝ) * η₃ ^ (1 / 6 : ℝ)) * (Real.sqrt 2 * η₃ ^ (1 / 2 : ℝ)) *
            (K₀ * Real.exp 2 / (2 * N a ^ 2))
          = (24 * C_bump * 6 ^ (1 / 6 : ℝ) * Real.sqrt 2 * (K₀ * Real.exp 2 / 2) *
              (η₃ ^ (1 / 6 : ℝ) * η₃ ^ (1 / 2 : ℝ))) / N a ^ 2 := by ring
        _ = (24 * C_bump * 6 ^ (1 / 6 : ℝ) * Real.sqrt 2 * (K₀ * Real.exp 2 / 2) * η₃ ^ (2 / 3 : ℝ)) / N a ^ 2 := by
            rw [hpow]
    have hη₃_le : η₃ ^ (2 / 3 : ℝ) ≤ c₀ / (4 * C_flux) := by
      have h1 : η₃ ≤ (c₀ / (4 * C_flux)) ^ (3 / 2 : ℝ) := min_le_right _ _
      calc η₃ ^ (2 / 3 : ℝ)
          ≤ ((c₀ / (4 * C_flux)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hη₃_pos.le h1 (by norm_num)
        _ = c₀ / (4 * C_flux) := by rw [← Real.rpow_mul (by positivity)]; norm_num
    calc |localMass s (x₁ a) r b - localMass s (x₁ a) r a|
        ≤ 24 * C_bump * (6 * η₃) ^ (1 / 6 : ℝ) * Real.sqrt (2 * η₃) * (b - a) := hlip
      _ ≤ 24 * C_bump * (6 * η₃) ^ (1 / 6 : ℝ) * Real.sqrt (2 * η₃) * (K₀ * Real.exp 2 / (2 * N a ^ 2)) :=
          mul_le_mul_of_nonneg_left htime (by positivity)
      _ = (C_flux * η₃ ^ (2 / 3 : ℝ)) / N a ^ 2 := hprod_eq
      _ ≤ (C_flux * (c₀ / (4 * C_flux))) / N a ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη₃_le hC_flux_pos.le) (by positivity)
      _ = c₀ / (4 * N a ^ 2) := by field_simp
  -- (4c) Upper bound at t = b: localMass s (x₁ a) r b ≤ c₀ / (2 * N a ^ 2)
  have hm_b_le : localMass s (x₁ a) r b ≤ c₀ / (2 * N a ^ 2) := by
    have hb_ab : b ∈ Icc a b := right_mem_Icc.mpr hab.le
    have hb_l : b ∈ Icc (-l) l := ⟨le_trans hla hab.le, hbl⟩
    obtain ⟨x₄, hx₄_phys, _⟩ := htight η₄ le_rfl b hb_ab
    have hη₄_le : 6 * η₄ ≤ (c₀ / (64 * r_fac ^ 2)) ^ 3 := by
      have := min_le_right η₃ (((c₀ / (64 * r_fac ^ 2)) ^ 3) / 6); linarith
    have hNb_ge : N a * B_big ≤ N b := by
      have h1 := hexp b hb_ab
      have hlog : Real.log B_big ≤ (∫ τ in Icc a b, N τ ^ 2) / K₀ - 1 := by
        have h2 : L / K₀ = Real.log B_big + 2 := by dsimp only [L]; field_simp
        have h3 : L / K₀ ≤ (∫ τ in Icc a b, N τ ^ 2) / K₀ := div_le_div_of_nonneg_right hL_ge hK₀.le
        linarith
      have h4 : B_big ≤ Real.exp ((∫ τ in Icc a b, N τ ^ 2) / K₀ - 1) := by
        rw [← Real.exp_log hB_big_pos]; exact Real.exp_le_exp.mpr hlog
      exact le_trans (mul_le_mul_of_nonneg_left h4 hNa_pos.le) h1
    have hB_sq : 32 * R₄ ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ) / c₀ ≤ B_big ^ 2 := by
      have h1 : Real.sqrt (32 * R₄ ^ 2 * (6 * E_hi) ^ (1 / 3 : ℝ) / c₀) ≤ B_big := le_max_right _ _
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    exact localMass_upper_at_end hc₀_pos hr_fac_pos hη₄_pos hR₄ hE_hi_pos hNa_pos (hN_pos b hb_ab)
      hB_big_pos hη₄_le hNb_ge hB_sq s hb_l (hE_all b hb_l).2 (x₁ a) x₄ hx₄_phys
  have hflux_low := (abs_le.mp hm_flux).1
  have hc0Na_pos : 0 < c₀ / N a ^ 2 := by positivity
  have hq1 : c₀ / (4 * N a ^ 2) = (1 / 4) * (c₀ / N a ^ 2) := by ring
  have hq2 : c₀ / (2 * N a ^ 2) = (1 / 2) * (c₀ / N a ^ 2) := by ring
  linarith

/- ### Section 6: Time-Reversal Symmetry for `LocalSchwartzSolution` & Final Theorem -/

noncomputable def schwartzConj (ψ : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ where
  toFun := fun x => starRingEnd ℂ (ψ x)
  smooth' := Complex.conjCLE.contDiff.comp ψ.smooth'
  decay' k n := by
    obtain ⟨C, hC⟩ := ψ.decay' k n
    refine ⟨C, fun x => ?_⟩
    have hnorm : ‖iteratedFDeriv ℝ n (fun y => starRingEnd ℂ (ψ y)) x‖ ≤
        ‖iteratedFDeriv ℝ n (ψ : R3 → ℂ) x‖ := by
      have hcomp := Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left
        ((ψ.smooth n).contDiffAt (x := x)) (i := n) le_rfl
      change ‖iteratedFDeriv ℝ n ((Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) ∘ ψ) x‖ ≤ _
      rw [hcomp]
      have h1 := ContinuousLinearMap.norm_compContinuousMultilinearMap_le
        Complex.conjCLE.toContinuousLinearMap (iteratedFDeriv ℝ n (ψ : R3 → ℂ) x)
      have h2 : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro z; simp
      calc ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
            (iteratedFDeriv ℝ n (ψ : R3 → ℂ) x)‖
          ≤ ‖Complex.conjCLE.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ n (ψ : R3 → ℂ) x‖ := h1
        _ ≤ 1 * ‖iteratedFDeriv ℝ n (ψ : R3 → ℂ) x‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ n (ψ : R3 → ℂ) x‖ := one_mul _
    exact le_trans (mul_le_mul_of_nonneg_left hnorm (by positivity)) (hC x)

lemma deriv_time_rev (g : ℝ → ℂ) (t : ℝ) :
    deriv (fun τ : ℝ => starRingEnd ℂ (g (-τ))) t = -starRingEnd ℂ (deriv g (-t)) := by
  by_cases hdiff : DifferentiableAt ℝ g (-t)
  · have hneg : HasDerivAt (fun τ : ℝ => -τ) (-1) t := hasDerivAt_neg t
    have h1 : HasDerivAt (fun τ => g (-τ)) (-deriv g (-t)) t := by
      have hcomp := hdiff.hasDerivAt.scomp t hneg
      simpa only [Function.comp_def, neg_one_smul] using hcomp
    have h2 : HasDerivAt (fun τ => starRingEnd ℂ (g (-τ))) (starRingEnd ℂ (-deriv g (-t))) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h1
    rw [h2.deriv, map_neg]
  · have hndiff : ¬ DifferentiableAt ℝ (fun τ : ℝ => starRingEnd ℂ (g (-τ))) t := by
      intro hd
      have hd1 : DifferentiableAt ℝ (fun τ : ℝ => g (-τ)) t := by
        have hcomp := Complex.conjCLE.differentiableAt.comp t hd
        have hfun : (Complex.conjCLE ∘ fun τ : ℝ => starRingEnd ℂ (g (-τ))) = fun τ => g (-τ) := by
          ext τ; simp
        rwa [hfun] at hcomp
      have hd2 : DifferentiableAt ℝ (fun τ : ℝ => g (-τ)) (-(-t)) := by rwa [neg_neg]
      have hcomp := hd2.comp (-t) (hasDerivAt_neg (-t)).differentiableAt
      have hfun : ((fun τ : ℝ => g (-τ)) ∘ fun s : ℝ => -s) = g := by ext s; simp
      exact hdiff (hfun ▸ hcomp)
    rw [deriv_zero_of_not_differentiableAt hndiff, deriv_zero_of_not_differentiableAt hdiff,
      map_zero, neg_zero]

noncomputable def revU {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) : ℝ → R3 → ℂ :=
  fun t x => starRingEnd ℂ (s.u (-t) x)

lemma revSolution_exists {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l) :
    ∃ s' : NLSCritical.LocalSchwartzSolution l, s'.u = revU s := by
  have hmap : ∀ t ∈ Icc (-l) l, -t ∈ Icc (-l) l := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsmooth : ContDiffOn ℝ ∞ (Function.uncurry (revU s)) (Icc (-l) l ×ˢ univ) := by
    let φ : ℝ × R3 → ℝ × R3 := fun p => (-p.1, p.2)
    have hφ : ContDiff ℝ ∞ φ := contDiff_fst.neg.prodMk contDiff_snd
    have hm : MapsTo φ (Icc (-l) l ×ˢ univ) (Icc (-l) l ×ˢ univ) := fun p hp => ⟨hmap p.1 hp.1, mem_univ _⟩
    exact Complex.conjCLE.contDiff.comp_contDiffOn (s.smooth.comp hφ.contDiffOn hm)
  have hschwartz : ∀ t ∈ Icc (-l) l, ∃ f : SchwartzMap R3 ℂ, revU s t = f := by
    intro t ht
    obtain ⟨ψ, hψ⟩ := s.schwartz (-t) (hmap t ht)
    refine ⟨schwartzConj ψ, ?_⟩
    ext x; change starRingEnd ℂ (s.u (-t) x) = starRingEnd ℂ (ψ x); rw [hψ]
  have hL10_loc : IntegrableOn (fun t => ∫ x : R3, ‖revU s t x‖ ^ 10) (Icc (-l) l) volume := by
    have hfun : (fun t => ∫ x : R3, ‖revU s t x‖ ^ 10) =
        fun t => ∫ x : R3, ‖s.u (-t) x‖ ^ 10 := by
      ext t; congr 1; ext x; simp [revU]
    rw [hfun, ← integrable_indicator_iff measurableSet_Icc]
    have h1 := ((integrable_indicator_iff measurableSet_Icc).mpr s.L10_loc).comp_neg
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases ht : t ∈ Icc (-l) l
    · rw [indicator_of_mem ht, indicator_of_mem (hmap t ht)]
    · have hnt : -t ∉ Icc (-l) l := fun h => ht (by simpa using hmap (-t) h)
      rw [indicator_of_notMem ht, indicator_of_notMem hnt]
  have hC0H1 : ∃ v' : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ),
      ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (revU s t) x = v' t x := by
    obtain ⟨v, hv⟩ := s.C0H1
    let conjCLM : (R3 →L[ℝ] ℂ) →L[ℝ] (R3 →L[ℝ] ℂ) :=
      ContinuousLinearMap.compL ℝ R3 ℂ ℂ Complex.conjCLE.toContinuousLinearMap
    let v' : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ) :=
      ⟨fun t => conjCLM.compLp (v (-t)),
       (conjCLM.compLpL 2 volume).continuous.comp (v.continuous.comp continuous_neg)⟩
    refine ⟨v', fun t ht => ?_⟩
    have hnt : -t ∈ Icc (-l) l := hmap t ht
    obtain ⟨ψ, hψ⟩ := s.schwartz (-t) hnt
    filter_upwards [hv (-t) hnt, conjCLM.coeFn_compLp (v (-t))] with x hx1 hx2
    change fderiv ℝ (revU s t) x = (conjCLM.compLp (v (-t)) : R3 → R3 →L[ℝ] ℂ) x
    rw [hx2]
    have hdiff : DifferentiableAt ℝ (s.u (-t)) x := by rw [hψ]; exact ψ.differentiableAt
    have hfd : HasFDerivAt (revU s t) (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u (-t)) x)) x :=
      Complex.conjCLE.hasFDerivAt.comp x hdiff.hasFDerivAt
    rw [hfd.fderiv, hx1]; rfl
  have hpde : ∀ t ∈ Icc (-l) l, ∀ x : R3,
      Complex.I * deriv (fun τ => revU s τ x) t + Δ (revU s t) x =
        (‖revU s t x‖ : ℂ) ^ 4 * revU s t x := by
    intro t ht x
    have hnt : -t ∈ Icc (-l) l := hmap t ht
    have hpde0 := s.solution (-t) hnt x
    have hdt : deriv (fun τ => revU s τ x) t = -starRingEnd ℂ (deriv (fun τ => s.u τ x) (-t)) :=
      deriv_time_rev (fun τ => s.u τ x) t
    have hC2_orig : ContDiff ℝ 2 (s.u (-t)) := (sol_contDiff_space s hnt).of_le (WithTop.coe_le_coe.mpr le_top)
    have hC2_rev : ContDiff ℝ 2 (revU s t) := Complex.conjCLE.contDiff.comp hC2_orig
    have hlap : Δ (revU s t) x = starRingEnd ℂ (Δ (s.u (-t)) x) := by
      rw [laplacian_eq_sum_pdc hC2_rev x, laplacian_eq_sum_pdc hC2_orig x, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpdc1 : ∀ y, pdc j (revU s t) y = starRingEnd ℂ (pdc j (s.u (-t)) y) := fun y => by
        have hd := hC2_orig.differentiable (by norm_num) y
        have hcomp := Complex.conjCLE.hasFDerivAt.comp y hd.hasFDerivAt
        change fderiv ℝ (Complex.conjCLE ∘ s.u (-t)) y (e3 j) = _
        rw [hcomp.fderiv]; rfl
      have hfun : pdc j (revU s t) = fun y => starRingEnd ℂ (pdc j (s.u (-t)) y) := funext hpdc1
      rw [hfun]
      have hd1 : DifferentiableAt ℝ (pdc j (s.u (-t))) x :=
        ((hC2_orig.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero x
      have hcomp := Complex.conjCLE.hasFDerivAt.comp x hd1.hasFDerivAt
      change fderiv ℝ (Complex.conjCLE ∘ pdc j (s.u (-t))) x (e3 j) = _
      rw [hcomp.fderiv]; rfl
    rw [hdt, hlap]
    have hconj := congr_arg (starRingEnd ℂ) hpde0
    simp only [map_add, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, revU, Complex.norm_conj] at hconj ⊢
    linear_combination hconj
  exact ⟨⟨revU s, hsmooth, hschwartz, hL10_loc, hC0H1, hpde⟩, rfl⟩

lemma energy_revU {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) (hl : 0 < l) :
    NLSCritical.energy (revU s 0) = NLSCritical.energy (s.u 0) := by
  unfold NLSCritical.energy
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hC1 : ContDiff ℝ 1 (s.u 0) := (sol_contDiff_space s ⟨by linarith, hl.le⟩).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiff : DifferentiableAt ℝ (s.u 0) x := hC1.differentiable one_ne_zero x
  have hfd : fderiv ℝ (revU s 0) x = Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u 0) x) := by
    have h1 : revU s 0 = Complex.conjCLE ∘ s.u 0 := by ext y; simp [revU]
    rw [h1]
    exact (Complex.conjCLE.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have hnorm_j : ∀ j : Fin 3, ‖fderiv ℝ (revU s 0) x (EuclideanSpace.single j (1 : ℝ))‖ =
      ‖fderiv ℝ (s.u 0) x (EuclideanSpace.single j (1 : ℝ))‖ := fun j => by
    rw [hfd]; simp
  simp only [hnorm_j, revU, neg_zero, Complex.norm_conj]

lemma revU_tight {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) {t : ℝ} (ht : t ∈ Icc (-l) l)
    {x : R3} {N R η : ℝ}
    (hphys : ∫ y in {y | R / N ≤ ‖y - x‖},
      ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (e3 j)‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η)
    (hfreq : ∫ ξ in {ξ | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
      ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η) :
    (∫ y in {y | R / N ≤ ‖y - x‖},
      ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (revU s (-t)) y (e3 j)‖ ^ 2) + (1 / 6) * ‖revU s (-t) y‖ ^ 6) ≤ η) ∧
    (∫ ξ in {ξ | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
      ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (revU s (-t)) ξ‖ ^ 2 ≤ η) := by
  have hC1 : ContDiff ℝ 1 (s.u t) := (sol_contDiff_space s ht).of_le (WithTop.coe_le_coe.mpr le_top)
  constructor
  · have heq : ∫ y in {y | R / N ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (revU s (-t)) y (e3 j)‖ ^ 2) + (1 / 6) * ‖revU s (-t) y‖ ^ 6) =
        ∫ y in {y | R / N ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (e3 j)‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) := by
      refine setIntegral_congr_fun
        (measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable) fun y _ => ?_
      have hdiff : DifferentiableAt ℝ (s.u t) y := hC1.differentiable one_ne_zero y
      have hfun : revU s (-t) = Complex.conjCLE ∘ s.u t := by ext z; simp [revU]
      have hfd : fderiv ℝ (revU s (-t)) y = Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u t) y) := by
        rw [hfun]; exact (Complex.conjCLE.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
      have hnorm_j : ∀ j : Fin 3, ‖fderiv ℝ (revU s (-t)) y (e3 j)‖ = ‖fderiv ℝ (s.u t) y (e3 j)‖ := fun j => by
        rw [hfd]; simp
      simp only [hnorm_j, revU, neg_neg, Complex.norm_conj]
    rw [heq]; exact hphys
  · have hF_conj : ∀ ξ : R3, FourierTransform.fourier (revU s (-t)) ξ =
        starRingEnd ℂ (FourierTransform.fourier (s.u t) (-ξ)) := by
      intro ξ
      have hfun : revU s (-t) = fun z => starRingEnd ℂ (s.u t z) := by ext z; simp [revU]
      rw [hfun, Real.fourier_eq, Real.fourier_eq, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [Circle.smul_def, smul_eq_mul, map_mul]
      congr 1
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
      congr 1
      rw [inner_neg_right, neg_neg]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have heq : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (revU s (-t)) ξ‖ ^ 2 =
        ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 := by
      simp_rw [hF_conj, Complex.norm_conj]
      let S : Set R3 := {ξ : R3 | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖}
      have hS_m : MeasurableSet S :=
        (measurableSet_le continuous_norm.measurable measurable_const).union
          (measurableSet_le measurable_const continuous_norm.measurable)
      have hS_neg : (-·) ⁻¹' S = S := by ext ξ; simp [S]
      have hchg := integral_neg_eq_self (fun ξ : R3 => S.indicator (fun ξ => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2) ξ) (volume : Measure R3)
      change ∫ ξ in S, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) (-ξ)‖ ^ 2 =
        ∫ ξ in S, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2
      rw [← integral_indicator hS_m, ← integral_indicator hS_m, ← hchg]
      congr 1; ext ξ
      by_cases hξ : ξ ∈ S
      · have hnξ : -ξ ∈ S := by rwa [← hS_neg] at hξ
        rw [indicator_of_mem hξ, indicator_of_mem hnξ, norm_neg]
      · have hnξ : -ξ ∉ S := by rwa [← hS_neg] at hξ
        rw [indicator_of_notMem hξ, indicator_of_notMem hnξ]
    rw [heq]; exact hfreq

theorem main_no_exp_blowup : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro E hE R hR1 K₀ hK₀ hfam
  by_cases hfwd : ∀ η₀ > 0, ∀ L : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      ∃ a b : ℝ, -l ≤ a ∧ a < b ∧ b ≤ l ∧
      ∃ N : ℝ → ℝ, ContinuousOn N (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < N t) ∧
        (4 / 5) * E ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ (6 / 5) * E ∧
        L ≤ ∫ t in Icc a b, N t ^ 2 ∧
        (∀ t ∈ Icc a b, N a * Real.exp ((∫ τ in Icc a t, N τ ^ 2) / K₀ - 1) ≤ N t) ∧
        ∀ η ≥ η₀, ∀ t ∈ Icc a b, ∃ x : R3,
          (∫ y in {y | R η / N t ≤ ‖y - x‖},
            ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (e3 j)‖ ^ 2) +
              (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
          (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
            ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)
  · exact no_exp_blowup_forward hE hK₀ hR1 hfwd
  · push Not at hfwd
    obtain ⟨η_f, hη_f, L_f, hno_f⟩ := hfwd
    apply no_exp_blowup_forward hE hK₀ hR1
    intro η₀ hη₀ L
    let η' := min η₀ η_f
    have hη' : 0 < η' := lt_min hη₀ hη_f
    let L' := max L L_f
    obtain ⟨l, hl, s, a, b, hla, hab, hbl, N, hN_cont, hN_pos, hE_lo, hE_hi, hL_ge, hdisj, htight⟩ :=
      hfam η' hη' L'
    have hbwd : ∀ t ∈ Icc a b, N b * Real.exp ((∫ τ in Icc t b, N τ ^ 2) / K₀ - 1) ≤ N t := by
      rcases hdisj with hf | hb
      · exfalso
        obtain ⟨η, hη, t, ht, hbad⟩ := hno_f l hl s a b hla hab hbl N hN_cont hN_pos hE_lo hE_hi
          (le_trans (le_max_right L L_f) hL_ge) hf
        obtain ⟨x, hx1, hx2⟩ := htight η (le_trans (min_le_right _ _) hη) t ht
        linarith [hbad x hx1]
      · exact hb
    obtain ⟨s', hs'⟩ := revSolution_exists hl s
    let N' : ℝ → ℝ := fun τ => N (-τ)
    refine ⟨l, hl, s', -b, -a, by linarith, by linarith, by linarith, N', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hN_cont.comp continuous_neg.continuousOn fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    · intro τ hτ; exact hN_pos (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    · rw [hs', energy_revU s hl]; exact hE_lo
    · rw [hs', energy_revU s hl]; exact hE_hi
    · have hchg : ∫ τ in Icc (-b) (-a), N' τ ^ 2 = ∫ τ in Icc a b, N τ ^ 2 := by
        have h1 := integral_neg_eq_self (fun τ : ℝ => (Icc a b).indicator (fun τ => N τ ^ 2) τ) (volume : Measure ℝ)
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc, ← h1]
        congr 1; ext τ
        by_cases hτ : τ ∈ Icc (-b) (-a)
        · have hneg : -τ ∈ Icc a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
          rw [indicator_of_mem hτ, indicator_of_mem hneg]
        · have hneg : -τ ∉ Icc a b := fun h => hτ ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [indicator_of_notMem hτ, indicator_of_notMem hneg]
      rw [hchg]; exact le_trans (le_max_left L L_f) hL_ge
    · intro τ hτ
      have hnt : -τ ∈ Icc a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hchg : ∫ u in Icc (-b) τ, N' u ^ 2 = ∫ u in Icc (-τ) b, N u ^ 2 := by
        have h1 := integral_neg_eq_self (fun u : ℝ => (Icc (-τ) b).indicator (fun u => N u ^ 2) u) (volume : Measure ℝ)
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc, ← h1]
        congr 1; ext u
        by_cases hu : u ∈ Icc (-b) τ
        · have hneg : -u ∈ Icc (-τ) b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
          rw [indicator_of_mem hu, indicator_of_mem hneg]
        · have hneg : -u ∉ Icc (-τ) b := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [indicator_of_notMem hu, indicator_of_notMem hneg]
      rw [hchg]
      simpa only [N', neg_neg] using hbwd (-τ) hnt
    · intro η hη τ hτ
      have hnt : -τ ∈ Icc a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hnt_l : -τ ∈ Icc (-l) l := ⟨le_trans hla hnt.1, le_trans hnt.2 hbl⟩
      obtain ⟨x, hx1, hx2⟩ := htight η (le_trans (min_le_left _ _) hη) (-τ) hnt
      refine ⟨x, ?_⟩
      rw [hs']
      have hrt := revU_tight s hnt_l hx1 hx2
      simpa only [neg_neg, N'] using hrt

end OMA.NoExpBlowup3D

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.NoExpBlowup3D.main_no_exp_blowup

