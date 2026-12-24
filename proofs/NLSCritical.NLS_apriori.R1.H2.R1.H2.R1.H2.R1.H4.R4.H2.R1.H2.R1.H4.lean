import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1_H2_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H4.R4.H2.R1.H1.R1.H2.R1.H4` (Free-wave `B8` interpolation via dyadic Gaussian heat shells + `(20/3, 5/2)` Strichartz, and energy conservation).
Credit: @ssydyc2
-/

namespace Energy3D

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


section WithSobolev

variable [hSobFact : Fact (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap R3 ℂ,
    ∫ x : R3, ‖f x‖ ^ 6 ≤ C * (∑ j : Fin 3, ∫ x : R3, ‖pdc j f x‖ ^ 2) ^ 3)]

noncomputable def C_sob_val [hSobFact : Fact (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap R3 ℂ,
    ∫ x : R3, ‖f x‖ ^ 6 ≤ C * (∑ j : Fin 3, ∫ x : R3, ‖pdc j f x‖ ^ 2) ^ 3)] : ℝ :=
  Classical.choose hSobFact.out

lemma C_sob_pos [hSobFact : Fact (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap R3 ℂ,
    ∫ x : R3, ‖f x‖ ^ 6 ≤ C * (∑ j : Fin 3, ∫ x : R3, ‖pdc j f x‖ ^ 2) ^ 3)] :
    0 < C_sob_val :=
  (Classical.choose_spec hSobFact.out).1

lemma sobolev_L6_le_H1 [hSobFact : Fact (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap R3 ℂ,
    ∫ x : R3, ‖f x‖ ^ 6 ≤ C * (∑ j : Fin 3, ∫ x : R3, ‖pdc j f x‖ ^ 2) ^ 3)]
    (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖f x‖ ^ 6 ≤ C_sob_val * (∑ j : Fin 3, ∫ x : R3, ‖pdc j f x‖ ^ 2) ^ 3 :=
  (Classical.choose_spec hSobFact.out).2 f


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
    ∫ x : R3, ‖s.u t₁ x - s.u t₂ x‖ ^ 6 ≤ C_sob_val * (3 * ‖v t₁ - v t₂‖ ^ 2) ^ 3 := by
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
    C_sob_pos.le)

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

set_option maxHeartbeats 800000 in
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
  set Cpot : ℝ := 1500 * ((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * (C_sob_val * 27)
  have hCpot_pos : 0 < Cpot := by dsimp only [Cpot]; have := C_sob_pos (hSobFact := hSobFact); positivity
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
    have hsob : ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6 ≤ C_sob_val * 27 * ‖v t - v t₀‖ ^ 6 := by
      calc ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6
          ≤ C_sob_val * (3 * ‖v t - v t₀‖ ^ 2) ^ 3 := c0h1_u_diff_L6_le s hv ht ht₀
        _ = C_sob_val * 27 * ‖v t - v t₀‖ ^ 6 := by ring
    calc 1500 * (((1 / 6) * δ0 ^ (-30 : ℤ) + 1) * ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
        ≤ Cpot * ‖v t - v t₀‖ ^ 6 := by
          have hcoef : (1500 : ℝ) * (((1 / 6) * δ0 ^ (-30 : ℤ) + 1) *
              (C_sob_val * 27 * ‖v t - v t₀‖ ^ 6)) = Cpot * ‖v t - v t₀‖ ^ 6 := by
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
  set Cnl : ℝ := 450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ) + 1) * (C_sob_val * 27)
  have hCnl_pos : 0 < Cnl := by dsimp only [Cnl]; have := C_sob_pos (hSobFact := hSobFact); positivity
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
    have hsob : ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6 ≤ C_sob_val * 27 * ‖v t - v t₀‖ ^ 6 := by
      calc ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6
          ≤ C_sob_val * (3 * ‖v t - v t₀‖ ^ 2) ^ 3 := c0h1_u_diff_L6_le s hv ht ht₀
        _ = C_sob_val * 27 * ‖v t - v t₀‖ ^ 6 := by ring
    calc 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
            ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
        ≤ Cnl * ‖v t - v t₀‖ ^ 6 := by
          have hle_c : 450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * (C_sob_val * 27) ≤ Cnl := by
            dsimp only [Cnl]; have := C_sob_pos (hSobFact := hSobFact); nlinarith
          calc 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
                  ∫ x : R3, ‖s.u t x - s.u t₀ x‖ ^ 6)
              ≤ 450 * (((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) *
                  (C_sob_val * 27 * ‖v t - v t₀‖ ^ 6)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsob (by positivity)) (by norm_num)
            _ = (450 * ((1 / 3) * δ0 ^ (-30 : ℤ) + (5 / 6) * δ0 ^ (-6 : ℤ)) * (C_sob_val * 27)) *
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

end WithSobolev

end Energy3D

namespace FreeWaveB8Proof

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology


section RealInterpolation

/-- Layer-cake formula for `r`-th powers of nonnegative functions (`r > 0`). -/
lemma lintegral_rpow_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_m : AEMeasurable f μ)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal ((f x) ^ r) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), μ {x | t < f x} * ENNReal.ofReal (r * t ^ (r - 1)) := by
  have hg_int : ∀ t > (0 : ℝ), IntervalIntegrable (fun s : ℝ => r * s ^ (r - 1)) volume 0 t := by
    intro t ht
    have h1 : IntervalIntegrable (fun s : ℝ => s ^ (r - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact h1.const_mul r
  have hg_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ r * t ^ (r - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hr.le (rpow_nonneg (le_of_lt ht) _)
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hf_nn) hf_m hg_int hg_nn
  convert hlc using 1
  refine lintegral_congr fun x => ?_
  congr 1
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  rw [sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
  field_simp [hr.ne']

/-- Integral of `t ^ (r - 3)` on `(0, B]` for `r > 2` and `B ≥ 0`. -/
lemma lintegral_Ioi_indicator_rpow {r B : ℝ} (hr : 2 < r) (hB : 0 ≤ B) :
    ∫⁻ t in Ioi (0 : ℝ),
      (if t ≤ B then ENNReal.ofReal (t ^ (r - 3)) else 0) =
      ENNReal.ofReal (B ^ (r - 2) / (r - 2)) := by
  have hsub : ∀ t : ℝ, (if t ≤ B then ENNReal.ofReal (t ^ (r - 3)) else 0) =
      (Iic B).indicator (fun t => ENNReal.ofReal (t ^ (r - 3))) t := fun t => by
    simp [Set.indicator]
  simp_rw [hsub]
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hinter : Iic B ∩ Ioi (0 : ℝ) = Ioc 0 B := Set.inter_comm _ _
  rw [hinter]
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (r - 3)) volume 0 B :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hnn : ∀ t ∈ Ioc (0 : ℝ) B, 0 ≤ t ^ (r - 3) := fun t ht => rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1
    (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
  congr 1
  rw [← intervalIntegral.integral_of_le hB, integral_rpow (Or.inl (by linarith))]
  have hrm : r - 3 + 1 = r - 2 := by ring
  rw [hrm, Real.zero_rpow (by linarith), sub_zero]

/-- Elementary real interpolation between strong `(1, ∞)` and strong `(2, 2)`
giving strong `(r', r)` for any `2 < r` (where `r' = r / (r - 1)`), on `L² ∩ L^{r'}`. -/
lemma real_interpolation_L1_L2 {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {T : (α → ℂ) → (α → ℂ)} {M r : ℝ} (hM : 0 < M) (hr : 2 < r)
    (hT_m : ∀ g : α → ℂ, AEStronglyMeasurable g μ → AEStronglyMeasurable (T g) μ)
    (hsub : ∀ f₁ f₂ : α → ℂ, MemLp f₁ 2 μ → MemLp f₂ 2 μ →
      ∀ᵐ x ∂μ, ‖T (f₁ + f₂) x‖ ≤ ‖T f₁ x‖ + ‖T f₂ x‖)
    (h1 : ∀ g : α → ℂ, Integrable g μ → MemLp g 2 μ → ∀ᵐ x ∂μ, ‖T g x‖ ≤ M * ∫ y, ‖g y‖ ∂μ)
    (h2 : ∀ g : α → ℂ, MemLp g 2 μ →
      ∫⁻ x, ENNReal.ofReal (‖T g x‖ ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ)
    {f : α → ℂ} (hf_L2 : MemLp f 2 μ)
    (hf_int : Integrable (fun x => ‖f x‖ ^ (r / (r - 1))) μ) :
    ∫⁻ x, ENNReal.ofReal (‖T f x‖ ^ r) ∂μ ≤
      ENNReal.ofReal (4 * r * 2 ^ (r - 2) / (r - 2) * M ^ (r - 2) *
        (∫ x, ‖f x‖ ^ (r / (r - 1)) ∂μ) ^ (r - 1)) := by
  have hf_m : AEStronglyMeasurable f μ := hf_L2.aestronglyMeasurable
  have hTf_m : AEStronglyMeasurable (T f) μ := hT_m f hf_m
  set r' : ℝ := r / (r - 1) with hr'_def
  have hr1 : 0 < r - 1 := by linarith
  have hr2 : 0 < r - 2 := by linarith
  have hr_pos : 0 < r := by linarith
  have hr'_gt1 : 1 < r' := by
    rw [hr'_def, one_lt_div hr1]; linarith
  have hr'_lt2 : r' < 2 := by
    rw [hr'_def, div_lt_iff₀ hr1]; linarith
  have hr'_sub1 : r' - 1 = 1 / (r - 1) := by
    rw [hr'_def]; field_simp [hr1.ne']; ring
  have h1_sub_r' : 1 - r' = -1 / (r - 1) := by
    rw [hr'_def]; field_simp [hr1.ne']; ring
  set A : ℝ := ∫ x, ‖f x‖ ^ r' ∂μ with hA_def
  have hA_nn : 0 ≤ A := integral_nonneg fun x => rpow_nonneg (norm_nonneg _) _
  by_cases hA0 : A = 0
  · have hfn_ae : (fun x => ‖f x‖ ^ r') =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => rpow_nonneg (norm_nonneg _) _) hf_int).mp hA0
    have hf_ae0 : f =ᵐ[μ] 0 := by
      filter_upwards [hfn_ae] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      by_contra hne
      have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr hne
      exact (rpow_pos_of_pos hpos r').ne' hx
    have hf_int1 : Integrable f μ := (integrable_zero α ℂ μ).congr hf_ae0.symm
    have hT0 : ∀ᵐ x ∂μ, ‖T f x‖ = 0 := by
      filter_upwards [h1 f hf_int1 hf_L2] with x hx
      have hint0 : ∫ y, ‖f y‖ ∂μ = 0 := by
        rw [integral_congr_ae (hf_ae0.mono fun y hy => show ‖f y‖ = (0 : ℝ) by simp [hy])]
        exact integral_zero _ _
      rw [hint0, mul_zero] at hx
      exact le_antisymm hx (norm_nonneg _)
    have hzero : ∫⁻ x, ENNReal.ofReal (‖T f x‖ ^ r) ∂μ = 0 := by
      rw [lintegral_eq_zero_iff' (hTf_m.norm.aemeasurable.pow_const r |>.ennreal_ofReal)]
      filter_upwards [hT0] with x hx
      simp [hx, Real.zero_rpow hr_pos.ne']
    rw [hzero]; exact bot_le
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  rw [lintegral_rpow_eq_lintegral_meas_lt μ (fun x => norm_nonneg _) hTf_m.norm.aemeasurable hr_pos]
  let c : ℝ → ℝ := fun t => (2 * M * A / t) ^ (r - 1)
  have hc_pos : ∀ {t : ℝ}, 0 < t → 0 < c t := fun {t} ht =>
    rpow_pos_of_pos (by positivity) _
  have hc_pow : ∀ {t : ℝ}, 0 < t → (c t) ^ (1 - r') * A = t / (2 * M) := by
    intro t ht
    have hbase : 0 < 2 * M * A / t := by positivity
    dsimp only [c]
    rw [← rpow_mul hbase.le, h1_sub_r']
    have hexp : (r - 1) * (-1 / (r - 1)) = -1 := by field_simp [hr1.ne']
    rw [hexp, rpow_neg_one, inv_div]
    field_simp [hM.ne', hA_pos.ne', ht.ne']
  have hmeas_bound : ∀ t ∈ Ioi (0 : ℝ),
      μ {x | t < ‖T f x‖} ≤
        ENNReal.ofReal (4 / t ^ 2) *
          ∫⁻ x, (if ‖f x‖ ≤ c t then ENNReal.ofReal (‖f x‖ ^ 2) else 0) ∂μ := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hct_pos : 0 < c t := hc_pos ht_pos
    let f0 := hf_m.mk f
    have hf0_m : StronglyMeasurable f0 := hf_m.stronglyMeasurable_mk
    have hf0_ae : f =ᵐ[μ] f0 := hf_m.ae_eq_mk
    let S : Set α := {x | c t < ‖f0 x‖}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hf0_m.norm.measurable
    let f₁ : α → ℂ := fun x => if x ∈ S then f x else 0
    let f₂ : α → ℂ := fun x => if x ∈ S then 0 else f x
    have hf_split : f = f₁ + f₂ := by
      ext x; simp only [Pi.add_apply, f₁, f₂]; split_ifs <;> simp
    have hf₁_m : AEStronglyMeasurable f₁ μ := by
      refine (hf_m.indicator hS).congr ?_
      exact Eventually.of_forall fun x => by simp [f₁, Set.indicator]
    have hf₂_m : AEStronglyMeasurable f₂ μ := by
      refine (hf_m.indicator hS.compl).congr ?_
      exact Eventually.of_forall fun x => by simp [f₂, Set.indicator]
    have hf₁_dom : ∀ᵐ x ∂μ, ‖f₁ x‖ ≤ (c t) ^ (1 - r') * ‖f x‖ ^ r' := by
      filter_upwards [hf0_ae] with x hx
      simp only [f₁, S, Set.mem_ofPred_eq, ← hx]
      split_ifs with hlt
      · have h1le : 1 ≤ (‖f x‖ / c t) ^ (r' - 1) :=
          one_le_rpow (by rw [one_le_div hct_pos]; exact hlt.le) (by linarith)
        have hfx_pos : 0 < ‖f x‖ := hct_pos.trans hlt
        rw [div_rpow hfx_pos.le hct_pos.le, one_le_div (rpow_pos_of_pos hct_pos _)] at h1le
        have hmul := mul_le_mul_of_nonneg_left h1le (rpow_nonneg hct_pos.le (1 - r'))
        rw [← rpow_add hct_pos, show (1 - r') + (r' - 1) = 0 by ring, rpow_zero] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul hfx_pos.le
        rw [mul_one] at hmul2
        calc ‖f x‖ ≤ ‖f x‖ * ((c t) ^ (1 - r') * ‖f x‖ ^ (r' - 1)) := hmul2
          _ = (c t) ^ (1 - r') * (‖f x‖ ^ (1 : ℝ) * ‖f x‖ ^ (r' - 1)) := by
              rw [rpow_one]; ring
          _ = (c t) ^ (1 - r') * ‖f x‖ ^ r' := by
              rw [← rpow_add hfx_pos, show (1 : ℝ) + (r' - 1) = r' by ring]
      · rw [norm_zero]; exact mul_nonneg (rpow_nonneg hct_pos.le _) (rpow_nonneg (norm_nonneg _) _)
    have hf₁_int : Integrable f₁ μ :=
      (hf_int.const_mul ((c t) ^ (1 - r'))).mono' hf₁_m hf₁_dom
    have hf₁_int_le : M * ∫ y, ‖f₁ y‖ ∂μ ≤ t / 2 := by
      have hint_le : ∫ y, ‖f₁ y‖ ∂μ ≤ (c t) ^ (1 - r') * A := by
        calc ∫ y, ‖f₁ y‖ ∂μ ≤ ∫ y, (c t) ^ (1 - r') * ‖f y‖ ^ r' ∂μ :=
              integral_mono_ae hf₁_int.norm (hf_int.const_mul _) hf₁_dom
          _ = (c t) ^ (1 - r') * A := integral_const_mul _ _
      calc M * ∫ y, ‖f₁ y‖ ∂μ ≤ M * ((c t) ^ (1 - r') * A) :=
            mul_le_mul_of_nonneg_left hint_le hM.le
        _ = M * (t / (2 * M)) := by rw [hc_pow ht_pos]
        _ = t / 2 := by field_simp [hM.ne']
    have hf₂_dom : ∀ᵐ x ∂μ, ‖f₂ x‖ ^ 2 ≤ (c t) ^ (2 - r') * ‖f x‖ ^ r' := by
      filter_upwards [hf0_ae] with x hx
      simp only [f₂, S, Set.mem_ofPred_eq, ← hx]
      split_ifs with hlt
      · rw [norm_zero, zero_pow (by norm_num)]
        exact mul_nonneg (rpow_nonneg hct_pos.le _) (rpow_nonneg (norm_nonneg _) _)
      · push Not at hlt
        by_cases hfx0 : ‖f x‖ = 0
        · rw [hfx0, zero_pow (by norm_num), Real.zero_rpow (by linarith), mul_zero]
        · have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx0)
          have hpow : ‖f x‖ ^ (2 - r') ≤ (c t) ^ (2 - r') :=
            rpow_le_rpow hfx_pos.le hlt (by linarith)
          calc ‖f x‖ ^ 2 = ‖f x‖ ^ (2 : ℝ) := (rpow_natCast _ 2).symm
            _ = ‖f x‖ ^ (2 - r') * ‖f x‖ ^ r' := by
                rw [← rpow_add hfx_pos, show (2 - r') + r' = 2 by ring]
            _ ≤ (c t) ^ (2 - r') * ‖f x‖ ^ r' :=
                mul_le_mul_of_nonneg_right hpow (rpow_nonneg hfx_pos.le _)
    have hf₂_int : Integrable (fun x => ‖f₂ x‖ ^ 2) μ := by
      refine (hf_int.const_mul ((c t) ^ (2 - r'))).mono' ?_ ?_
      · exact (hf₂_m.norm.pow 2)
      · filter_upwards [hf₂_dom] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx
    have hf₁_L2 : MemLp f₁ 2 μ := by
      refine (hf_L2.indicator hS).ae_eq ?_
      exact Eventually.of_forall fun x => by simp [f₁, Set.indicator]
    have hf₂_L2 : MemLp f₂ 2 μ := by
      refine (hf_L2.indicator hS.compl).ae_eq ?_
      exact Eventually.of_forall fun x => by simp [f₂, Set.indicator]
    have hae_sub : ∀ᵐ x ∂μ, t < ‖T f x‖ → (t / 2) ^ 2 ≤ ‖T f₂ x‖ ^ 2 := by
      filter_upwards [hsub f₁ f₂ hf₁_L2 hf₂_L2, h1 f₁ hf₁_int hf₁_L2] with x htr hT1 hlt
      rw [← hf_split] at htr
      have hT1' : ‖T f₁ x‖ ≤ t / 2 := hT1.trans hf₁_int_le
      have hT2 : t / 2 ≤ ‖T f₂ x‖ := by linarith
      exact pow_le_pow_left₀ (by linarith) hT2 2
    have hμ_le : μ {x | t < ‖T f x‖} ≤ μ {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖T f₂ x‖ ^ 2)} := by
      apply measure_mono_ae
      filter_upwards [hae_sub] with x hx hlt
      exact ENNReal.ofReal_le_ofReal (hx hlt)
    have hmarkov : ENNReal.ofReal ((t / 2) ^ 2) *
        μ {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖T f₂ x‖ ^ 2)} ≤
        ∫⁻ x, ENNReal.ofReal (‖T f₂ x‖ ^ 2) ∂μ :=
      mul_meas_ge_le_lintegral₀ ((hT_m f₂ hf₂_m).norm.pow 2 |>.aemeasurable.ennreal_ofReal) _
    have h4t : ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal ((t / 2) ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have h1 : (4 / t ^ 2) * (t / 2) ^ 2 = 1 := by field_simp [ht_pos.ne']; norm_num
      rw [h1, ENNReal.ofReal_one]
    have hstep1 : μ {x | t < ‖T f x‖} ≤
        ENNReal.ofReal (4 / t ^ 2) * ∫⁻ x, ENNReal.ofReal (‖f₂ x‖ ^ 2) ∂μ := by
      calc μ {x | t < ‖T f x‖}
          ≤ μ {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖T f₂ x‖ ^ 2)} := hμ_le
        _ = 1 * μ {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖T f₂ x‖ ^ 2)} := (one_mul _).symm
        _ = ENNReal.ofReal (4 / t ^ 2) * (ENNReal.ofReal ((t / 2) ^ 2) *
              μ {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖T f₂ x‖ ^ 2)}) := by
              rw [← mul_assoc, h4t]
        _ ≤ ENNReal.ofReal (4 / t ^ 2) * ∫⁻ x, ENNReal.ofReal (‖T f₂ x‖ ^ 2) ∂μ :=
              mul_le_mul' le_rfl hmarkov
        _ ≤ ENNReal.ofReal (4 / t ^ 2) * ∫⁻ x, ENNReal.ofReal (‖f₂ x‖ ^ 2) ∂μ :=
              mul_le_mul' le_rfl (h2 f₂ hf₂_L2)
    refine hstep1.trans (mul_le_mul' le_rfl (le_of_eq (lintegral_congr_ae ?_)))
    filter_upwards [hf0_ae] with x hx
    simp only [f₂, S, Set.mem_ofPred_eq, ← hx]
    by_cases hle : ‖f x‖ ≤ c t
    · rw [if_neg (not_lt.mpr hle), if_pos hle]
    · rw [if_pos (lt_of_not_ge hle), if_neg hle, norm_zero, zero_pow (by norm_num), ENNReal.ofReal_zero]
  let f0 := hf_m.mk f
  have hf0_m : StronglyMeasurable f0 := hf_m.stronglyMeasurable_mk
  have hf0_ae : f =ᵐ[μ] f0 := hf_m.ae_eq_mk
  have h1_step : ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖T f x‖} * ENNReal.ofReal (r * t ^ (r - 1)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
        (if ‖f0 x‖ ≤ c t then ENNReal.ofReal (4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2) else 0) ∂μ := by
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht => ?_)
    have ht_pos : 0 < t := ht
    have hm := hmeas_bound t ht
    have hmul : μ {x | t < ‖T f x‖} * ENNReal.ofReal (r * t ^ (r - 1)) ≤
        (ENNReal.ofReal (4 / t ^ 2) *
          ∫⁻ x, (if ‖f x‖ ≤ c t then ENNReal.ofReal (‖f x‖ ^ 2) else 0) ∂μ) *
        ENNReal.ofReal (r * t ^ (r - 1)) := by gcongr
    refine hmul.trans_eq ?_
    rw [mul_comm (ENNReal.ofReal (4 / t ^ 2)), mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), mul_comm _ (ENNReal.ofReal _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hf0_ae] with x hx
    rw [hx]
    split_ifs
    · rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : t ^ (r - 1) / t ^ 2 = t ^ (r - 3) := by
        rw [← rpow_natCast t 2, ← rpow_sub ht_pos]
        congr 1; ring
      calc (4 / t ^ 2 * (r * t ^ (r - 1))) * ‖f0 x‖ ^ 2
          = 4 * r * (t ^ (r - 1) / t ^ 2) * ‖f0 x‖ ^ 2 := by ring
        _ = 4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2 := by rw [hpow]
    · simp
  refine h1_step.trans ?_
  have hmeas_prod : Measurable (fun p : ℝ × α =>
      if ‖f0 p.2‖ ≤ c p.1 then ENNReal.ofReal (4 * r * p.1 ^ (r - 3) * ‖f0 p.2‖ ^ 2) else 0) := by
    have hc_m : Measurable c :=
      ((measurable_const.div measurable_id).pow_const (r - 1))
    have hset : MeasurableSet {p : ℝ × α | ‖f0 p.2‖ ≤ c p.1} :=
      measurableSet_le (hf0_m.norm.measurable.comp measurable_snd) (hc_m.comp measurable_fst)
    have hval : Measurable (fun p : ℝ × α =>
        ENNReal.ofReal (4 * r * p.1 ^ (r - 3) * ‖f0 p.2‖ ^ 2)) :=
      (((measurable_const.mul (measurable_fst.pow_const (r - 3))).mul
        ((hf0_m.norm.measurable.comp measurable_snd).pow_const 2))).ennreal_ofReal
    exact hval.ite hset measurable_const
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have hinner : ∀ x : α,
      ∫⁻ t in Ioi (0 : ℝ),
        (if ‖f0 x‖ ≤ c t then ENNReal.ofReal (4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2) else 0) =
      ENNReal.ofReal (4 * r / (r - 2) * (2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ r') := by
    intro x
    by_cases hx0 : ‖f0 x‖ = 0
    · simp [hx0, Real.zero_rpow (show r' ≠ 0 by linarith)]
    have hx_pos : 0 < ‖f0 x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    set B : ℝ := 2 * M * A * ‖f0 x‖ ^ (1 - r') with hB_def
    have hB_pos : 0 < B := by positivity
    have hiff : ∀ t ∈ Ioi (0 : ℝ), (‖f0 x‖ ≤ c t ↔ t ≤ B) := by
      intro t ht
      have ht_pos : 0 < t := ht
      dsimp only [c, B]
      constructor
      · intro hle
        have h1 := rpow_le_rpow hx_pos.le hle (inv_nonneg.mpr hr1.le)
        rw [← rpow_mul (by positivity), mul_inv_cancel₀ hr1.ne', rpow_one] at h1
        rw [le_div_iff₀ ht_pos] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (rpow_nonneg hx_pos.le (-1 / (r - 1)))
        rw [mul_right_comm, ← rpow_add hx_pos, show (r - 1)⁻¹ + -1 / (r - 1) = 0 by field_simp [hr1.ne']; ring,
          rpow_zero, one_mul] at h2
        simpa [h1_sub_r'] using h2
      · intro hle
        have h1 : ‖f0 x‖ ^ (1 / (r - 1)) ≤ 2 * M * A / t := by
          rw [le_div_iff₀ ht_pos]
          have h2 := mul_le_mul_of_nonneg_right hle (rpow_nonneg hx_pos.le (1 / (r - 1)))
          rw [mul_assoc, ← rpow_add hx_pos, h1_sub_r',
            show -1 / (r - 1) + 1 / (r - 1) = 0 by ring, rpow_zero, mul_one] at h2
          linarith [mul_comm t (‖f0 x‖ ^ (1 / (r - 1)))]
        have h2 := rpow_le_rpow (rpow_nonneg hx_pos.le _) h1 hr1.le
        rw [← rpow_mul hx_pos.le, one_div_mul_cancel hr1.ne', rpow_one] at h2
        exact h2
    have hcongr : ∫⁻ t in Ioi (0 : ℝ),
        (if ‖f0 x‖ ≤ c t then ENNReal.ofReal (4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2) else 0) =
        ENNReal.ofReal (4 * r * ‖f0 x‖ ^ 2) *
          ∫⁻ t in Ioi (0 : ℝ), (if t ≤ B then ENNReal.ofReal (t ^ (r - 3)) else 0) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [hiff t ht]
      by_cases hle : t ≤ B
      · rw [if_pos hle, if_pos hle, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · rw [if_neg hle, if_neg hle, mul_zero]
    rw [hcongr, lintegral_Ioi_indicator_rpow hr hB_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hB_def, mul_rpow (by positivity) (rpow_nonneg hx_pos.le _), ← rpow_mul hx_pos.le]
    have hexp : 2 + (1 - r') * (r - 2) = r' := by
      rw [hr'_def]; field_simp [hr1.ne']; ring
    calc 4 * r * ‖f0 x‖ ^ 2 * ((2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ ((1 - r') * (r - 2)) / (r - 2))
        = 4 * r / (r - 2) * (2 * M * A) ^ (r - 2) *
          (‖f0 x‖ ^ 2 * ‖f0 x‖ ^ ((1 - r') * (r - 2))) := by ring
      _ = 4 * r / (r - 2) * (2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ r' := by
          rw [← rpow_natCast ‖f0 x‖ 2, ← rpow_add hx_pos, show ((2 : ℕ) : ℝ) + (1 - r') * (r - 2) = r' by
            norm_num; exact hexp]
  simp_rw [hinner]
  have hconst_out : ∫⁻ x, ENNReal.ofReal (4 * r / (r - 2) * (2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ r') ∂μ =
      ENNReal.ofReal (4 * r / (r - 2) * (2 * M * A) ^ (r - 2)) *
        ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ r') ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hf0_ae] with x hx
    rw [hx, ← ENNReal.ofReal_mul (by positivity)]
  rw [hconst_out, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (Eventually.of_forall fun x => rpow_nonneg (norm_nonneg _) _),
    ← hA_def, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  rw [mul_rpow (by positivity) hA_pos.le, mul_rpow (by norm_num) hM.le]
  have hApow : A ^ (r - 2) * A = A ^ (r - 1) := by
    calc A ^ (r - 2) * A = A ^ (r - 2) * A ^ (1 : ℝ) := by rw [rpow_one]
      _ = A ^ ((r - 2) + 1) := (rpow_add hA_pos _ _).symm
      _ = A ^ (r - 1) := by congr 1; ring
  calc 4 * r / (r - 2) * (2 ^ (r - 2) * M ^ (r - 2) * A ^ (r - 2)) * A
      = 4 * r * 2 ^ (r - 2) / (r - 2) * M ^ (r - 2) * (A ^ (r - 2) * A) := by ring
    _ = 4 * r * 2 ^ (r - 2) / (r - 2) * M ^ (r - 2) * A ^ (r - 1) := by rw [hApow]

end RealInterpolation

section HardyLittlewoodSobolev1D

/-- 1D Riesz potential in `ℝ≥0∞` for `α ∈ (0, 1)`. -/
noncomputable def riesz1D (α : ℝ) (g : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (|t - s| ^ (-α)) * g s

lemma measurable_riesz1D (α : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (riesz1D α g) := by
  unfold riesz1D
  have h1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|p.1 - p.2| ^ (-α)) * g p.2) :=
    ((((measurable_fst.sub measurable_snd).abs.pow_const (-α)).ennreal_ofReal).mul
      (hg.comp measurable_snd))
  exact h1.lintegral_prod_right'

/-- Local kernel integral: `∫⁻ u in |u| ≤ R, |u|^{-α} = 2 / (1 - α) * R ^ (1 - α)`. -/
lemma lintegral_abs_rpow_le {α R : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∫⁻ u : ℝ, (if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0) =
      ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) := by
  have hsub : ∀ u : ℝ, (if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0) =
      (Icc (-R) R).indicator (fun u => ENNReal.ofReal (|u| ^ (-α))) u := fun u => by
    simp [Set.indicator, abs_le]
  simp_rw [hsub]
  rw [lintegral_indicator measurableSet_Icc]
  have hsplit : ∫⁻ u in Icc (-R) R, ENNReal.ofReal (|u| ^ (-α)) =
      (∫⁻ u in Ioc (-R) 0, ENNReal.ofReal (|u| ^ (-α))) +
      (∫⁻ u in Ioc 0 R, ENNReal.ofReal (|u| ^ (-α))) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hR.le) hR.le]
  rw [hsplit]
  have hpos_int : ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) =
      ENNReal.ofReal (R ^ (1 - α) / (1 - α)) := by
    have hcongr : ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) =
        ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (u ^ (-α)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [abs_of_pos hu.1]
    rw [hcongr]
    have hint : IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => rpow_nonneg hu.1.le _)]
    congr 1
    rw [← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith))]
    rw [show -α + 1 = 1 - α by ring, Real.zero_rpow (by linarith), sub_zero]
  have hneg_int : ∫⁻ u in Ioc (-R) 0, ENNReal.ofReal (|u| ^ (-α)) =
      ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) := by
    have h1 : ∫⁻ u in Ioc (-R) 0, ENNReal.ofReal (|u| ^ (-α)) =
        ∫⁻ u in Ioo (-R) 0, ENNReal.ofReal (|u| ^ (-α)) := by
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
    have h2 : ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) =
        ∫⁻ u in Ioo (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) := by
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
    rw [h1, h2, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun u => ?_
    simp only [Set.indicator, Set.mem_Ioo, abs_neg]
    by_cases h : 0 < u ∧ u < R
    · rw [if_pos ⟨by linarith, by linarith⟩, if_pos h]
    · have h' : ¬(-R < -u ∧ -u < 0) := fun ⟨ha, hb⟩ => h ⟨by linarith, by linarith⟩
      rw [if_neg h', if_neg h]
  rw [hneg_int, hpos_int, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Outer kernel integral: `∫⁻ u in |u| > R, |u| ^ (-β) = 2 / (β - 1) * R ^ (1 - β)` for `β > 1`. -/
lemma lintegral_abs_rpow_gt {β R : ℝ} (hβ : 1 < β) (hR : 0 < R) :
    ∫⁻ u : ℝ, (if R < |u| then ENNReal.ofReal (|u| ^ (-β)) else 0) =
      ENNReal.ofReal (2 / (β - 1) * R ^ (1 - β)) := by
  have hsub : ∀ u : ℝ, (if R < |u| then ENNReal.ofReal (|u| ^ (-β)) else 0) =
      (Iio (-R) ∪ Ioi R).indicator (fun u => ENNReal.ofReal (|u| ^ (-β))) u := fun u => by
    simp only [Set.indicator, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    by_cases h : R < u ∨ R < -u
    · have h' : u < -R ∨ R < u := by rcases h with h1 | h2; exact Or.inr h1; exact Or.inl (by linarith)
      rw [if_pos h, if_pos h']
    · have h' : ¬(u < -R ∨ R < u) := by
        rintro (h1 | h2)
        · exact h (Or.inr (by linarith))
        · exact h (Or.inl h2)
      rw [if_neg h, if_neg h']
  simp_rw [hsub]
  rw [lintegral_indicator (measurableSet_Iio.union measurableSet_Ioi),
    lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun u hu1 hu2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at hu1 hu2; linarith)]
  have hpos : ∫⁻ u in Ioi R, ENNReal.ofReal (|u| ^ (-β)) =
      ENNReal.ofReal (R ^ (1 - β) / (β - 1)) := by
    have hcongr : ∫⁻ u in Ioi R, ENNReal.ofReal (|u| ^ (-β)) =
        ∫⁻ u in Ioi R, ENNReal.ofReal (u ^ (-β)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos (hR.trans hu)]
    rw [hcongr]
    have hint : IntegrableOn (fun u : ℝ => u ^ (-β)) (Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hR
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => rpow_nonneg (hR.trans hu).le _)]
    congr 1
    rw [integral_Ioi_rpow_of_lt (by linarith) hR]
    rw [show -β + 1 = 1 - β by ring]
    field_simp [show β - 1 ≠ 0 by linarith, show 1 - β ≠ 0 by linarith]
    ring
  have hneg : ∫⁻ u in Iio (-R), ENNReal.ofReal (|u| ^ (-β)) =
      ∫⁻ u in Ioi R, ENNReal.ofReal (|u| ^ (-β)) := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun u => ?_
    simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi, abs_neg]
    by_cases h : R < u
    · rw [if_pos (by linarith), if_pos h]
    · rw [if_neg (by linarith), if_neg h]
  rw [hneg, hpos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Young's convolution inequality `L¹ * L^p → L^p` in `ℝ≥0∞` for `1 ≤ p`. -/
lemma young_L1_Lp_ennreal {K g : ℝ → ℝ≥0∞} (hK : Measurable K) (hg : Measurable g)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ t, (∫⁻ s, K (t - s) * g s) ^ p ≤ (∫⁻ u, K u) ^ p * ∫⁻ s, (g s) ^ p := by
  by_cases hp1 : p = 1
  · subst hp1
    simp only [ENNReal.rpow_one]
    have hm : Measurable (fun p : ℝ × ℝ => K (p.1 - p.2) * g p.2) :=
      (hK.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hshift : ∀ s : ℝ, ∫⁻ t, K (t - s) * g s = (∫⁻ u, K u) * g s := fun s => by
      have hm_s : Measurable (fun t : ℝ => K (t - s)) := hK.comp (measurable_id.sub measurable_const)
      rw [lintegral_mul_const _ hm_s, lintegral_sub_right_eq_self K s]
    simp_rw [hshift]
    rw [lintegral_const_mul _ hg]
  have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  set p' : ℝ := p / (p - 1)
  have hp_conj : p.HolderConjugate p' := Real.holderConjugate_iff.mpr ⟨hp_gt1, by
    dsimp only [p']; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  have hpoint : ∀ t : ℝ,
      (∫⁻ s, K (t - s) * g s) ^ p ≤
        (∫⁻ u, K u) ^ (p - 1) * ∫⁻ s, K (t - s) * (g s) ^ p := by
    intro t
    have hsplit : ∀ s : ℝ, K (t - s) * g s =
        (K (t - s) ^ (1 / p')) * (K (t - s) ^ (1 / p) * g s) := fun s => by
      rw [← mul_assoc]
      congr 1
      have hp'_pos : 0 < p' := hp_conj.symm.pos
      have hadd : K (t - s) ^ (1 / p' + 1 / p) = K (t - s) ^ (1 / p') * K (t - s) ^ (1 / p) :=
        ENNReal.rpow_add_of_nonneg (x := K (t - s)) (1 / p') (1 / p) (by positivity) (by positivity)
      rw [← hadd, show 1 / p' + 1 / p = 1 by
          rw [add_comm, one_div, one_div]; exact hp_conj.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    simp_rw [hsplit]
    have hm1 : AEMeasurable (fun s => K (t - s) ^ (1 / p')) volume :=
      ((hK.comp (measurable_const.sub measurable_id)).pow_const _).aemeasurable
    have hm2 : AEMeasurable (fun s => K (t - s) ^ (1 / p) * g s) volume :=
      (((hK.comp (measurable_const.sub measurable_id)).pow_const _).mul hg).aemeasurable
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp_conj.symm hm1 hm2
    have hH' := ENNReal.rpow_le_rpow hH (by linarith : 0 ≤ p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)] at hH'
    have h1 : ((∫⁻ s, (K (t - s) ^ (1 / p')) ^ p') ^ (1 / p')) ^ p =
        (∫⁻ u, K u) ^ (p - 1) := by
      have hp'_pos : 0 < p' := hp_conj.symm.pos
      have hp'_ne : p' ≠ 0 := hp'_pos.ne'
      have hpow : ∀ s, (K (t - s) ^ (1 / p')) ^ p' = K (t - s) := fun s => by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp'_ne, ENNReal.rpow_one]
      simp_rw [hpow]
      rw [lintegral_sub_left_eq_self K t, ← ENNReal.rpow_mul]
      congr 1
      dsimp only [p']; field_simp [show p - 1 ≠ 0 by linarith, show p ≠ 0 by linarith]
    have h2 : ((∫⁻ s, (K (t - s) ^ (1 / p) * g s) ^ p) ^ (1 / p)) ^ p =
        ∫⁻ s, K (t - s) * (g s) ^ p := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
      refine lintegral_congr fun s => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by linarith), ENNReal.rpow_one]
    rw [h1, h2] at hH'
    exact hH'
  calc ∫⁻ t, (∫⁻ s, K (t - s) * g s) ^ p
      ≤ ∫⁻ t, (∫⁻ u, K u) ^ (p - 1) * ∫⁻ s, K (t - s) * (g s) ^ p := lintegral_mono hpoint
    _ = (∫⁻ u, K u) ^ (p - 1) * ∫⁻ t, ∫⁻ s, K (t - s) * (g s) ^ p := by
        rw [lintegral_const_mul _]
        exact ((hK.comp (measurable_fst.sub measurable_snd)).mul
          ((hg.pow_const p).comp measurable_snd)).lintegral_prod_right'
    _ = (∫⁻ u, K u) ^ (p - 1) * ((∫⁻ u, K u) * ∫⁻ s, (g s) ^ p) := by
        congr 1
        have hm : Measurable (fun q : ℝ × ℝ => K (q.1 - q.2) * (g q.2) ^ p) :=
          (hK.comp (measurable_fst.sub measurable_snd)).mul ((hg.pow_const p).comp measurable_snd)
        rw [lintegral_lintegral_swap hm.aemeasurable]
        have hshift : ∀ s : ℝ, ∫⁻ t, K (t - s) * (g s) ^ p = (∫⁻ u, K u) * (g s) ^ p := fun s => by
          have hm_s : Measurable (fun t : ℝ => K (t - s)) := hK.comp (measurable_id.sub measurable_const)
          rw [lintegral_mul_const _ hm_s, lintegral_sub_right_eq_self K s]
        simp_rw [hshift]
        rw [lintegral_const_mul _ (hg.pow_const p)]
    _ = (∫⁻ u, K u) ^ p * ∫⁻ s, (g s) ^ p := by
        rw [← mul_assoc]
        congr 1
        have hadd : (∫⁻ u, K u) ^ ((p - 1) + 1) = (∫⁻ u, K u) ^ (p - 1) * (∫⁻ u, K u) ^ (1 : ℝ) :=
          ENNReal.rpow_add_of_nonneg (x := ∫⁻ u, K u) (p - 1) 1 (by linarith) zero_le_one
        rw [show (∫⁻ u, K u) ^ p = (∫⁻ u, K u) ^ ((p - 1) + 1) by rw [sub_add_cancel],
          hadd, ENNReal.rpow_one]

/-- Weak-type `(1, q / 2)` bound for `riesz1D (2 / q)` (`q > 2`). -/
lemma riesz1D_weak_one {q : ℝ} (hq : 2 < q) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {M : ℝ} (hM : 0 < M) (hg1 : ∫⁻ s, g s ≤ ENNReal.ofReal M) {lam : ℝ} (hlam : 0 < lam) :
    volume {t : ℝ | ENNReal.ofReal lam < riesz1D (2 / q) g t} ≤
      ENNReal.ofReal (4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * (M / lam) ^ (q / 2)) := by
  set α : ℝ := 2 / q with hα_def
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [hα_def, div_lt_one (by linarith)]; linarith
  set R : ℝ := (2 * M / lam) ^ (q / 2) with hR_def
  have hR_pos : 0 < R := by positivity
  let K₁ : ℝ → ℝ≥0∞ := fun u => if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0
  let K₂ : ℝ → ℝ≥0∞ := fun u => if R < |u| then ENNReal.ofReal (|u| ^ (-α)) else 0
  have hK₁_m : Measurable K₁ :=
    (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
      (measurableSet_le measurable_id.abs measurable_const) measurable_const
  have hsplit : ∀ t : ℝ, riesz1D α g t = (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) := by
    intro t
    have hm1 : Measurable (fun s : ℝ => K₁ (t - s) * g s) :=
      (hK₁_m.comp (measurable_const.sub measurable_id)).mul hg
    rw [riesz1D, ← lintegral_add_left hm1]
    refine lintegral_congr fun s => ?_
    simp only [K₁, K₂]
    by_cases hle : |t - s| ≤ R
    · rw [if_pos hle, if_neg (not_lt.mpr hle), zero_mul, add_zero]
    · rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_mul, zero_add]
  have houter : ∀ t : ℝ, ∫⁻ s, K₂ (t - s) * g s ≤ ENNReal.ofReal (lam / 2) := by
    intro t
    have hK₂_le : ∀ s, K₂ (t - s) ≤ ENNReal.ofReal (R ^ (-α)) := fun s => by
      simp only [K₂]
      split_ifs with hgt
      · exact ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos hR_pos hgt.le (by linarith))
      · exact bot_le
    calc ∫⁻ s, K₂ (t - s) * g s
        ≤ ∫⁻ s, ENNReal.ofReal (R ^ (-α)) * g s := lintegral_mono fun s => mul_le_mul' (hK₂_le s) le_rfl
      _ = ENNReal.ofReal (R ^ (-α)) * ∫⁻ s, g s := lintegral_const_mul _ hg
      _ ≤ ENNReal.ofReal (R ^ (-α)) * ENNReal.ofReal M := mul_le_mul' le_rfl hg1
      _ = ENNReal.ofReal (R ^ (-α) * M) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (lam / 2) := by
          congr 1
          rw [hR_def, ← rpow_mul (by positivity), hα_def]
          have hexp : q / 2 * -(2 / q) = -1 := by field_simp [show q ≠ 0 by linarith]
          rw [hexp, rpow_neg_one, inv_div]
          field_simp [hM.ne', hlam.ne']
  have hsub_set : {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ⊆
      {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [hsplit t] at ht
    by_contra hlt
    push Not at hlt
    have hsum : (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) ≤
        ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) := add_le_add hlt.le (houter t)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
    exact not_le.mpr ht hsum
  have hm_conv : Measurable (fun t => ∫⁻ s, K₁ (t - s) * g s) :=
    ((hK₁_m.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).lintegral_prod_right'
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume) hm_conv.aemeasurable (ENNReal.ofReal (lam / 2))
  have hyoung := young_L1_Lp_ennreal hK₁_m hg le_rfl
  simp only [ENNReal.rpow_one] at hyoung
  have hK₁_int : ∫⁻ u, K₁ u = ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) :=
    lintegral_abs_rpow_le hα0 hα1 hR_pos
  have hinv : ENNReal.ofReal (2 / lam) * ENNReal.ofReal (lam / 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have h1 : 2 / lam * (lam / 2) = 1 := by field_simp [hlam.ne']
    rw [h1, ENNReal.ofReal_one]
  calc volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t}
      ≤ volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := measure_mono hsub_set
    _ = ENNReal.ofReal (2 / lam) * (ENNReal.ofReal (lam / 2) *
          volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s}) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (2 / lam) * ∫⁻ t, ∫⁻ s, K₁ (t - s) * g s := mul_le_mul' le_rfl hmarkov
    _ ≤ ENNReal.ofReal (2 / lam) * ((∫⁻ u, K₁ u) * ∫⁻ s, g s) := mul_le_mul' le_rfl hyoung
    _ ≤ ENNReal.ofReal (2 / lam) * (ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) * ENNReal.ofReal M) := by
          rw [hK₁_int]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hg1)
    _ = ENNReal.ofReal (4 * 2 ^ (q / 2 - 1) / (1 - α) * (M / lam) ^ (q / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hR_def, ← rpow_mul (by positivity), hα_def]
          have hexp : q / 2 * (1 - 2 / q) = q / 2 - 1 := by field_simp [show q ≠ 0 by linarith]
          rw [hexp, mul_div_assoc, mul_rpow (by norm_num) (by positivity)]
          have hpow : (M / lam) ^ (q / 2 - 1) * (M / lam) = (M / lam) ^ (q / 2) := by
            calc (M / lam) ^ (q / 2 - 1) * (M / lam)
                = (M / lam) ^ (q / 2 - 1) * (M / lam) ^ (1 : ℝ) := by rw [rpow_one]
              _ = (M / lam) ^ (q / 2) := by rw [← rpow_add (by positivity), sub_add_cancel]
          calc 2 / lam * (2 / (1 - 2 / q) * (2 ^ (q / 2 - 1) * (M / lam) ^ (q / 2 - 1)) * M)
              = 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * ((M / lam) ^ (q / 2 - 1) * (M / lam)) := by ring
            _ = 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * (M / lam) ^ (q / 2) := by rw [hpow]

/-- Layer-cake formula directly in `ℝ≥0∞` for `q > 0`. -/
lemma lintegral_rpow_eq_lintegral_meas_lt_ennreal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {F : α → ℝ≥0∞} (hF : Measurable F) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, (F x) ^ q ∂μ =
      ∫⁻ lam in Ioi (0 : ℝ), μ {x | ENNReal.ofReal lam < F x} *
        ENNReal.ofReal (q * lam ^ (q - 1)) := by
  have hpoint : ∀ y : ℝ≥0∞,
      y ^ q = ∫⁻ lam in Ioi (0 : ℝ),
        (if ENNReal.ofReal lam < y then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) := by
    intro y
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · rw [ENNReal.top_rpow_of_pos hq]
      have hall : ∀ lam ∈ Ioi (0 : ℝ),
          (if ENNReal.ofReal lam < (⊤ : ℝ≥0∞) then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) =
          ENNReal.ofReal (q * lam ^ (q - 1)) := fun lam _ => if_pos ENNReal.ofReal_lt_top
      rw [setLIntegral_congr_fun measurableSet_Ioi hall]
      symm; rw [eq_top_iff]
      refine le_of_forall_lt fun c hc => ?_
      rcases lt_or_ge c ⊤ with hc_top | _
      · set B : ℝ := (c.toReal + 1) ^ (1 / q) + 1
        have hB_pos : 0 < B := by positivity
        have hle : ∫⁻ lam in Ioc (0 : ℝ) B, ENNReal.ofReal (q * lam ^ (q - 1)) ≤
            ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (q * lam ^ (q - 1)) :=
          lintegral_mono_set Ioc_subset_Ioi_self
        have hint : IntervalIntegrable (fun s : ℝ => q * s ^ (q - 1)) volume 0 B :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul q
        have hval : ∫⁻ lam in Ioc (0 : ℝ) B, ENNReal.ofReal (q * lam ^ (q - 1)) =
            ENNReal.ofReal (B ^ q) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint.1
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
              mul_nonneg hq.le (rpow_nonneg hs.1.le _))]
          congr 1
          rw [← intervalIntegral.integral_of_le hB_pos.le, intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
          field_simp [hq.ne']
        have hlt : c < ENNReal.ofReal (B ^ q) := by
          rw [← ENNReal.ofReal_toReal hc_top.ne]
          apply ENNReal.ofReal_lt_ofReal_iff (rpow_pos_of_pos hB_pos q) |>.mpr
          have h1 : (c.toReal + 1) ^ (1 / q) < B := by dsimp [B]; linarith
          have h2 : c.toReal + 1 < B ^ q := by
            calc c.toReal + 1 = ((c.toReal + 1) ^ (1 / q)) ^ q := by
                  rw [← rpow_mul (by positivity), one_div_mul_cancel hq.ne', rpow_one]
              _ < B ^ q := rpow_lt_rpow (by positivity) h1 hq
          linarith
        exact hlt.trans_le (hval ▸ hle)
      · exact False.elim (not_lt.mpr (le_refl ⊤) (lt_of_le_of_lt (by assumption) hc))
    · set a : ℝ := y.toReal
      have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
      have hy_eq : y = ENNReal.ofReal a := (ENNReal.ofReal_toReal hy_top).symm
      rw [hy_eq, ENNReal.ofReal_rpow_of_nonneg ha_nn hq.le]
      have hsub : ∀ lam ∈ Ioi (0 : ℝ),
          (if ENNReal.ofReal lam < ENNReal.ofReal a then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) =
          (Iio a).indicator (fun lam => ENNReal.ofReal (q * lam ^ (q - 1))) lam := fun lam hlam => by
        simp only [Set.indicator, Set.mem_Iio]
        have hiff : ENNReal.ofReal lam < ENNReal.ofReal a ↔ lam < a := by
          constructor
          · intro h
            by_contra hge
            push Not at hge
            exact not_le.mpr h (ENNReal.ofReal_le_ofReal hge)
          · intro h
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hlam h)).mpr h
        simp only [hiff]
      rw [setLIntegral_congr_fun measurableSet_Ioi hsub,
        lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      have hinter : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := Set.inter_comm _ _
      rw [hinter, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
      have hint : IntervalIntegrable (fun s : ℝ => q * s ^ (q - 1)) volume 0 a :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul q
      rw [← ofReal_integral_eq_lintegral_ofReal hint.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
          mul_nonneg hq.le (rpow_nonneg hs.1.le _))]
      congr 1
      rw [← intervalIntegral.integral_of_le ha_nn, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
      field_simp [hq.ne']
  have hmeas_prod : Measurable (fun p : α × ℝ =>
      if ENNReal.ofReal p.2 < F p.1 then ENNReal.ofReal (q * p.2 ^ (q - 1)) else 0) := by
    have hset : MeasurableSet {p : α × ℝ | ENNReal.ofReal p.2 < F p.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hF.comp measurable_fst)
    have hval : Measurable (fun p : α × ℝ => ENNReal.ofReal (q * p.2 ^ (q - 1))) :=
      ((measurable_const.mul (measurable_snd.pow_const (q - 1))).ennreal_ofReal)
    exact hval.ite hset measurable_const
  calc ∫⁻ x, (F x) ^ q ∂μ
      = ∫⁻ x, (∫⁻ lam in Ioi (0 : ℝ),
          if ENNReal.ofReal lam < F x then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) ∂μ :=
          lintegral_congr fun x => hpoint (F x)
    _ = ∫⁻ lam in Ioi (0 : ℝ), (∫⁻ x,
          (if ENNReal.ofReal lam < F x then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) ∂μ) :=
          lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ))) hmeas_prod.aemeasurable
    _ = ∫⁻ lam in Ioi (0 : ℝ), μ {x | ENNReal.ofReal lam < F x} *
          ENNReal.ofReal (q * lam ^ (q - 1)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun lam _ => ?_
          have hmset : MeasurableSet {x : α | ENNReal.ofReal lam < F x} :=
            measurableSet_lt measurable_const hF
          have hind : ∀ x : α,
              (if ENNReal.ofReal lam < F x then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) =
              {x : α | ENNReal.ofReal lam < F x}.indicator
                (fun _ => ENNReal.ofReal (q * lam ^ (q - 1))) x := fun x => by
            simp [Set.indicator]
          simp_rw [hind]
          rw [lintegral_indicator hmset, setLIntegral_const, mul_comm]

/-- Weak-type `(p₁, 2q)` bound for `riesz1D (2 / q)` (`q > 2`), where `p₁ = 2q / (2q - 3)`. -/
lemma riesz1D_weak_p1 {q : ℝ} (hq : 2 < q) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {M : ℝ} (hM : 0 < M)
    (hgp : ∫⁻ s, (g s) ^ (2 * q / (2 * q - 3)) ≤ ENNReal.ofReal M)
    {lam : ℝ} (hlam : 0 < lam) :
    volume {t : ℝ | ENNReal.ofReal lam < riesz1D (2 / q) g t} ≤
      ENNReal.ofReal ((2 / (1 - 2 / q)) ^ (2 * q / (2 * q - 3)) *
        6 ^ (3 * (2 * q - 4) / (2 * q - 3)) * 2 ^ (2 * q) *
        M ^ (2 * q - 3) / lam ^ (2 * q)) := by
  set α : ℝ := 2 / q with hα_def
  set p₁ : ℝ := 2 * q / (2 * q - 3) with hp₁_def
  set p₁' : ℝ := 2 * q / 3 with hp₁'_def
  have h2q3 : 0 < 2 * q - 3 := by linarith
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [hα_def, div_lt_one (by linarith)]; linarith
  have hp₁_gt1 : 1 < p₁ := by rw [hp₁_def, one_lt_div h2q3]; linarith
  have hp₁_conj : p₁.HolderConjugate p₁' := Real.holderConjugate_iff.mpr ⟨hp₁_gt1, by
    rw [hp₁_def, hp₁'_def]; field_simp [h2q3.ne', show q ≠ 0 by linarith]; ring⟩
  set N : ℝ := M ^ (1 / p₁) with hN_def
  have hN_pos : 0 < N := by positivity
  set R : ℝ := 6 ^ 3 * (2 * N / lam) ^ (2 * q) with hR_def
  have hR_pos : 0 < R := by positivity
  let K₁ : ℝ → ℝ≥0∞ := fun u => if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0
  let K₂ : ℝ → ℝ≥0∞ := fun u => if R < |u| then ENNReal.ofReal (|u| ^ (-α)) else 0
  have hK₁_m : Measurable K₁ :=
    (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
      (measurableSet_le measurable_id.abs measurable_const) measurable_const
  have hK₂_m : Measurable K₂ :=
    (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
      (measurableSet_lt measurable_const measurable_id.abs) measurable_const
  have hsplit : ∀ t : ℝ, riesz1D α g t = (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) := by
    intro t
    have hm1 : Measurable (fun s : ℝ => K₁ (t - s) * g s) :=
      (hK₁_m.comp (measurable_const.sub measurable_id)).mul hg
    rw [riesz1D, ← lintegral_add_left hm1]
    refine lintegral_congr fun s => ?_
    simp only [K₁, K₂]
    by_cases hle : |t - s| ≤ R
    · rw [if_pos hle, if_neg (not_lt.mpr hle), zero_mul, add_zero]
    · rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_mul, zero_add]
  have hK₂_norm : ∫⁻ u, (K₂ u) ^ p₁' = ENNReal.ofReal (6 * R ^ (-1 / 3 : ℝ)) := by
    have hrew : ∀ u : ℝ, (K₂ u) ^ p₁' =
        if R < |u| then ENNReal.ofReal (|u| ^ (-(4 / 3 : ℝ))) else 0 := fun u => by
      simp only [K₂]
      split_ifs with hgt
      · rw [ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (abs_nonneg _) _) (by positivity),
          ← rpow_mul (abs_nonneg _), hα_def, hp₁'_def]
        congr 2
        field_simp [show q ≠ 0 by linarith]; ring
      · rw [ENNReal.zero_rpow_of_pos (by positivity)]
    simp_rw [hrew]
    rw [lintegral_abs_rpow_gt (by norm_num : (1 : ℝ) < 4 / 3) hR_pos]
    congr 1; norm_num
  have houter : ∀ t : ℝ, ∫⁻ s, K₂ (t - s) * g s ≤ ENNReal.ofReal (lam / 2) := by
    intro t
    have hmK₂ : Measurable (fun s : ℝ => K₂ (t - s)) :=
      hK₂_m.comp (measurable_const.sub measurable_id)
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp₁_conj.symm hmK₂.aemeasurable hg.aemeasurable
    have hshift : ∫⁻ s, (K₂ (t - s)) ^ p₁' = ∫⁻ u, (K₂ u) ^ p₁' :=
      lintegral_sub_left_eq_self (fun u => (K₂ u) ^ p₁') t
    rw [hshift, hK₂_norm] at hH
    calc ∫⁻ s, K₂ (t - s) * g s
        ≤ (ENNReal.ofReal (6 * R ^ (-1 / 3 : ℝ))) ^ (1 / p₁') * (∫⁻ s, (g s) ^ p₁) ^ (1 / p₁) := hH
      _ ≤ (ENNReal.ofReal (6 * R ^ (-1 / 3 : ℝ))) ^ (1 / p₁') * (ENNReal.ofReal M) ^ (1 / p₁) :=
            mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hgp (by positivity))
      _ = ENNReal.ofReal ((6 * R ^ (-1 / 3 : ℝ)) ^ (1 / p₁') * N) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ENNReal.ofReal_rpow_of_nonneg hM.le (by positivity),
              ← ENNReal.ofReal_mul (by positivity), hN_def]
      _ = ENNReal.ofReal (lam / 2) := by
            congr 1
            have hinner : 6 * R ^ (-1 / 3 : ℝ) = (2 * N / lam) ^ (-(2 * q / 3)) := by
              rw [hR_def, mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity)]
              have h6 : (6 : ℝ) * ((6 : ℝ) ^ 3) ^ (-1 / 3 : ℝ) = 1 := by
                rw [← rpow_natCast (6 : ℝ) 3, ← rpow_mul (by norm_num)]
                norm_num
              rw [← mul_assoc, h6, one_mul]
              congr 1; ring
            rw [hinner, ← rpow_mul (by positivity)]
            have hexp2 : -(2 * q / 3) * (1 / p₁') = -1 := by
              rw [hp₁'_def]; field_simp [show q ≠ 0 by linarith]
            rw [hexp2, rpow_neg_one, inv_div]
            field_simp [hN_pos.ne', hlam.ne']
  have hsub_set : {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ⊆
      {t : ℝ | ENNReal.ofReal ((lam / 2) ^ p₁) ≤ (∫⁻ s, K₁ (t - s) * g s) ^ p₁} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [hsplit t] at ht
    have hge : ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s := by
      by_contra hlt
      push Not at hlt
      have hsum : (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) ≤
          ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) := add_le_add hlt.le (houter t)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
      exact not_le.mpr ht hsum
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    exact ENNReal.rpow_le_rpow hge (by positivity)
  have hm_conv : Measurable (fun t => (∫⁻ s, K₁ (t - s) * g s) ^ p₁) :=
    (((hK₁_m.comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_snd)).lintegral_prod_right').pow_const p₁
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume) hm_conv.aemeasurable
    (ENNReal.ofReal ((lam / 2) ^ p₁))
  have hyoung := young_L1_Lp_ennreal hK₁_m hg hp₁_gt1.le
  have hK₁_int : ∫⁻ u, K₁ u = ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) :=
    lintegral_abs_rpow_le hα0 hα1 hR_pos
  have hinv : ENNReal.ofReal ((2 / lam) ^ p₁) * ENNReal.ofReal ((lam / 2) ^ p₁) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_rpow (by positivity) (by positivity)]
    have h1 : 2 / lam * (lam / 2) = 1 := by field_simp [hlam.ne']
    rw [h1, one_rpow, ENNReal.ofReal_one]
  calc volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t}
      ≤ volume {t : ℝ | ENNReal.ofReal ((lam / 2) ^ p₁) ≤ (∫⁻ s, K₁ (t - s) * g s) ^ p₁} :=
          measure_mono hsub_set
    _ = ENNReal.ofReal ((2 / lam) ^ p₁) * (ENNReal.ofReal ((lam / 2) ^ p₁) *
          volume {t : ℝ | ENNReal.ofReal ((lam / 2) ^ p₁) ≤ (∫⁻ s, K₁ (t - s) * g s) ^ p₁}) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) * ∫⁻ t, (∫⁻ s, K₁ (t - s) * g s) ^ p₁ :=
          mul_le_mul' le_rfl hmarkov
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) * ((∫⁻ u, K₁ u) ^ p₁ * ∫⁻ s, (g s) ^ p₁) :=
          mul_le_mul' le_rfl hyoung
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) *
          ((ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α))) ^ p₁ * ENNReal.ofReal M) := by
          rw [hK₁_int]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hgp)
    _ = ENNReal.ofReal ((2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
          2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1a : 1 - α = (q - 2) / q := by rw [hα_def]; field_simp [show q ≠ 0 by linarith]
          have h2a_p1 : (1 - α) * p₁ = (2 * q - 4) / (2 * q - 3) := by
            rw [h1a, hp₁_def]; field_simp [show q ≠ 0 by linarith, h2q3.ne']; ring
          have hsum_exp : p₁ + 2 * q * ((1 - α) * p₁) = 2 * q := by
            rw [h2a_p1, hp₁_def]; field_simp [h2q3.ne']; ring
          have hR_pow : (R ^ (1 - α)) ^ p₁ =
              6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
              (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) := by
            rw [← rpow_mul hR_pos.le, hR_def, mul_rpow (by positivity) (by positivity),
              ← rpow_natCast (6 : ℝ) 3, ← rpow_mul (by norm_num), ← rpow_mul (by positivity),
              h2a_p1]
            congr 2; ring
          rw [mul_rpow (by positivity) (by positivity), hR_pow, hα_def]
          have hM_eq : M = N ^ p₁ := by
            rw [hN_def, ← rpow_mul hM.le, one_div_mul_cancel (by positivity), rpow_one]
          have hN_pow : N ^ (2 * q) = M ^ (2 * q - 3) := by
            rw [hN_def, ← rpow_mul hM.le, hp₁_def]
            congr 1; field_simp [show q ≠ 0 by linarith, h2q3.ne']
          have hcomb : (2 / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) * M =
              2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q) := by
            have h1 : (2 / lam) ^ p₁ * M = (2 * N / lam) ^ p₁ := by
              rw [hM_eq, mul_div_right_comm, mul_rpow (by positivity) hN_pos.le]
            calc (2 / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) * M
                = ((2 / lam) ^ p₁ * M) * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) := by ring
              _ = (2 * N / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) := by rw [h1]
              _ = (2 * N / lam) ^ (p₁ + 2 * q * ((1 - α) * p₁)) := (rpow_add (by positivity) _ _).symm
              _ = (2 * N / lam) ^ (2 * q) := by rw [hsum_exp]
              _ = 2 ^ (2 * q) * N ^ (2 * q) / lam ^ (2 * q) := by
                  rw [div_rpow (by positivity) hlam.le, mul_rpow (by norm_num) hN_pos.le]
              _ = 2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q) := by rw [hN_pow]
          have hα_back : 1 - 2 / q = 1 - α := rfl
          calc (2 / lam) ^ p₁ * ((2 / (1 - 2 / q)) ^ p₁ *
                (6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
                  (2 * N / lam) ^ (2 * q * ((1 - α) * p₁))) * M)
              = (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
                ((2 / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) * M) := by ring
            _ = (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
                (2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q)) := by rw [hcomb]
            _ = (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
                2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q) := by ring

/-- Strong-type `(q', q)` 1D Hardy-Littlewood-Sobolev inequality for `riesz1D (2 / q)` (`q > 2`). -/
lemma riesz1D_strong {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℝ, Measurable g → (∀ s, 0 ≤ g s) →
      Integrable (fun s => (g s) ^ (q / (q - 1))) volume →
      ∫⁻ t, (riesz1D (2 / q) (fun s => ENNReal.ofReal (g s)) t) ^ q ≤
        ENNReal.ofReal (C * (∫ s, (g s) ^ (q / (q - 1))) ^ (q - 1)) := by
  set α : ℝ := 2 / q with hα_def
  set p : ℝ := q / (q - 1) with hp_def
  set p₁ : ℝ := 2 * q / (2 * q - 3) with hp₁_def
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have h2q3 : 0 < 2 * q - 3 := by linarith
  have hq_pos : 0 < q := by linarith
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [hα_def, div_lt_one hq_pos]; linarith
  have hp_gt1 : 1 < p := by rw [hp_def, one_lt_div hq1]; linarith
  have hp1_gt_p : p < p₁ := by
    rw [hp_def, hp₁_def, div_lt_div_iff₀ hq1 h2q3]; nlinarith
  set K1 : ℝ := 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * 2 ^ (q / 2)
  set K2 : ℝ := (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) * 2 ^ (2 * q) * 2 ^ (2 * q)
  set C : ℝ := q * K1 + (2 * q - 3) * K2
  have hK1_pos : 0 < K1 := by dsimp only [K1]; positivity
  have hK2_pos : 0 < K2 := by dsimp only [K2]; positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  have hnorm : ∀ g : ℝ → ℝ, Measurable g → (∀ s, 0 ≤ g s) →
      Integrable (fun s => (g s) ^ p) volume →
      ∫ s, (g s) ^ p = 1 →
      ∫⁻ t, (riesz1D α (fun s => ENNReal.ofReal (g s)) t) ^ q ≤ ENNReal.ofReal C := by
    intro g hg hg_nn hg_int hg1
    have hG_m : Measurable (fun s => ENNReal.ofReal (g s)) := ENNReal.measurable_ofReal.comp hg
    rw [lintegral_rpow_eq_lintegral_meas_lt_ennreal volume (measurable_riesz1D α hG_m) hq_pos]
    have htail : ∀ lam ∈ Ioi (0 : ℝ),
        volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} ≤
          (ENNReal.ofReal (K1 * lam ^ (1 - q)) *
            ∫⁻ s, (if lam ^ (q - 1) < g s then ENNReal.ofReal (g s) else 0)) +
          (ENNReal.ofReal (K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1))) *
            ∫⁻ s, (if g s ≤ lam ^ (q - 1) then ENNReal.ofReal ((g s) ^ p₁) else 0)) := by
      intro lam hlam
      have hlam_pos : 0 < lam := hlam
      set c : ℝ := lam ^ (q - 1) with hc_def
      have hc_pos : 0 < c := rpow_pos_of_pos hlam_pos _
      let g₁ : ℝ → ℝ≥0∞ := fun s => if c < g s then ENNReal.ofReal (g s) else 0
      let g₂ : ℝ → ℝ≥0∞ := fun s => if c < g s then 0 else ENNReal.ofReal (g s)
      have hg₁_m : Measurable g₁ :=
        hG_m.ite (measurableSet_lt measurable_const hg) measurable_const
      have hg₂_m : Measurable g₂ :=
        measurable_const.ite (measurableSet_lt measurable_const hg) hG_m
      have hsplit_r : ∀ t, riesz1D α (fun s => ENNReal.ofReal (g s)) t =
          riesz1D α g₁ t + riesz1D α g₂ t := fun t => by
        have hm1 : Measurable (fun s => ENNReal.ofReal (|t - s| ^ (-α)) * g₁ s) :=
          (((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₁_m
        rw [riesz1D, riesz1D, riesz1D, ← lintegral_add_left hm1]
        refine lintegral_congr fun s => ?_
        simp only [g₁, g₂]; split_ifs <;> simp
      have hsub_u : {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} ⊆
          {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} ∪
          {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} := by
        intro t ht
        simp only [Set.mem_union, Set.mem_ofPred_eq] at ht ⊢
        rw [hsplit_r t] at ht
        by_contra hnot
        push Not at hnot
        have hsum := add_le_add hnot.1 hnot.2
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
        exact not_le.mpr ht hsum
      have hmeas_add : volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} ≤
          volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} +
          volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} :=
        (measure_mono hsub_u).trans (measure_union_le _ _)
      have hg1_dom : ∀ s, g₁ s ≤ ENNReal.ofReal (c ^ (1 - p) * (g s) ^ p) := fun s => by
        simp only [g₁]
        split_ifs with hgt
        · apply ENNReal.ofReal_le_ofReal
          have hgs_pos : 0 < g s := hc_pos.trans hgt
          have h1 : 1 ≤ (g s / c) ^ (p - 1) :=
            one_le_rpow (by rw [one_le_div hc_pos]; exact hgt.le) (by linarith)
          rw [div_rpow hgs_pos.le hc_pos.le, one_le_div (rpow_pos_of_pos hc_pos _)] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hc_pos.le (1 - p))
          rw [← rpow_add hc_pos, show (1 - p) + (p - 1) = 0 by ring, rpow_zero] at h2
          have h3 := mul_le_mul_of_nonneg_left h2 hgs_pos.le
          rw [mul_one] at h3
          calc g s ≤ g s * (c ^ (1 - p) * (g s) ^ (p - 1)) := h3
            _ = c ^ (1 - p) * ((g s) ^ (1 : ℝ) * (g s) ^ (p - 1)) := by rw [rpow_one]; ring
            _ = c ^ (1 - p) * (g s) ^ p := by rw [← rpow_add hgs_pos, show (1 : ℝ) + (p - 1) = p by ring]
        · exact bot_le
      have hc_1p : c ^ (1 - p) = lam⁻¹ := by
        rw [hc_def, ← rpow_mul hlam_pos.le, hp_def]
        have hexp : (q - 1) * (1 - q / (q - 1)) = -1 := by field_simp [hq1.ne']; ring
        rw [hexp, rpow_neg_one]
      have hI1_le : ∫⁻ s, g₁ s ≤ ENNReal.ofReal (lam⁻¹) := by
        calc ∫⁻ s, g₁ s ≤ ∫⁻ s, ENNReal.ofReal (c ^ (1 - p) * (g s) ^ p) := lintegral_mono hg1_dom
          _ = ENNReal.ofReal (c ^ (1 - p)) * ∫⁻ s, ENNReal.ofReal ((g s) ^ p) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (lam⁻¹) := by
              rw [hc_1p, ← ofReal_integral_eq_lintegral_ofReal hg_int
                (Eventually.of_forall fun s => rpow_nonneg (hg_nn s) _), hg1, ENNReal.ofReal_one, mul_one]
      have hterm1 : volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} ≤
          ENNReal.ofReal (K1 * lam ^ (1 - q)) *
            ∫⁻ s, (if c < g s then ENNReal.ofReal (g s) else 0) := by
        set M1 : ℝ := (∫⁻ s, g₁ s).toReal with hM1_def
        have hI1_ne : ∫⁻ s, g₁ s ≠ ⊤ := (hI1_le.trans_lt ENNReal.ofReal_lt_top).ne
        have hM1_le : M1 ≤ lam⁻¹ := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI1_le
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        by_cases hM1_0 : M1 = 0
        · have hg1_zero : ∫⁻ s, g₁ s = 0 := by
            rw [← ENNReal.ofReal_toReal hI1_ne, ← hM1_def, hM1_0, ENNReal.ofReal_zero]
          have hg1_ae0 : g₁ =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg₁_m).mp hg1_zero
          have hr_zero : ∀ t, riesz1D α g₁ t = 0 := fun t => by
            rw [riesz1D]
            refine (lintegral_eq_zero_iff' ?_).mpr ?_
            · exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₁_m).aemeasurable
            · filter_upwards [hg1_ae0] with s hs; simp [hs]
          have hempty : {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} = ∅ := by
            ext t; simp [hr_zero t]
          rw [hempty, measure_empty]; exact bot_le
        have hM1_pos : 0 < M1 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM1_0)
        have hwk1 := riesz1D_weak_one hq hg₁_m hM1_pos (le_of_eq (ENNReal.ofReal_toReal hI1_ne).symm) (by positivity : 0 < lam / 2)
        refine hwk1.trans ?_
        rw [show (∫⁻ s, if c < g s then ENNReal.ofReal (g s) else 0) = ENNReal.ofReal M1 from
          (ENNReal.ofReal_toReal hI1_ne).symm, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hdiv : M1 / (lam / 2) = 2 * (M1 / lam) := by ring
        rw [hdiv, mul_rpow (by norm_num) (by positivity), div_rpow hM1_pos.le hlam_pos.le]
        have hM1_pow : M1 ^ (q / 2) ≤ (lam⁻¹) ^ (q / 2 - 1) * M1 := by
          calc M1 ^ (q / 2) = M1 ^ (q / 2 - 1) * M1 := by
                conv_lhs => rw [show q / 2 = (q / 2 - 1) + 1 by ring]
                rw [rpow_add hM1_pos, rpow_one]
            _ ≤ (lam⁻¹) ^ (q / 2 - 1) * M1 :=
                mul_le_mul_of_nonneg_right (rpow_le_rpow hM1_pos.le hM1_le (by linarith)) hM1_pos.le
        have hlam_comb : (lam⁻¹) ^ (q / 2 - 1) / lam ^ (q / 2) = lam ^ (1 - q) := by
          rw [inv_rpow hlam_pos.le, div_eq_mul_inv, ← rpow_neg hlam_pos.le, ← rpow_neg hlam_pos.le,
            ← rpow_add hlam_pos]
          congr 1; ring
        calc 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * (2 ^ (q / 2) * (M1 ^ (q / 2) / lam ^ (q / 2)))
            = K1 * (M1 ^ (q / 2) / lam ^ (q / 2)) := by dsimp only [K1]; ring
          _ ≤ K1 * ((lam⁻¹) ^ (q / 2 - 1) * M1 / lam ^ (q / 2)) := by
              gcongr
          _ = K1 * (((lam⁻¹) ^ (q / 2 - 1) / lam ^ (q / 2)) * M1) := by ring
          _ = K1 * lam ^ (1 - q) * M1 := by rw [hlam_comb]; ring
      have hg2_dom : ∀ s, (g₂ s) ^ p₁ ≤ ENNReal.ofReal (c ^ (p₁ - p) * (g s) ^ p) := fun s => by
        simp only [g₂]
        split_ifs with hgt
        · rw [ENNReal.zero_rpow_of_pos (by positivity)]; exact bot_le
        · push Not at hgt
          rw [ENNReal.ofReal_rpow_of_nonneg (hg_nn s) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          by_cases hgs0 : g s = 0
          · rw [hgs0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
          · have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
            calc (g s) ^ p₁ = (g s) ^ (p₁ - p) * (g s) ^ p := by
                  rw [← rpow_add hgs_pos, sub_add_cancel]
              _ ≤ c ^ (p₁ - p) * (g s) ^ p :=
                  mul_le_mul_of_nonneg_right (rpow_le_rpow hgs_pos.le hgt (by linarith)) (by positivity)
      have hc_p1p : c ^ (p₁ - p) = lam ^ (q / (2 * q - 3)) := by
        rw [hc_def, ← rpow_mul hlam_pos.le, hp₁_def, hp_def]
        congr 1
        apply mul_right_cancel₀ (mul_ne_zero hq1.ne' h2q3.ne')
        calc (q - 1) * (2 * q / (2 * q - 3) - q / (q - 1)) * ((q - 1) * (2 * q - 3))
            = (q - 1) * (q - 1) * (2 * q / (2 * q - 3) * (2 * q - 3)) -
              (q - 1) * (2 * q - 3) * (q / (q - 1) * (q - 1)) := by ring
          _ = (q - 1) * (q - 1) * (2 * q) - (q - 1) * (2 * q - 3) * q := by
              rw [div_mul_cancel₀ _ h2q3.ne', div_mul_cancel₀ _ hq1.ne']
          _ = q * (q - 1) := by ring
          _ = q / (2 * q - 3) * (2 * q - 3) * (q - 1) := by rw [div_mul_cancel₀ _ h2q3.ne']
          _ = q / (2 * q - 3) * ((q - 1) * (2 * q - 3)) := by ring
      have hI2_le : ∫⁻ s, (g₂ s) ^ p₁ ≤ ENNReal.ofReal (lam ^ (q / (2 * q - 3))) := by
        calc ∫⁻ s, (g₂ s) ^ p₁ ≤ ∫⁻ s, ENNReal.ofReal (c ^ (p₁ - p) * (g s) ^ p) := lintegral_mono hg2_dom
          _ = ENNReal.ofReal (c ^ (p₁ - p)) * ∫⁻ s, ENNReal.ofReal ((g s) ^ p) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (lam ^ (q / (2 * q - 3))) := by
              rw [hc_p1p, ← ofReal_integral_eq_lintegral_ofReal hg_int
                (Eventually.of_forall fun s => rpow_nonneg (hg_nn s) _), hg1, ENNReal.ofReal_one, mul_one]
      have hterm2 : volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} ≤
          ENNReal.ofReal (K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1))) *
            ∫⁻ s, (if g s ≤ c then ENNReal.ofReal ((g s) ^ p₁) else 0) := by
        set M2 : ℝ := (∫⁻ s, (g₂ s) ^ p₁).toReal with hM2_def
        have hI2_ne : ∫⁻ s, (g₂ s) ^ p₁ ≠ ⊤ := (hI2_le.trans_lt ENNReal.ofReal_lt_top).ne
        have hM2_le : M2 ≤ lam ^ (q / (2 * q - 3)) := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI2_le
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        have hI2_eq : (∫⁻ s, if g s ≤ c then ENNReal.ofReal ((g s) ^ p₁) else 0) = ENNReal.ofReal M2 := by
          rw [hM2_def, ENNReal.ofReal_toReal hI2_ne]
          refine lintegral_congr fun s => ?_
          simp only [g₂]
          by_cases hle : g s ≤ c
          · rw [if_pos hle, if_neg (not_lt.mpr hle), ENNReal.ofReal_rpow_of_nonneg (hg_nn s) (by positivity)]
          · rw [if_neg hle, if_pos (lt_of_not_ge hle), ENNReal.zero_rpow_of_pos (by positivity)]
        by_cases hM2_0 : M2 = 0
        · have hg2_zero : ∫⁻ s, (g₂ s) ^ p₁ = 0 := by
            rw [← ENNReal.ofReal_toReal hI2_ne, ← hM2_def, hM2_0, ENNReal.ofReal_zero]
          have hg2_ae0 : (fun s => (g₂ s) ^ p₁) =ᵐ[volume] 0 :=
            (lintegral_eq_zero_iff (hg₂_m.pow_const p₁)).mp hg2_zero
          have hg2_ae0' : g₂ =ᵐ[volume] 0 := by
            filter_upwards [hg2_ae0] with s hs
            simp only [Pi.zero_apply] at hs ⊢
            exact (ENNReal.rpow_eq_zero_iff.mp hs).elim (fun h => h.1) (fun h => by linarith [h.2])
          have hr_zero : ∀ t, riesz1D α g₂ t = 0 := fun t => by
            rw [riesz1D]
            refine (lintegral_eq_zero_iff' ?_).mpr ?_
            · exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₂_m).aemeasurable
            · filter_upwards [hg2_ae0'] with s hs; simp [hs]
          have hempty : {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} = ∅ := by
            ext t; simp [hr_zero t]
          rw [hempty, measure_empty]; exact bot_le
        have hM2_pos : 0 < M2 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM2_0)
        have hwk2 := riesz1D_weak_p1 hq hg₂_m hM2_pos (le_of_eq (ENNReal.ofReal_toReal hI2_ne).symm) (by positivity : 0 < lam / 2)
        refine hwk2.trans ?_
        rw [hI2_eq, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hdiv : (lam / 2) ^ (2 * q) = lam ^ (2 * q) / 2 ^ (2 * q) :=
          div_rpow hlam_pos.le (by norm_num) (2 * q)
        rw [hdiv, div_div_eq_mul_div]
        have hM2_pow : M2 ^ (2 * q - 3) ≤ (lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) * M2 := by
          calc M2 ^ (2 * q - 3) = M2 ^ (2 * q - 4) * M2 := by
                conv_lhs => rw [show 2 * q - 3 = (2 * q - 4) + 1 by ring]
                rw [rpow_add hM2_pos, rpow_one]
            _ ≤ (lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) * M2 :=
                mul_le_mul_of_nonneg_right (rpow_le_rpow hM2_pos.le hM2_le (by linarith)) hM2_pos.le
        have hlam_comb : (lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) / lam ^ (2 * q) =
            lam ^ (-1 - q / (2 * q - 3) - (q - 1)) := by
          rw [← rpow_mul hlam_pos.le, ← rpow_sub hlam_pos]
          congr 1
          apply mul_right_cancel₀ h2q3.ne'
          calc (q / (2 * q - 3) * (2 * q - 4) - 2 * q) * (2 * q - 3)
              = (q / (2 * q - 3) * (2 * q - 3)) * (2 * q - 4) - 2 * q * (2 * q - 3) := by ring
            _ = q * (2 * q - 4) - 2 * q * (2 * q - 3) := by rw [div_mul_cancel₀ _ h2q3.ne']
            _ = (-1 - (q - 1)) * (2 * q - 3) - q := by ring
            _ = (-1 - (q - 1)) * (2 * q - 3) - (q / (2 * q - 3) * (2 * q - 3)) := by
                rw [div_mul_cancel₀ _ h2q3.ne']
            _ = (-1 - q / (2 * q - 3) - (q - 1)) * (2 * q - 3) := by ring
        calc (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) * 2 ^ (2 * q) *
              M2 ^ (2 * q - 3) * 2 ^ (2 * q) / lam ^ (2 * q)
            = K2 * (M2 ^ (2 * q - 3) / lam ^ (2 * q)) := by dsimp only [K2]; ring
          _ ≤ K2 * ((lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) * M2 / lam ^ (2 * q)) := by gcongr
          _ = K2 * (((lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) / lam ^ (2 * q)) * M2) := by ring
          _ = K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * M2 := by rw [hlam_comb]; ring
      exact hmeas_add.trans (add_le_add hterm1 hterm2)
    have hstep : ∫⁻ lam in Ioi (0 : ℝ),
          volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} *
          ENNReal.ofReal (q * lam ^ (q - 1)) ≤
        (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          (if lam ^ (q - 1) < g s then ENNReal.ofReal (q * K1 * g s) else 0)) +
        (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          (if g s ≤ lam ^ (q - 1) then
            ENNReal.ofReal (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0)) := by
      have hm_part1 : Measurable (fun lam : ℝ => ∫⁻ s,
          if lam ^ (q - 1) < g s then ENNReal.ofReal (q * K1 * g s) else 0) := by
        have hprod : Measurable (fun u : ℝ × ℝ =>
            if u.1 ^ (q - 1) < g u.2 then ENNReal.ofReal (q * K1 * g u.2) else 0) :=
          ((measurable_const.mul (hg.comp measurable_snd)).ennreal_ofReal).ite
            (measurableSet_lt (measurable_fst.pow_const (q - 1)) (hg.comp measurable_snd))
            measurable_const
        exact hprod.lintegral_prod_right'
      rw [← lintegral_add_left hm_part1]
      refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun lam hlam => ?_)
      have hlam_pos : 0 < lam := hlam
      have ht := mul_le_mul' (htail lam hlam) (le_refl (ENNReal.ofReal (q * lam ^ (q - 1))))
      refine ht.trans_eq ?_
      rw [add_mul]
      congr 1
      · rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        split_ifs
        · rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : lam ^ (1 - q) * lam ^ (q - 1) = 1 := by
            rw [← rpow_add hlam_pos, show (1 - q) + (q - 1) = 0 by ring, rpow_zero]
          calc K1 * lam ^ (1 - q) * (q * lam ^ (q - 1)) * g s
              = q * K1 * (lam ^ (1 - q) * lam ^ (q - 1)) * g s := by ring
            _ = q * K1 * g s := by rw [hpow, mul_one]
        · simp
      · rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        split_ifs
        · rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * lam ^ (q - 1) =
              lam ^ (-1 - q / (2 * q - 3)) := by
            rw [← rpow_add hlam_pos, sub_add_cancel]
          calc K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * (q * lam ^ (q - 1)) * (g s) ^ p₁
              = q * K2 * (lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * lam ^ (q - 1)) * (g s) ^ p₁ := by ring
            _ = q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁ := by rw [hpow]
        · simp
    refine hstep.trans ?_
    have hP1 : (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          if lam ^ (q - 1) < g s then ENNReal.ofReal (q * K1 * g s) else 0) =
        ENNReal.ofReal (q * K1) := by
      have hm1 : Measurable (fun u : ℝ × ℝ =>
          if u.1 ^ (q - 1) < g u.2 then ENNReal.ofReal (q * K1 * g u.2) else 0) :=
        ((measurable_const.mul (hg.comp measurable_snd)).ennreal_ofReal).ite
          (measurableSet_lt (measurable_fst.pow_const (q - 1)) (hg.comp measurable_snd))
          measurable_const
      rw [lintegral_lintegral_swap hm1.aemeasurable]
      have hinner : ∀ s, (∫⁻ lam in Ioi (0 : ℝ),
            if lam ^ (q - 1) < g s then ENNReal.ofReal (q * K1 * g s) else 0) =
          ENNReal.ofReal (q * K1 * (g s) ^ p) := by
        intro s
        by_cases hgs0 : g s = 0
        · have hzero : ∀ lam ∈ Ioi (0 : ℝ), ¬(lam ^ (q - 1) < g s) := fun lam hlam => by
            rw [hgs0]; exact not_lt.mpr (rpow_nonneg (le_of_lt hlam) _)
          rw [setLIntegral_congr_fun measurableSet_Ioi (fun lam hlam => if_neg (hzero lam hlam)),
            lintegral_zero, hgs0, Real.zero_rpow (by positivity), mul_zero, ENNReal.ofReal_zero]
        have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
        set B : ℝ := (g s) ^ (1 / (q - 1))
        have hB_pos : 0 < B := by positivity
        have hiff : ∀ lam ∈ Ioi (0 : ℝ), (lam ^ (q - 1) < g s ↔ lam < B) := fun lam hlam => by
          have hlam_pos : 0 < lam := hlam
          constructor
          · intro hlt
            have h1 := rpow_lt_rpow (rpow_nonneg hlam_pos.le _) hlt (by positivity : 0 < 1 / (q - 1))
            rwa [← rpow_mul hlam_pos.le, mul_one_div_cancel hq1.ne', rpow_one] at h1
          · intro hlt
            have h1 := rpow_lt_rpow hlam_pos.le hlt hq1
            rwa [← rpow_mul hgs_pos.le, one_div_mul_cancel hq1.ne', rpow_one] at h1
        have hind : ∀ lam ∈ Ioi (0 : ℝ),
            (if lam ^ (q - 1) < g s then ENNReal.ofReal (q * K1 * g s) else 0) =
            (Iio B).indicator (fun _ => ENNReal.ofReal (q * K1 * g s)) lam := fun lam hlam => by
          simp only [hiff lam hlam, Set.indicator, Set.mem_Iio]
        rw [setLIntegral_congr_fun measurableSet_Ioi hind,
          lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          show Iio B ∩ Ioi (0 : ℝ) = Ioo 0 B from Set.inter_comm _ _,
          setLIntegral_const, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [B]
        calc q * K1 * g s * (g s) ^ (1 / (q - 1))
            = q * K1 * ((g s) ^ (1 : ℝ) * (g s) ^ (1 / (q - 1))) := by rw [rpow_one]; ring
          _ = q * K1 * (g s) ^ p := by
              rw [← rpow_add hgs_pos, hp_def]
              congr 2; field_simp [hq1.ne']; ring
      simp_rw [hinner]
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul (q * K1))
        (Eventually.of_forall fun s => mul_nonneg (by positivity) (rpow_nonneg (hg_nn s) _)),
        integral_const_mul, hg1, mul_one]
    have hP2 : (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          if g s ≤ lam ^ (q - 1) then
            ENNReal.ofReal (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0) =
        ENNReal.ofReal ((2 * q - 3) * K2) := by
      have hm2 : Measurable (fun u : ℝ × ℝ =>
          if g u.2 ≤ u.1 ^ (q - 1) then
            ENNReal.ofReal (q * K2 * u.1 ^ (-1 - q / (2 * q - 3)) * (g u.2) ^ p₁) else 0) :=
        (((measurable_const.mul (measurable_fst.pow_const (-1 - q / (2 * q - 3)))).mul
          ((hg.comp measurable_snd).pow_const p₁)).ennreal_ofReal).ite
          (measurableSet_le (hg.comp measurable_snd) (measurable_fst.pow_const (q - 1)))
          measurable_const
      rw [lintegral_lintegral_swap hm2.aemeasurable]
      have hinner : ∀ s, (∫⁻ lam in Ioi (0 : ℝ),
            if g s ≤ lam ^ (q - 1) then
              ENNReal.ofReal (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0) =
          ENNReal.ofReal ((2 * q - 3) * K2 * (g s) ^ p) := by
        intro s
        by_cases hgs0 : g s = 0
        · simp [hgs0, Real.zero_rpow (by positivity : p₁ ≠ 0), Real.zero_rpow (by positivity : p ≠ 0)]
        have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
        set B : ℝ := (g s) ^ (1 / (q - 1))
        have hB_pos : 0 < B := by positivity
        have hiff : ∀ lam ∈ Ioi (0 : ℝ), (g s ≤ lam ^ (q - 1) ↔ B ≤ lam) := fun lam hlam => by
          have hlam_pos : 0 < lam := hlam
          constructor
          · intro hle
            have h1 := rpow_le_rpow hgs_pos.le hle (by positivity : 0 ≤ 1 / (q - 1))
            rwa [← rpow_mul hlam_pos.le, mul_one_div_cancel hq1.ne', rpow_one] at h1
          · intro hle
            have h1 := rpow_le_rpow hB_pos.le hle hq1.le
            rwa [← rpow_mul hgs_pos.le, one_div_mul_cancel hq1.ne', rpow_one] at h1
        have hcongr : (∫⁻ lam in Ioi (0 : ℝ),
            if g s ≤ lam ^ (q - 1) then
              ENNReal.ofReal (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0) =
            ENNReal.ofReal (q * K2 * (g s) ^ p₁) *
              ∫⁻ lam in Ioi B, ENNReal.ofReal (lam ^ (-1 - q / (2 * q - 3))) := by
          have hset_eq : (∫⁻ lam in Ioi B, ENNReal.ofReal (lam ^ (-1 - q / (2 * q - 3)))) =
              ∫⁻ lam in Ioi (0 : ℝ),
                (if B ≤ lam then ENNReal.ofReal (lam ^ (-1 - q / (2 * q - 3))) else 0) := by
            have hind : ∀ lam : ℝ,
                (if B ≤ lam then ENNReal.ofReal (lam ^ (-1 - q / (2 * q - 3))) else 0) =
                (Ici B).indicator (fun lam => ENNReal.ofReal (lam ^ (-1 - q / (2 * q - 3)))) lam :=
              fun lam => by simp [Set.indicator]
            simp_rw [hind]
            rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
              show Ici B ∩ Ioi (0 : ℝ) = Ici B from Set.inter_eq_left.mpr (fun x hx => hB_pos.trans_le hx),
              Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ))).symm]
          rw [hset_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
          simp only [hiff lam hlam]
          by_cases hle : B ≤ lam
          · rw [if_pos hle, if_pos hle, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          · rw [if_neg hle, if_neg hle, mul_zero]
        rw [hcongr]
        have hlt_m1 : -1 - q / (2 * q - 3) < -1 := by linarith [div_pos hq_pos h2q3]
        have hint_tail : IntegrableOn (fun lam : ℝ => lam ^ (-1 - q / (2 * q - 3))) (Ioi B) volume :=
          integrableOn_Ioi_rpow_of_lt hlt_m1 hB_pos
        rw [← ofReal_integral_eq_lintegral_ofReal hint_tail
          (ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam => rpow_nonneg (hB_pos.trans hlam).le _),
          integral_Ioi_rpow_of_lt hlt_m1 hB_pos,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp_t : -1 - q / (2 * q - 3) + 1 = -(q / (2 * q - 3)) := by ring
        rw [hexp_t]
        have hB_pow : B ^ (-(q / (2 * q - 3))) = (g s) ^ (p - p₁) := by
          dsimp only [B]
          rw [← rpow_mul hgs_pos.le, hp_def, hp₁_def]
          congr 1
          apply mul_right_cancel₀ (mul_ne_zero hq1.ne' h2q3.ne')
          calc 1 / (q - 1) * -(q / (2 * q - 3)) * ((q - 1) * (2 * q - 3))
              = -(1 / (q - 1) * (q - 1)) * (q / (2 * q - 3) * (2 * q - 3)) := by ring
            _ = -q := by rw [one_div_mul_cancel hq1.ne', div_mul_cancel₀ _ h2q3.ne']; ring
            _ = q * (2 * q - 3) - 2 * q * (q - 1) := by ring
            _ = (q / (q - 1) * (q - 1)) * (2 * q - 3) - (2 * q / (2 * q - 3) * (2 * q - 3)) * (q - 1) := by
                rw [div_mul_cancel₀ _ hq1.ne', div_mul_cancel₀ _ h2q3.ne']
            _ = (q / (q - 1) - 2 * q / (2 * q - 3)) * ((q - 1) * (2 * q - 3)) := by ring
        rw [hB_pow]
        have hrat : q * K2 * (g s) ^ p₁ * (-(g s) ^ (p - p₁) / -(q / (2 * q - 3))) =
            (2 * q - 3) * K2 * ((g s) ^ p₁ * (g s) ^ (p - p₁)) := by
          field_simp [hq_pos.ne', h2q3.ne']
        rw [hrat, ← rpow_add hgs_pos, add_sub_cancel]
      simp_rw [hinner]
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul ((2 * q - 3) * K2))
        (Eventually.of_forall fun s => mul_nonneg (by positivity) (rpow_nonneg (hg_nn s) _)),
        integral_const_mul, hg1, mul_one]
    rw [hP1, hP2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  intro g hg hg_nn hg_int
  set A : ℝ := ∫ s, (g s) ^ p with hA_def
  have hA_nn : 0 ≤ A := integral_nonneg fun s => rpow_nonneg (hg_nn s) _
  by_cases hA0 : A = 0
  · have hgp_ae : (fun s => (g s) ^ p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun s => rpow_nonneg (hg_nn s) _) hg_int).mp hA0
    have hg_ae0 : g =ᵐ[volume] 0 := by
      filter_upwards [hgp_ae] with s hs
      simp only [Pi.zero_apply] at hs ⊢
      by_contra hne
      have hpos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hne)
      exact (rpow_pos_of_pos hpos p).ne' hs
    have hr0 : ∀ t, riesz1D α (fun s => ENNReal.ofReal (g s)) t = 0 := fun t => by
      rw [riesz1D]
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      · exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul
          (ENNReal.measurable_ofReal.comp hg)).aemeasurable
      · filter_upwards [hg_ae0] with s hs; simp [hs]
    have hzero : ∫⁻ t, (riesz1D α (fun s => ENNReal.ofReal (g s)) t) ^ q = 0 := by
      simp_rw [hr0, ENNReal.zero_rpow_of_pos hq_pos, lintegral_zero]
    rw [hzero]; exact bot_le
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  set N : ℝ := A ^ (1 / p) with hN_def
  have hN_pos : 0 < N := by positivity
  let g0 : ℝ → ℝ := fun s => g s / N
  have hg0_m : Measurable g0 := hg.div_const N
  have hg0_nn : ∀ s, 0 ≤ g0 s := fun s => div_nonneg (hg_nn s) hN_pos.le
  have hg0_pow : ∀ s, (g0 s) ^ p = (g s) ^ p / A := fun s => by
    dsimp only [g0]
    rw [div_rpow (hg_nn s) hN_pos.le, hN_def, ← rpow_mul hA_pos.le,
      one_div_mul_cancel (by positivity), rpow_one]
  have hg0_int : Integrable (fun s => (g0 s) ^ p) volume := by
    simp_rw [hg0_pow]; exact hg_int.div_const A
  have hg0_1 : ∫ s, (g0 s) ^ p = 1 := by
    simp_rw [hg0_pow]; rw [integral_div, ← hA_def, div_self hA_pos.ne']
  have hscale : ∀ t, riesz1D α (fun s => ENNReal.ofReal (g s)) t =
      ENNReal.ofReal N * riesz1D α (fun s => ENNReal.ofReal (g0 s)) t := fun t => by
    rw [riesz1D, riesz1D, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul hN_pos.le]
    congr 2; dsimp only [g0]; field_simp [hN_pos.ne']
  simp_rw [hscale, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)]
  calc (ENNReal.ofReal N) ^ q * ∫⁻ t, (riesz1D α (fun s => ENNReal.ofReal (g0 s)) t) ^ q
      ≤ (ENNReal.ofReal N) ^ q * ENNReal.ofReal C :=
        mul_le_mul' le_rfl (hnorm g0 hg0_m hg0_nn hg0_int hg0_1)
    _ = ENNReal.ofReal (C * A ^ (q - 1)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hN_pos.le hq_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hN_def, ← rpow_mul hA_pos.le, hp_def]
        have hexp : 1 / (q / (q - 1)) * q = q - 1 := by field_simp [hq_pos.ne', hq1.ne']
        rw [hexp, mul_comm]

end HardyLittlewoodSobolev1D

section SchrodingerPropagator

open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace

abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev L2R3 := Lp (α := R3) ℂ 2 (volume : Measure R3)

/-- The Fourier multiplier `ξ ↦ exp(-4 π² i t ‖ξ‖²)` of the free Schrödinger group `e^{i t Δ}`. -/
noncomputable def schrodMult (t : ℝ) (ξ : R3) : ℂ :=
  Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)

lemma norm_schrodMult (t : ℝ) (ξ : R3) : ‖schrodMult t ξ‖ = 1 := by
  unfold schrodMult
  exact Complex.norm_exp_ofReal_mul_I _

lemma measurable_schrodMult (t : ℝ) : Measurable (schrodMult t) := by
  unfold schrodMult
  exact Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (continuous_norm.measurable.pow_const 2)).neg)).mul measurable_const)

lemma continuous_schrodMult (t : ℝ) : Continuous (schrodMult t) := by
  unfold schrodMult
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const)

lemma schrodMult_zero (ξ : R3) : schrodMult 0 ξ = 1 := by
  simp [schrodMult]

lemma schrodMult_add (t s : ℝ) (ξ : R3) :
    schrodMult (t + s) ξ = schrodMult t ξ * schrodMult s ξ := by
  simp only [schrodMult, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma conj_schrodMult (t : ℝ) (ξ : R3) :
    starRingEnd ℂ (schrodMult t ξ) = schrodMult (-t) ξ := by
  simp only [schrodMult, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma memLp_schrodMult_mul (t : ℝ) (g : L2R3) :
    MemLp (fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ) 2 volume := by
  refine (Lp.memLp g).mono ?_ ?_
  · exact (measurable_schrodMult t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  · exact Eventually.of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul]

/-- Pointwise multiplication by `schrodMult t` as a linear isometry on `L²(ℝ³)`. -/
noncomputable def schrodMultL2 (t : ℝ) : L2R3 →ₗᵢ[ℂ] L2R3 where
  toFun g := (memLp_schrodMult_mul t g).toLp (fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ)
  map_add' g₁ g₂ := by
    apply Lp.ext
    filter_upwards [(memLp_schrodMult_mul t (g₁ + g₂)).coeFn_toLp,
      (memLp_schrodMult_mul t g₁).coeFn_toLp, (memLp_schrodMult_mul t g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂,
      Lp.coeFn_add ((memLp_schrodMult_mul t g₁).toLp _) ((memLp_schrodMult_mul t g₂).toLp _)] with ξ h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [(memLp_schrodMult_mul t (c • g)).coeFn_toLp,
      (memLp_schrodMult_mul t g).coeFn_toLp,
      Lp.coeFn_smul c g,
      Lp.coeFn_smul c ((memLp_schrodMult_mul t g).toLp _)] with ξ h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' g := by
    simp only [Lp.norm_def, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    refine (eLpNorm_congr_ae (memLp_schrodMult_mul t g).coeFn_toLp).trans ?_
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_schrodMult, one_mul]

lemma schrodMultL2_coeFn (t : ℝ) (g : L2R3) :
    (schrodMultL2 t g : R3 → ℂ) =ᵐ[volume] fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ :=
  (memLp_schrodMult_mul t g).coeFn_toLp

lemma schrodMultL2_zero (g : L2R3) : schrodMultL2 0 g = g := by
  apply Lp.ext
  filter_upwards [schrodMultL2_coeFn 0 g] with ξ hξ
  rw [hξ, schrodMult_zero, one_mul]

lemma schrodMultL2_comp (t s : ℝ) (g : L2R3) :
    schrodMultL2 t (schrodMultL2 s g) = schrodMultL2 (t + s) g := by
  apply Lp.ext
  filter_upwards [schrodMultL2_coeFn t (schrodMultL2 s g), schrodMultL2_coeFn s g,
    schrodMultL2_coeFn (t + s) g] with ξ h1 h2 h3
  rw [h1, h2, h3, schrodMult_add, mul_assoc]

lemma inner_schrodMultL2 (t : ℝ) (g₁ g₂ : L2R3) :
    inner ℂ (schrodMultL2 t g₁) g₂ = inner ℂ g₁ (schrodMultL2 (-t) g₂) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [schrodMultL2_coeFn t g₁, schrodMultL2_coeFn (-t) g₂] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_schrodMult]
  ring

/-- The free Schrödinger propagator `e^{i t Δ}` as a linear isometry on `L²(ℝ³)`. -/
noncomputable def schrodL2 (t : ℝ) : L2R3 →ₗᵢ[ℂ] L2R3 :=
  ((Lp.fourierTransformₗᵢ R3 ℂ).symm.toLinearIsometry.comp (schrodMultL2 t)).comp
    (Lp.fourierTransformₗᵢ R3 ℂ).toLinearIsometry

lemma schrodL2_zero (f : L2R3) : schrodL2 0 f = f := by
  simp [schrodL2, schrodMultL2_zero]

lemma schrodL2_comp (t s : ℝ) (f : L2R3) :
    schrodL2 t (schrodL2 s f) = schrodL2 (t + s) f := by
  simp [schrodL2, schrodMultL2_comp]

lemma inner_schrodL2 (t : ℝ) (f g : L2R3) :
    inner ℂ (schrodL2 t f) g = inner ℂ f (schrodL2 (-t) g) := by
  have h1 : schrodL2 t f = (Lp.fourierTransformₗᵢ R3 ℂ).symm
      (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ f)) := rfl
  have h2 : schrodL2 (-t) g = (Lp.fourierTransformₗᵢ R3 ℂ).symm
      (schrodMultL2 (-t) (Lp.fourierTransformₗᵢ R3 ℂ g)) := rfl
  rw [h1, h2, ← (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, inner_schrodMultL2,
    ← (Lp.fourierTransformₗᵢ R3 ℂ).symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply]

open Classical in
/-- Function-level Schrödinger propagator on `R3 → ℂ` (zero outside `L²`). -/
noncomputable def schrodFun (t : ℝ) (f : R3 → ℂ) : R3 → ℂ :=
  if h : MemLp f 2 volume then (schrodL2 t (h.toLp f) : R3 → ℂ) else 0

lemma schrodFun_of_memLp (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    schrodFun t f = (schrodL2 t (hf.toLp f) : R3 → ℂ) := by
  simp [schrodFun, hf]

lemma aestronglyMeasurable_schrodFun (t : ℝ) (f : R3 → ℂ) :
    AEStronglyMeasurable (schrodFun t f) volume := by
  by_cases h : MemLp f 2 volume
  · rw [schrodFun_of_memLp t h]; exact Lp.aestronglyMeasurable _
  · simp [schrodFun, h]; exact aestronglyMeasurable_zero

lemma schrodFun_L2_isometry (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    ∫⁻ x, ENNReal.ofReal (‖schrodFun t f x‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) := by
  rw [schrodFun_of_memLp t hf]
  have hnorm : ‖schrodL2 t (hf.toLp f)‖ = ‖hf.toLp f‖ := (schrodL2 t).norm_map _
  have hsq : ∀ g : L2R3, ∫⁻ x, ENNReal.ofReal (‖(g : R3 → ℂ) x‖ ^ 2) =
      ENNReal.ofReal (‖g‖ ^ 2) := fun g => by
    have he := Lp.norm_def g
    have h2 : eLpNorm (g : R3 → ℂ) 2 volume =
        (∫⁻ x, ENNReal.ofReal (‖(g : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        rpow_two]
    have hfin : eLpNorm (g : R3 → ℂ) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top g
    rw [he, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
      h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hsq, hnorm, ← hsq]
  refine lintegral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

lemma schrodFun_add_ae (t : ℝ) {f₁ f₂ : R3 → ℂ} (h₁ : MemLp f₁ 2 volume) (h₂ : MemLp f₂ 2 volume) :
    ∀ᵐ x, ‖schrodFun t (f₁ + f₂) x‖ ≤ ‖schrodFun t f₁ x‖ + ‖schrodFun t f₂ x‖ := by
  have h12 : MemLp (f₁ + f₂) 2 volume := h₁.add h₂
  rw [schrodFun_of_memLp t h12, schrodFun_of_memLp t h₁, schrodFun_of_memLp t h₂]
  have hto : h12.toLp (f₁ + f₂) = h₁.toLp f₁ + h₂.toLp f₂ := by
    apply Lp.ext
    filter_upwards [h12.coeFn_toLp, Lp.coeFn_add (h₁.toLp f₁) (h₂.toLp f₂),
      h₁.coeFn_toLp, h₂.coeFn_toLp] with x ha hb hc hd
    rw [ha, hb, Pi.add_apply, Pi.add_apply, hc, hd]
  rw [hto, map_add]
  filter_upwards [Lp.coeFn_add (schrodL2 t (h₁.toLp f₁)) (schrodL2 t (h₂.toLp f₂))] with x hx
  rw [hx, Pi.add_apply]
  exact norm_add_le _ _

lemma norm_fourierChar_coe (r : ℝ) : ‖(Real.fourierChar r : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (Real.fourierChar r).2

/-- On `L¹ ∩ L²`, the `L²` Fourier transform agrees a.e. with the integral Fourier transform `𝓕 f`. -/
lemma fourierL2_eq_ae_fourier {f : R3 → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f := by
  have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf1
  have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := fun ξ => by
    rw [Real.fourier_eq]
    calc ‖∫ x, Real.fourierChar (-⟪x, ξ⟫_ℝ) • f x‖
        ≤ ∫ x, ‖Real.fourierChar (-⟪x, ξ⟫_ℝ) • f x‖ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖f x‖ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp [Circle.smul_def, norm_fourierChar_coe]
  have hdiff_loc : LocallyIntegrable
      (fun ξ => ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) volume :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFf_cont.locallyIntegrable
  suffices hzero : (fun ξ => ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 by
    filter_upwards [hzero] with ξ hξ; exact sub_eq_zero.mp hξ
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_smth hg_supp => ?_
  let ψ : SchwartzMap R3 ℂ :=
    (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smth)
  have hψ_apply : ∀ ξ, (ψ : R3 → ℂ) ξ = (g ξ : ℂ) := fun _ => rfl
  have hψ_real : ∀ ξ, starRingEnd ℂ ((ψ : R3 → ℂ) ξ) = (g ξ : ℂ) := fun ξ => by
    rw [hψ_apply, Complex.conj_ofReal]
  have hinner_eq : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
      ∫ ξ, g ξ • 𝓕 f ξ := by
    have hadj : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
        inner ℂ ((𝓕⁻ ψ).toLp 2 volume) (hf2.toLp f) := by
      have h1 := (Lp.fourierTransformₗᵢ R3 ℂ).symm.inner_map_map
        (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))
      rw [LinearIsometryEquiv.symm_apply_apply] at h1
      rw [← h1]
      congr 1
      exact SchwartzMap.toLp_fourierInv_eq ψ
    rw [hadj, L2.inner_def]
    have hL2_int : ∫ x, inner ℂ (((𝓕⁻ ψ).toLp 2 volume : R3 → ℂ) x) ((hf2.toLp f : R3 → ℂ) x) =
        ∫ x, starRingEnd ℂ (((𝓕⁻ ψ : SchwartzMap R3 ℂ) : R3 → ℂ) x) * f x := by
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ ψ) 2 volume, hf2.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [hL2_int]
    have hconj_finv : ∀ x, starRingEnd ℂ (((𝓕⁻ ψ : SchwartzMap R3 ℂ) : R3 → ℂ) x) =
        ∫ ξ, Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ) := fun x => by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
      congr 1
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
      congr 1; simp [real_inner_comm x ξ, mul_comm, map_ofNat]
    simp_rw [hconj_finv]
    have hprod_int : Integrable (Function.uncurry fun x ξ : R3 =>
        (Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
      have hm : AEStronglyMeasurable (Function.uncurry fun x ξ : R3 =>
          (Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
        have hc1 : Continuous (fun p : R3 × R3 => Real.fourierChar (-⟪p.1, p.2⟫_ℝ) • (g p.2 : ℂ)) :=
          (Real.continuous_fourierChar.comp (continuous_inner.neg)).smul
            (Complex.continuous_ofReal.comp (hg_smth.continuous.comp continuous_snd))
        exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_fst)
      have hdom : Integrable (Function.uncurry fun x ξ : R3 => ‖f x‖ * ‖(g ξ : ℂ)‖) (volume.prod volume) :=
        hf1.norm.mul_prod (ψ.integrable.norm)
      refine hdom.mono' hm (Eventually.of_forall fun ⟨x, ξ⟩ => ?_)
      simp [Function.uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
    have hfub : ∫ x, (∫ ξ, Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
        ∫ ξ, (g ξ : ℂ) * 𝓕 f ξ := by
      have hpull : ∀ x, (∫ ξ, Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
          ∫ ξ, (Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x :=
        fun x => (integral_mul_const _ _).symm
      simp_rw [hpull]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [hfub]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Complex.real_smul]
  have hinner_lhs : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
      ∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with ξ hξ
    rw [hξ, RCLike.inner_apply, hψ_real, Complex.real_smul, mul_comm]
  have hint1 : Integrable (fun ξ => g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) volume := by
    have h1 : Integrable (fun ξ => (ψ : R3 → ℂ) ξ * ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) volume :=
      (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [hψ_apply, Complex.real_smul]
  have hint2 : Integrable (fun ξ => g ξ • 𝓕 f ξ) volume := by
    refine (ψ.integrable.norm.const_mul (∫ x, ‖f x‖)).mono' ?_ ?_
    · exact (hg_smth.continuous.smul hFf_cont).aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => by
        rw [norm_smul, Real.norm_eq_abs, hψ_apply, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (abs_nonneg _)
  have hsub_eq : ∫ ξ, g ξ • (((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) =
      (∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) -
      ∫ ξ, g ξ • 𝓕 f ξ := by
    simp_rw [smul_sub]
    exact integral_sub hint1 hint2
  rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

/-- On `L¹ ∩ L²`, the `L²` inverse Fourier transform agrees a.e. with `𝓕⁻ g`. -/
lemma fourierInvL2_eq_ae_fourierInv {g : R3 → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  have hFg_cont : Continuous (𝓕⁻ g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂.neg hg1
  have hFg_bdd : ∀ x, ‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖ := fun x => by
    rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp [Circle.smul_def, norm_fourierChar_coe]
  have hdiff_loc : LocallyIntegrable
      (fun x => (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) volume :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFg_cont.locallyIntegrable
  suffices hzero : (fun x => (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) =ᵐ[volume] 0 by
    filter_upwards [hzero] with x hx; exact sub_eq_zero.mp hx
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun h hh_smth hh_supp => ?_
  let ψ : SchwartzMap R3 ℂ :=
    (hh_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hh_smth)
  have hψ_apply : ∀ x, (ψ : R3 → ℂ) x = (h x : ℂ) := fun _ => rfl
  have hψ_real : ∀ x, starRingEnd ℂ ((ψ : R3 → ℂ) x) = (h x : ℂ) := fun x => Complex.conj_ofReal _
  have hinner_eq : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
      ∫ x, h x • 𝓕⁻ g x := by
    have hadj : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
        inner ℂ ((𝓕 ψ).toLp 2 volume) (hg2.toLp g) := by
      have h1 := (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map
        (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g))
      rw [LinearIsometryEquiv.apply_symm_apply] at h1
      rw [← h1]
      congr 1
      exact SchwartzMap.toLp_fourier_eq ψ
    rw [hadj, L2.inner_def]
    have hL2_int : ∫ ξ, inner ℂ (((𝓕 ψ).toLp 2 volume : R3 → ℂ) ξ) ((hg2.toLp g : R3 → ℂ) ξ) =
        ∫ ξ, starRingEnd ℂ (((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) * g ξ := by
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp (𝓕 ψ) 2 volume, hg2.coeFn_toLp] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [hL2_int]
    have hconj_f : ∀ ξ, starRingEnd ℂ (((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) =
        ∫ x, Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ) := fun ξ => by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
      congr 1
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
      congr 1; simp [mul_comm, map_ofNat]
    simp_rw [hconj_f]
    have hprod_int : Integrable (Function.uncurry fun ξ x : R3 =>
        (Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
      have hm : AEStronglyMeasurable (Function.uncurry fun ξ x : R3 =>
          (Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
        have hc1 : Continuous (fun p : R3 × R3 => Real.fourierChar ⟪p.2, p.1⟫_ℝ • (h p.2 : ℂ)) :=
          (Real.continuous_fourierChar.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst))).smul
            (Complex.continuous_ofReal.comp (hh_smth.continuous.comp continuous_snd))
        exact hc1.aestronglyMeasurable.mul (hg1.aestronglyMeasurable.comp_fst)
      have hdom : Integrable (Function.uncurry fun ξ x : R3 => ‖g ξ‖ * ‖(h x : ℂ)‖) (volume.prod volume) :=
        hg1.norm.mul_prod (ψ.integrable.norm)
      refine hdom.mono' hm (Eventually.of_forall fun ⟨ξ, x⟩ => ?_)
      simp [Function.uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
    have hfub : ∫ ξ, (∫ x, Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
        ∫ x, (h x : ℂ) * 𝓕⁻ g x := by
      have hpull : ∀ ξ, (∫ x, Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
          ∫ x, (Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ :=
        fun ξ => (integral_mul_const _ _).symm
      simp_rw [hpull]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Real.fourierInv_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul, real_inner_comm ξ x]; ring
    rw [hfub]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [Complex.real_smul]
  have hinner_lhs : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
      ∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with x hx
    rw [hx, RCLike.inner_apply, hψ_real, Complex.real_smul, mul_comm]
  have hint1 : Integrable (fun x => h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) volume := by
    have h1 : Integrable (fun x => (ψ : R3 → ℂ) x * (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) volume :=
      (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only; rw [hψ_apply, Complex.real_smul]
  have hint2 : Integrable (fun x => h x • 𝓕⁻ g x) volume := by
    refine (ψ.integrable.norm.const_mul (∫ ξ, ‖g ξ‖)).mono' ?_ ?_
    · exact (hh_smth.continuous.smul hFg_cont).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs, hψ_apply, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hFg_bdd x) (abs_nonneg _)
  have hsub_eq : ∫ x, h x • ((((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) =
      (∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) -
      ∫ x, h x • 𝓕⁻ g x := by
    simp_rw [smul_sub]
    exact integral_sub hint1 hint2
  rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

/-- 3D Schrödinger dispersive estimate `L¹ → L^∞`:
for `t ≠ 0` and `f ∈ L¹ ∩ L²`, `‖e^{i t Δ} f‖_{L^∞} ≤ (4 π |t|)^{-3/2} ‖f‖_{L¹}`. -/
lemma schrodFun_dispersive_L1_Linf {t : ℝ} (ht : t ≠ 0) {f : R3 → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∀ᵐ x, ‖schrodFun t f x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
  have hFf_eq : ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f :=
    fourierL2_eq_ae_fourier hf1 hf2
  have hFf_L2 : MemLp (𝓕 f) 2 volume := (Lp.memLp _).ae_eq hFf_eq
  have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf1
  have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ y, ‖f y‖ := fun ξ => by
    rw [Real.fourier_eq]
    calc ‖∫ y, Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y‖
        ≤ ∫ y, ‖Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y‖ := norm_integral_le_integral_norm _
      _ = ∫ y, ‖f y‖ := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp [Circle.smul_def, norm_fourierChar_coe]
  let b : ℕ → ℂ := fun n => ((4 * π ^ 2 : ℝ) : ℂ) * (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hb_re : ∀ n : ℕ, 0 < (b n).re := fun n => by
    have hre : (b n).re = 4 * π ^ 2 * (1 / ((n : ℝ) + 1)) := by
      dsimp only [b]
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]; positivity
  have hb_norm_ge : ∀ n : ℕ, 4 * π ^ 2 * |t| ≤ ‖b n‖ := fun n => by
    dsimp only [b]
    have h1 : ‖((4 * π ^ 2 : ℝ) : ℂ)‖ = 4 * π ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : |t| ≤ ‖(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have him : (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      calc |t| = |(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im| := by rw [him]
        _ ≤ ‖(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
    rw [norm_mul, h1]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  let m : ℕ → R3 → ℂ := fun n ξ => Complex.exp (-(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
  have hm_norm_le : ∀ n ξ, ‖m n ξ‖ ≤ 1 := fun n ξ => by
    dsimp only [m]
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hre : (-(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -((b n).re * ‖ξ‖ ^ 2) := by
      rw [mul_comm, Complex.re_ofReal_mul, Complex.neg_re]; ring
    rw [hre]; nlinarith [hb_re n, sq_nonneg ‖ξ‖]
  have hm_int : ∀ n, Integrable (m n) volume := fun n => by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R3) (hb_re n) 0 0
    simpa [m] using h
  have hm_cont : ∀ n, Continuous (m n) := fun n =>
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2)))
  let g : ℕ → R3 → ℂ := fun n ξ => m n ξ * 𝓕 f ξ
  have hg1 : ∀ n, Integrable (g n) volume := fun n => by
    refine ((hm_int n).norm.const_mul (∫ y, ‖f y‖)).mono' ?_ ?_
    · exact ((hm_cont n).mul hFf_cont).aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => by
        dsimp only [g]
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (norm_nonneg _)
  have hg2 : ∀ n, MemLp (g n) 2 volume := fun n => by
    refine hFf_L2.mono ((hm_cont n).mul hFf_cont).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm_norm_le n ξ)
  have hpoint_bdd : ∀ n x, ‖𝓕⁻ (g n) x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
    intro n x
    have hprod_int : Integrable (Function.uncurry fun ξ y : R3 =>
        Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
      have hm_meas : AEStronglyMeasurable (Function.uncurry fun ξ y : R3 =>
          Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
        have hc1 : Continuous (fun p : R3 × R3 =>
            Real.fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) := by
          have hc_f1 : Continuous (fun p : R3 × R3 => Real.fourierChar ⟪x, p.1⟫_ℝ) :=
            Real.continuous_fourierChar.comp (continuous_const.inner continuous_fst)
          have hc_f2 : Continuous (fun p : R3 × R3 => (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ)) :=
            continuous_subtype_val.comp
              (Real.continuous_fourierChar.comp ((continuous_snd.inner continuous_fst).neg))
          exact hc_f1.smul (((hm_cont n).comp continuous_fst).mul hc_f2)
        have heq : (Function.uncurry fun ξ y : R3 =>
            Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y))) =
            fun p : R3 × R3 => (Real.fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) * f p.2 := by
          ext ⟨ξ, y⟩; simp [Function.uncurry, Circle.smul_def, mul_assoc]
        rw [heq]
        exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_snd)
      have hdom : Integrable (Function.uncurry fun ξ y : R3 => ‖m n ξ‖ * ‖f y‖) (volume.prod volume) :=
        (hm_int n).norm.mul_prod hf1.norm
      refine hdom.mono' hm_meas (Eventually.of_forall fun ⟨ξ, y⟩ => ?_)
      simp [Function.uncurry, Circle.smul_def, norm_fourierChar_coe]
    have hfinv_eq : 𝓕⁻ (g n) x = ∫ y, 𝓕 (m n) (y - x) * f y := by
      rw [Real.fourierInv_eq]
      have hinner : ∀ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ • g n ξ =
          ∫ y, Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y)) := fun ξ => by
        dsimp only [g]
        rw [real_inner_comm ξ x, Real.fourier_eq, Circle.smul_def, smul_eq_mul,
          ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Circle.smul_def, smul_eq_mul]
      simp_rw [hinner]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Real.fourier_eq, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      have hchar : (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) =
          (Real.fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) := by
        rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
        congr 1
        rw [inner_sub_right, real_inner_comm ξ y, real_inner_comm ξ x]
        push_cast; ring
      calc (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (m n ξ * ((Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * f y))
          = ((Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ)) * m n ξ * f y := by ring
        _ = (Real.fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) * m n ξ * f y := by rw [hchar]
    rw [hfinv_eq]
    have hker_bdd : ∀ w : R3, ‖𝓕 (m n) w‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) := by
      intro w
      have hgf := fourier_gaussian_innerProductSpace (V := R3) (hb_re n) w
      have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
      rw [hdim] at hgf
      have hm_eq : 𝓕 (m n) w = ((π : ℂ) / b n) ^ ((3 : ℂ) / 2) *
          Complex.exp (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n) := by
        simpa [m] using hgf
      rw [hm_eq, norm_mul]
      have hexp_le : ‖Complex.exp (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        have hre : (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n).re =
            -(π ^ 2 * ‖w‖ ^ 2 * (b n).re / Complex.normSq (b n)) := by
          have hnum_eq : -(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) = ((-(π ^ 2 * ‖w‖ ^ 2) : ℝ) : ℂ) := by
            push_cast; ring
          rw [div_eq_mul_inv, hnum_eq, Complex.re_ofReal_mul, Complex.inv_re]
          ring
        rw [hre]
        have hnsq : 0 ≤ Complex.normSq (b n) := Complex.normSq_nonneg _
        have hnum : 0 ≤ π ^ 2 * ‖w‖ ^ 2 * (b n).re := mul_nonneg (by positivity) (hb_re n).le
        linarith [div_nonneg hnum hnsq]
      have hpow_le : ‖((π : ℂ) / b n) ^ ((3 : ℂ) / 2)‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) := by
        have hdiv_ne : (π : ℂ) / b n ≠ 0 := by
          apply div_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
          intro h0; have := hb_re n; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
        have hnorm_cpow : ‖((π : ℂ) / b n) ^ ((3 : ℂ) / 2)‖ = ‖(π : ℂ) / b n‖ ^ (3 / 2 : ℝ) := by
          rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.norm_exp,
            Real.rpow_def_of_pos (norm_pos_iff.mpr hdiv_ne)]
          congr 1
          have h32 : ((3 : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [h32, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.log_re]
        rw [hnorm_cpow, norm_div, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
        have hle_base : π / ‖b n‖ ≤ (4 * π * |t|)⁻¹ := by
          have h4t : 0 < 4 * π * |t| := by positivity
          have hbn_pos : 0 < ‖b n‖ := lt_of_lt_of_le (by positivity) (hb_norm_ge n)
          rw [div_le_iff₀ hbn_pos, inv_mul_eq_div, le_div_iff₀ h4t]
          have := hb_norm_ge n
          nlinarith [pi_pos, abs_pos.mpr ht]
        rw [rpow_neg (by positivity), ← inv_rpow (by positivity)]
        exact rpow_le_rpow (by positivity) hle_base (by norm_num)
      exact (mul_le_of_le_one_right (norm_nonneg _) hexp_le).trans hpow_le
    calc ‖∫ y, 𝓕 (m n) (y - x) * f y‖
        ≤ ∫ y, ‖𝓕 (m n) (y - x) * f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ‖f y‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hf1.norm.const_mul _) (Eventually.of_forall fun y => ?_)
          dsimp only; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hker_bdd (y - x)) (norm_nonneg _)
      _ = (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := integral_const_mul _ _
  have hL2_tendsto : Tendsto (fun n : ℕ =>
      (Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 n).toLp (g n))) atTop
      (𝓝 (schrodL2 t (hf2.toLp f))) := by
    have hmult_eq : schrodL2 t (hf2.toLp f) =
        (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))) := rfl
    rw [hmult_eq]
    refine ((Lp.fourierTransformₗᵢ R3 ℂ).symm.continuous.tendsto _).comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n : ℕ,
        ‖(hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))‖ ^ 2 =
        ∫ ξ, ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2 := fun n => by
      have hsub_ae : (((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) : L2R3) : R3 → ℂ) =ᵐ[volume]
          fun ξ => (m n ξ - schrodMult t ξ) * 𝓕 f ξ := by
        filter_upwards [Lp.coeFn_sub ((hg2 n).toLp (g n)) _, (hg2 n).coeFn_toLp,
          schrodMultL2_coeFn t _, hFf_eq] with ξ h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4]; dsimp only [g]; ring
      have hmem_sub := (Lp.memLp ((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)))).ae_eq hsub_ae
      have hsq_eq : ‖(hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))‖ ^ 2 =
          (∫⁻ ξ, ENNReal.ofReal (‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2)).toReal := by
        have h2 : eLpNorm (((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) : L2R3) : R3 → ℂ) 2 volume =
            (∫⁻ ξ, ENNReal.ofReal (‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat]
          congr 1
          refine lintegral_congr fun ξ => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            rpow_two]
        rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [hsq_eq]
      have hint_sq : Integrable (fun ξ => ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) volume :=
        hmem_sub.norm.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    have hsq_tendsto : Tendsto (fun n : ℕ => ∫ ξ, ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
      have hdom : Integrable (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) volume := hFf_L2.norm.integrable_sq.const_mul 4
      have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) ?_ hdom ?_ ?_
      · intro n
        exact (((hm_cont n).sub (continuous_schrodMult t)).mul hFf_cont).norm.pow 2 |>.aestronglyMeasurable
      · intro n
        exact Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
          have hle : ‖m n ξ - schrodMult t ξ‖ ≤ 2 := by
            calc ‖m n ξ - schrodMult t ξ‖ ≤ ‖m n ξ‖ + ‖schrodMult t ξ‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (hm_norm_le n ξ) (norm_schrodMult t ξ).le
              _ = 2 := by norm_num
          have hsq : ‖m n ξ - schrodMult t ξ‖ ^ 2 ≤ 4 := by
            nlinarith [norm_nonneg (m n ξ - schrodMult t ξ)]
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · refine Eventually.of_forall fun ξ => ?_
        have hm_lim : Tendsto (fun n : ℕ => m n ξ) atTop (𝓝 (schrodMult t ξ)) := by
          have hexp_lim : Tendsto (fun n : ℕ => -(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) atTop
              (𝓝 ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)) := by
            have h1n : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have h1n_c : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
              (Complex.continuous_ofReal.tendsto 0).comp h1n
            have hb_lim : Tendsto b atTop (𝓝 (((4 * π ^ 2 : ℝ) : ℂ) * ((0 : ℂ) + (t : ℂ) * Complex.I))) :=
              tendsto_const_nhds.mul (h1n_c.add tendsto_const_nhds)
            have hmul := (hb_lim.neg).mul_const ((‖ξ‖ ^ 2 : ℝ) : ℂ)
            convert hmul using 2
            push_cast; ring
          exact (Complex.continuous_exp.tendsto _).comp hexp_lim
        have hsub_lim : Tendsto (fun n : ℕ => ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
          have h1 := ((hm_lim.sub (tendsto_const_nhds (x := schrodMult t ξ))).mul_const (𝓕 f ξ)).norm.pow 2
          simpa using h1
        exact hsub_lim
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]
  have hsubseq : TendstoInMeasure volume
      (fun n : ℕ => (((Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 n).toLp (g n)) : L2R3) : R3 → ℂ))
      atTop ((schrodL2 t (hf2.toLp f) : L2R3) : R3 → ℂ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
      (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hL2_tendsto)
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨φ, _hφ_mono, hφ_ae⟩ := hsubseq.exists_seq_tendsto_ae
  rw [schrodFun_of_memLp t hf2]
  have hfinv_all : ∀ᵐ x, ∀ n : ℕ,
      (((Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 (φ n)).toLp (g (φ n))) : L2R3) : R3 → ℂ) x =
      𝓕⁻ (g (φ n)) x :=
    ae_all_iff.mpr fun n => fourierInvL2_eq_ae_fourierInv (hg1 (φ n)) (hg2 (φ n))
  filter_upwards [hφ_ae, hfinv_all] with x hx_lim hx_eq
  have hnorm_lim : Tendsto (fun n => ‖𝓕⁻ (g (φ n)) x‖) atTop (𝓝 ‖(schrodL2 t (hf2.toLp f) : R3 → ℂ) x‖) := by
    refine hx_lim.norm.congr fun n => ?_
    rw [hx_eq n]
  exact le_of_tendsto' hnorm_lim fun n => hpoint_bdd (φ n) x

/-- Interpolated 3D Schrödinger dispersive estimate `L^{r'} → L^r` for any `2 < r`. -/
lemma schrodFun_dispersive_Lr {t r : ℝ} (ht : t ≠ 0) (hr : 2 < r)
    {f : R3 → ℂ} (hf_L2 : MemLp f 2 volume)
    (hf_int : Integrable (fun x => ‖f x‖ ^ (r / (r - 1))) volume) :
    ∫⁻ x, ENNReal.ofReal (‖schrodFun t f x‖ ^ r) ≤
      ENNReal.ofReal (4 * r * 2 ^ (r - 2) / (r - 2) *
        ((4 * π * |t|) ^ (-(3 / 2 : ℝ))) ^ (r - 2) *
        (∫ x, ‖f x‖ ^ (r / (r - 1))) ^ (r - 1)) := by
  exact real_interpolation_L1_L2 volume
    (M := (4 * π * |t|) ^ (-(3 / 2 : ℝ))) (r := r) (by positivity) hr
    (fun g _ => aestronglyMeasurable_schrodFun t g)
    (fun f₁ f₂ h₁ h₂ => schrodFun_add_ae t h₁ h₂)
    (fun g hg1 hg2 => schrodFun_dispersive_L1_Linf ht hg1 hg2)
    (fun g hg2 => (schrodFun_L2_isometry t hg2).le)
    hf_L2 hf_int

end SchrodingerPropagator

section StrichartzEstimates

open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace

/- Strong continuity of `schrodL2` and properties of the `L^r` norm on `L2R3` -/

lemma continuous_schrodL2_apply (f : L2R3) : Continuous (fun t : ℝ => schrodL2 t f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set g : L2R3 := Lp.fourierTransformₗᵢ R3 ℂ f
  have hnorm_sq : ∀ t : ℝ, ‖schrodL2 t f - schrodL2 t₀ f‖ ^ 2 =
      ∫ ξ, ‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2 := fun t => by
    have h1 : ‖schrodL2 t f - schrodL2 t₀ f‖ = ‖schrodMultL2 t g - schrodMultL2 t₀ g‖ := by
      have hsub : schrodL2 t f - schrodL2 t₀ f =
          (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t g - schrodMultL2 t₀ g) := by
        rw [map_sub]; rfl
      rw [hsub, (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map]
    rw [h1]
    have hsub_ae : ((schrodMultL2 t g - schrodMultL2 t₀ g : L2R3) : R3 → ℂ) =ᵐ[volume]
        fun ξ => (schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ := by
      filter_upwards [Lp.coeFn_sub (schrodMultL2 t g) (schrodMultL2 t₀ g),
        schrodMultL2_coeFn t g, schrodMultL2_coeFn t₀ g] with ξ h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; ring
    have hmem := (Lp.memLp (schrodMultL2 t g - schrodMultL2 t₀ g)).ae_eq hsub_ae
    have h2 : eLpNorm ((schrodMultL2 t g - schrodMultL2 t₀ g : L2R3) : R3 → ℂ) 2 volume =
        (∫⁻ ξ, ENNReal.ofReal (‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr fun ξ => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
    have hsq : ‖schrodMultL2 t g - schrodMultL2 t₀ g‖ ^ 2 =
        (∫⁻ ξ, ENNReal.ofReal (‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)).toReal := by
      rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hsq, ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hsq_lim : Tendsto (fun t : ℝ => ∫ ξ, ‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have hdom : Integrable (fun ξ => 4 * ‖(g : R3 → ℂ) ξ‖ ^ 2) volume :=
      (Lp.memLp g).norm.integrable_sq.const_mul 4
    have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => 4 * ‖(g : R3 → ℂ) ξ‖ ^ 2)
      ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun t =>
        (((continuous_schrodMult t).sub (continuous_schrodMult t₀)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable g)).norm.pow 2
    · exact Eventually.of_forall fun t => Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hle : ‖schrodMult t ξ - schrodMult t₀ ξ‖ ≤ 2 := by
          calc ‖schrodMult t ξ - schrodMult t₀ ξ‖ ≤ ‖schrodMult t ξ‖ + ‖schrodMult t₀ ξ‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_schrodMult, norm_schrodMult]; norm_num
        have hsq : ‖schrodMult t ξ - schrodMult t₀ ξ‖ ^ 2 ≤ 4 := by
          nlinarith [norm_nonneg (schrodMult t ξ - schrodMult t₀ ξ)]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · refine Eventually.of_forall fun ξ => ?_
      have hc : Continuous (fun t : ℝ => schrodMult t ξ) := by
        unfold schrodMult
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
      have h1 := (((hc.tendsto t₀).sub (tendsto_const_nhds (x := schrodMult t₀ ξ))).mul_const
        ((g : R3 → ℂ) ξ)).norm.pow 2
      simpa using h1
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun t => ?_
  dsimp only [Function.comp_apply]
  rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]

lemma continuous_schrodL2_uncurry : Continuous (fun p : ℝ × L2R3 => schrodL2 p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨t₀, f₀⟩ ε hε
  have hc := Metric.continuous_iff.mp (continuous_schrodL2_apply f₀) t₀ (ε / 2) (by linarith)
  obtain ⟨δ, hδ, hδ_spec⟩ := hc
  refine ⟨min δ (ε / 2), lt_min hδ (by linarith), fun ⟨t, f⟩ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : dist (schrodL2 t f) (schrodL2 t f₀) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub, (schrodL2 t).norm_map, ← dist_eq_norm]
    exact hdist.2.trans_le (min_le_right _ _)
  have h2 : dist (schrodL2 t f₀) (schrodL2 t₀ f₀) < ε / 2 :=
    hδ_spec t (hdist.1.trans_le (min_le_left _ _))
  exact (dist_triangle _ (schrodL2 t f₀) _).trans_lt (by linarith)

lemma aestronglyMeasurable_schrodL2_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {t : X → ℝ} {F : X → L2R3}
    (ht : AEStronglyMeasurable t μ) (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun x => schrodL2 (t x) (F x)) μ := by
  let t₀ := ht.mk t
  let F₀ := hF.mk F
  have ht₀ := ht.stronglyMeasurable_mk
  have hF₀ := hF.stronglyMeasurable_mk
  refine ⟨fun x => schrodL2 (t₀ x) (F₀ x), ?_, ?_⟩
  · refine stronglyMeasurable_of_tendsto atTop
      (f := fun n x => schrodL2 (ht₀.approx n x) (hF₀.approx n x))
      (fun n => ((ht₀.approx n).pair (hF₀.approx n) |>.map
        (fun p : ℝ × L2R3 => schrodL2 p.1 p.2)).stronglyMeasurable) ?_
    rw [tendsto_pi_nhds]
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := Metric.tendsto_atTop.mp (hF₀.tendsto_approx x) (ε / 2) (by linarith)
    have h2 := Metric.tendsto_atTop.mp
      (((continuous_schrodL2_apply (F₀ x)).tendsto (t₀ x)).comp (ht₀.tendsto_approx x))
      (ε / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := h2
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have ha : dist (schrodL2 (ht₀.approx n x) (hF₀.approx n x)) (schrodL2 (ht₀.approx n x) (F₀ x)) < ε / 2 := by
      rw [dist_eq_norm, ← map_sub, (schrodL2 _).norm_map, ← dist_eq_norm]
      exact hN₁ n (le_trans (le_max_left _ _) hn)
    have hb : dist (schrodL2 (ht₀.approx n x) (F₀ x)) (schrodL2 (t₀ x) (F₀ x)) < ε / 2 :=
      hN₂ n (le_trans (le_max_right _ _) hn)
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  · filter_upwards [ht.ae_eq_mk, hF.ae_eq_mk] with x h1 h2
    rw [h1, h2]

lemma aestronglyMeasurable_schrodL2_neg {F : ℝ → L2R3} {μ : Measure ℝ}
    (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun s => schrodL2 (-s) (F s)) μ :=
  aestronglyMeasurable_schrodL2_comp continuous_neg.aestronglyMeasurable hF

lemma integrableOn_schrodL2_neg {F : ℝ → L2R3} {E : Set ℝ}
    (hF : IntegrableOn F E volume) :
    IntegrableOn (fun s => schrodL2 (-s) (F s)) E volume :=
  hF.norm.mono' (aestronglyMeasurable_schrodL2_neg hF.aestronglyMeasurable)
    (Eventually.of_forall fun s => by rw [(schrodL2 (-s)).norm_map])

/-- The `r`-th power of the `L^r(ℝ³)` norm of an element of `L²(ℝ³)`. -/
noncomputable def L2LrPow (r : ℝ) (v : L2R3) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r)

/-- The `L^r(ℝ³)` norm (in `ℝ≥0∞`) of an element of `L²(ℝ³)`. -/
noncomputable def L2LrNorm (r : ℝ) (v : L2R3) : ℝ≥0∞ :=
  (L2LrPow r v) ^ (1 / r)

lemma L2LrPow_eq_of_ae_eq {r : ℝ} {v : L2R3} {f : R3 → ℂ} (h : (v : R3 → ℂ) =ᵐ[volume] f) :
    L2LrPow r v = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ r) := by
  unfold L2LrPow
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx; rw [hx]

lemma L2LrNorm_eq_of_ae_eq {r : ℝ} {v : L2R3} {f : R3 → ℂ} (h : (v : R3 → ℂ) =ᵐ[volume] f) :
    L2LrNorm r v = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ r)) ^ (1 / r) := by
  unfold L2LrNorm; rw [L2LrPow_eq_of_ae_eq h]

lemma L2LrPow_zero {r : ℝ} (hr : 0 < r) : L2LrPow r 0 = 0 := by
  rw [L2LrPow_eq_of_ae_eq (Lp.coeFn_zero ℂ 2 volume)]
  simp [Real.zero_rpow hr.ne']

lemma L2LrNorm_zero {r : ℝ} (hr : 0 < r) : L2LrNorm r 0 = 0 := by
  unfold L2LrNorm; rw [L2LrPow_zero hr, ENNReal.zero_rpow_of_pos (by positivity)]

lemma L2LrPow_eq_zero_iff {r : ℝ} (hr : 0 < r) (v : L2R3) : L2LrPow r v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    have hm : AEMeasurable (fun x => ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r)) volume :=
      (((Lp.aestronglyMeasurable v).norm.aemeasurable).pow_const r).ennreal_ofReal
    have hae := (lintegral_eq_zero_iff' hm).mp h0
    apply Lp.ext
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 volume] with x hx hz
    rw [hz, Pi.zero_apply]
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
    by_contra hne
    have hpos : 0 < ‖(v : R3 → ℂ) x‖ := norm_pos_iff.mpr hne
    exact not_lt.mpr hx (rpow_pos_of_pos hpos r)
  · intro h0; rw [h0, L2LrPow_zero hr]

lemma L2LrNorm_eq_zero_iff {r : ℝ} (hr : 0 < r) (v : L2R3) : L2LrNorm r v = 0 ↔ v = 0 := by
  unfold L2LrNorm
  rw [ENNReal.rpow_eq_zero_iff]
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, hneg⟩)
    · exact (L2LrPow_eq_zero_iff hr v).mp h0
    · linarith [show (0 : ℝ) < 1 / r by positivity]
  · intro h0; left; exact ⟨(L2LrPow_eq_zero_iff hr v).mpr h0, by positivity⟩

lemma L2LrNorm_smul {r : ℝ} (hr : 0 < r) (c : ℂ) (v : L2R3) :
    L2LrNorm r (c • v) = ENNReal.ofReal ‖c‖ * L2LrNorm r v := by
  unfold L2LrNorm
  rw [L2LrPow_eq_of_ae_eq (Lp.coeFn_smul c v)]
  have h1 : ∀ x, ENNReal.ofReal (‖(c • (v : R3 → ℂ)) x‖ ^ r) =
      ENNReal.ofReal (‖c‖ ^ r) * ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r) := fun x => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_rpow (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg _) _)]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (norm_nonneg _) _) (by positivity),
    ← rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', rpow_one]
  rfl

lemma L2LrNorm_add_le {r : ℝ} (hr : 1 ≤ r) (v₁ v₂ : L2R3) :
    L2LrNorm r (v₁ + v₂) ≤ L2LrNorm r v₁ + L2LrNorm r v₂ := by
  have hr_pos : 0 < r := by linarith
  have h1 : L2LrNorm r (v₁ + v₂) ≤
      (∫⁻ x, (ENNReal.ofReal ‖(v₁ : R3 → ℂ) x‖ + ENNReal.ofReal ‖(v₂ : R3 → ℂ) x‖) ^ r) ^ (1 / r) := by
    unfold L2LrNorm
    rw [L2LrPow_eq_of_ae_eq (Lp.coeFn_add v₁ v₂)]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
    rw [Pi.add_apply, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le]
    exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr_pos.le)
  have h2 := ENNReal.lintegral_Lp_add_le
    ((Lp.aestronglyMeasurable v₁).norm.aemeasurable.ennreal_ofReal)
    ((Lp.aestronglyMeasurable v₂).norm.aemeasurable.ennreal_ofReal) hr
  have hrewrite : ∀ v : L2R3,
      (∫⁻ x, (ENNReal.ofReal ‖(v : R3 → ℂ) x‖) ^ r) ^ (1 / r) = L2LrNorm r v := fun v => by
    unfold L2LrNorm L2LrPow
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
  rw [hrewrite v₁, hrewrite v₂] at h2
  exact h1.trans h2

lemma L2LrNorm_finset_sum_le {r : ℝ} (hr : 1 ≤ r) {ι : Type*} (s : Finset ι) (v : ι → L2R3) :
    L2LrNorm r (∑ i ∈ s, v i) ≤ ∑ i ∈ s, L2LrNorm r (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L2LrNorm_zero (by linarith : 0 < r)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (L2LrNorm_add_le hr _ _).trans (add_le_add le_rfl ih)

/-- Lower semicontinuity of `L2LrPow r` on `L2R3` via Fatou on an a.e.-convergent subsequence. -/
lemma L2LrPow_le_liminf {r : ℝ} (hr : 0 < r) {v : ℕ → L2R3} {w : L2R3}
    (hlim : Tendsto v atTop (𝓝 w)) :
    L2LrPow r w ≤ atTop.liminf (fun n => L2LrPow r (v n)) := by
  by_cases htop : atTop.liminf (fun n => L2LrPow r (v n)) = ⊤
  · rw [htop]; exact le_top
  obtain ⟨φ, hφ_lim, hφ_atTop⟩ := exists_seq_tendsto_liminf (f := atTop) (u := fun n => L2LrPow r (v n))
  have hvφ : Tendsto (v ∘ φ) atTop (𝓝 w) := hlim.comp hφ_atTop
  have hmeas : TendstoInMeasure volume (fun n => ((v (φ n) : L2R3) : R3 → ℂ)) atTop ((w : R3 → ℂ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
      (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hvφ
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hfatou : L2LrPow r w ≤ atTop.liminf (fun n => L2LrPow r (v (φ (ψ n)))) := by
    unfold L2LrPow
    have hpt : (fun x => ENNReal.ofReal (‖(w : R3 → ℂ) x‖ ^ r)) =ᵐ[volume]
        fun x => atTop.liminf (fun n => ENNReal.ofReal (‖(v (φ (ψ n)) : R3 → ℂ) x‖ ^ r)) := by
      filter_upwards [hψ_ae] with x hx
      have hc : Continuous (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ r)) :=
        ENNReal.continuous_ofReal.comp (continuous_norm.rpow_const fun _ => Or.inr hr.le)
      exact ((hc.tendsto _).comp hx).liminf_eq.symm
    rw [lintegral_congr_ae hpt]
    exact lintegral_liminf_le' fun n =>
      (((Lp.aestronglyMeasurable _).norm.aemeasurable).pow_const r).ennreal_ofReal
  have hsub_lim : atTop.liminf (fun n => L2LrPow r (v (φ (ψ n)))) =
      atTop.liminf (fun n => L2LrPow r (v n)) :=
    (hφ_lim.comp hψ_mono.tendsto_atTop).liminf_eq
  rw [hsub_lim] at hfatou
  exact hfatou

lemma L2LrNorm_le_liminf {r : ℝ} (hr : 0 < r) {v : ℕ → L2R3} {w : L2R3}
    (hlim : Tendsto v atTop (𝓝 w)) :
    L2LrNorm r w ≤ atTop.liminf (fun n => L2LrNorm r (v n)) := by
  have hpow := L2LrPow_le_liminf hr hlim
  have hmono := ENNReal.rpow_le_rpow hpow (by positivity : 0 ≤ 1 / r)
  refine hmono.trans_eq ?_
  have hc : Continuous (fun x : ℝ≥0∞ => x ^ (1 / r)) := ENNReal.continuous_rpow_const
  exact (Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ (1 / r))
    (fun a b hab => ENNReal.rpow_le_rpow hab (by positivity))
    (fun n => L2LrPow r (v n)) hc.continuousAt)

lemma isClosed_L2LrPow_le {r : ℝ} (hr : 0 < r) (c : ℝ≥0∞) :
    IsClosed {v : L2R3 | L2LrPow r v ≤ c} := by
  rw [← isSeqClosed_iff_isClosed]
  intro v w hv hlim
  exact (L2LrPow_le_liminf hr hlim).trans (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hv).frequently)

lemma measurable_L2LrNorm_comp {r : ℝ} (hr : 0 < r) {X : Type*} [MeasurableSpace X]
    {f : X → L2R3} (hf : StronglyMeasurable f) :
    Measurable (fun x => L2LrNorm r (f x)) := by
  let _ : MeasurableSpace L2R3 := borel L2R3
  have _ : BorelSpace L2R3 := ⟨rfl⟩
  have hm_pow : Measurable (L2LrPow r) := by
    refine measurable_of_Ioi fun c => ?_
    have hopen : IsOpen (L2LrPow r ⁻¹' Ioi c) := by
      have heq : L2LrPow r ⁻¹' Ioi c = {v : L2R3 | L2LrPow r v ≤ c}ᶜ := by
        ext v; simp [Set.mem_Ioi, not_le]
      rw [heq]
      exact (isClosed_L2LrPow_le hr c).isOpen_compl
    exact hopen.measurableSet
  exact (hm_pow.pow_const (1 / r)).comp hf.measurable

/-- Dispersive estimate `L^{r'} → L^r` expressed directly on `L2R3` via `L2LrNorm`. -/
lemma L2LrNorm_schrodL2_dispersive {t r : ℝ} (ht : t ≠ 0) (hr : 2 < r) (v : L2R3) :
    L2LrNorm r (schrodL2 t v) ≤
      ENNReal.ofReal ((4 * r * 2 ^ (r - 2) / (r - 2) *
        (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2))) ^ (1 / r) *
        |t| ^ (-(3 / 2 : ℝ) * (1 - 2 / r))) *
      L2LrNorm (r / (r - 1)) v := by
  have hr_pos : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hr2 : 0 < r - 2 := by linarith
  set r' : ℝ := r / (r - 1) with hr'_def
  have hr'_pos : 0 < r' := by positivity
  by_cases htop : L2LrNorm r' v = ⊤
  · rw [htop, ENNReal.mul_top]
    · exact le_top
    · apply ne_of_gt; rw [ENNReal.ofReal_pos]
      have h1 : 0 < 4 * r * 2 ^ (r - 2) / (r - 2) := by positivity
      have h2 : 0 < (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2)) := rpow_pos_of_pos (by positivity) _
      have h3 : 0 < |t| ^ (-(3 / 2 : ℝ) * (1 - 2 / r)) := rpow_pos_of_pos (abs_pos.mpr ht) _
      positivity
  have hpow_ne_top : L2LrPow r' v ≠ ⊤ := by
    intro h
    apply htop
    unfold L2LrNorm; rw [h, ENNReal.top_rpow_of_pos (by positivity)]
  have hf_int : Integrable (fun x => ‖(v : R3 → ℂ) x‖ ^ r') volume := by
    refine ⟨(((Lp.aestronglyMeasurable v).norm.aemeasurable).pow_const r').aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
    exact hpow_ne_top.lt_top
  have hdisp := schrodFun_dispersive_Lr ht hr (Lp.memLp v) hf_int
  have hv_eq : (Lp.memLp v).toLp (v : R3 → ℂ) = v := Lp.toLp_coeFn v (Lp.memLp v)
  rw [schrodFun_of_memLp t (Lp.memLp v), hv_eq] at hdisp
  have hpow : L2LrPow r (schrodL2 t v) ≤
      ENNReal.ofReal (4 * r * 2 ^ (r - 2) / (r - 2) *
        ((4 * π * |t|) ^ (-(3 / 2 : ℝ))) ^ (r - 2) *
        (∫ x, ‖(v : R3 → ℂ) x‖ ^ r') ^ (r - 1)) := hdisp
  have hint_nn : 0 ≤ ∫ x, ‖(v : R3 → ℂ) x‖ ^ r' :=
    integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
  have hL2LrNorm_v : L2LrNorm r' v = ENNReal.ofReal ((∫ x, ‖(v : R3 → ℂ) x‖ ^ r') ^ (1 / r')) := by
    unfold L2LrNorm L2LrPow
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int
      (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]
  rw [hL2LrNorm_v]
  unfold L2LrNorm
  refine (ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    ← rpow_mul (by positivity), ← rpow_mul hint_nn,
    mul_rpow (by positivity) (abs_nonneg t),
    mul_rpow (by positivity) (by positivity),
    ← rpow_mul (by positivity), ← rpow_mul (abs_nonneg t)]
  conv_rhs =>
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity)]
  have hexp1 : (r - 1) * (1 / r) = 1 / r' := by
    rw [hr'_def]; field_simp [hr_pos.ne', hr1.ne']
  have hexp2 : -(3 / 2 : ℝ) * ((r - 2) * (1 / r)) = -(3 / 2 : ℝ) * (1 - 2 / r) := by
    field_simp [hr_pos.ne']
  have hexp3 : -(3 / 2 : ℝ) * (r - 2) * (1 / r) = -(3 / 2 : ℝ) * ((r - 2) * (1 / r)) := by ring
  rw [hexp1, hexp3, hexp2]
  ring

/- Dual Strichartz estimate (`S^*`) -/

/-- Dual Strichartz estimate: for any 3D Schrödinger-admissible pair `(q, r)` with `2 < q, 2 < r`,
`‖∫ s in E, schrodL2 (-s) (F s)‖_{L²} ≤ C * ‖F‖_{L^{q'}(E; L^{r'})}`. -/
lemma dual_strichartz {q r : ℝ} (hq : 2 < q) (hr : 2 < r) (hadm : 2 / q + 3 / r = 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Set ℝ), MeasurableSet E →
      ∀ (F : ℝ → L2R3), IntegrableOn F E volume →
        ENNReal.ofReal ‖∫ s in E, schrodL2 (-s) (F s)‖ ≤
          ENNReal.ofReal C *
            (∫⁻ s in E, (L2LrNorm (r / (r - 1)) (F s)) ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) := by
  classical
  have hq_pos : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hr_pos : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hr2 : 0 < r - 2 := by linarith
  set q' : ℝ := q / (q - 1) with hq'_def
  set r' : ℝ := r / (r - 1) with hr'_def
  have hq'_pos : 0 < q' := by positivity
  have hr'_pos : 0 < r' := by positivity
  have hq'_gt1 : 1 < q' := by rw [hq'_def, one_lt_div hq1]; linarith
  have hr'_gt1 : 1 < r' := by rw [hr'_def, one_lt_div hr1]; linarith
  have hconj_q : q'.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hq'_gt1, ?_⟩
    rw [hq'_def]; field_simp [hq_pos.ne', hq1.ne']; ring
  have hconj_r : r.HolderConjugate r' := by
    refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
    rw [hr'_def]; field_simp [hr_pos.ne', hr1.ne']; ring
  have hadm_exp : -(3 / 2 : ℝ) * (1 - 2 / r) = -(2 / q) := by
    have : -(3 / 2 : ℝ) * (1 - 2 / r) = -(3 / 2) + 3 / r := by ring
    linarith
  obtain ⟨C_hls, hC_hls_pos, hC_hls⟩ := riesz1D_strong hq
  set C_disp : ℝ := (4 * r * 2 ^ (r - 2) / (r - 2) * (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2))) ^ (1 / r)
  have hC_disp_pos : 0 < C_disp := by
    dsimp only [C_disp]
    have h1 : 0 < 4 * r * 2 ^ (r - 2) / (r - 2) := by positivity
    have h2 : 0 < (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2)) := rpow_pos_of_pos (by positivity) _
    positivity
  set C : ℝ := Real.sqrt (C_disp * C_hls ^ (1 / q)) with hC_def
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, hC_pos, fun E hE F hF_int => ?_⟩
  by_cases htop : (∫⁻ s in E, (L2LrNorm r' (F s)) ^ q') ^ (1 / q') = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
  have hpow_ne_top : ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' ≠ ⊤ := by
    intro h; apply htop; rw [h, ENNReal.top_rpow_of_pos (by positivity)]
  let F₀ : ℝ → L2R3 := hF_int.aestronglyMeasurable.mk F
  have hF₀_sm : StronglyMeasurable F₀ := hF_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hF₀_ae : F =ᵐ[volume.restrict E] F₀ := hF_int.aestronglyMeasurable.ae_eq_mk
  let w : ℝ → ℝ := fun s => if s ∈ E then (L2LrNorm r' (F₀ s)).toReal else 0
  have hw_m : Measurable w :=
    ((measurable_L2LrNorm_comp hr'_pos hF₀_sm).ennreal_toReal).ite hE measurable_const
  have hw_nn : ∀ s, 0 ≤ w s := fun s => by dsimp only [w]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hL2_ae_ne_top : ∀ᵐ s ∂volume.restrict E, L2LrNorm r' (F₀ s) ≠ ⊤ := by
    have hfin : ∫⁻ s in E, (L2LrNorm r' (F₀ s)) ^ q' < ⊤ := by
      have heq : ∫⁻ s in E, (L2LrNorm r' (F₀ s)) ^ q' = ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' := by
        refine lintegral_congr_ae ?_
        filter_upwards [hF₀_ae] with s hs; rw [hs]
      rw [heq]; exact hpow_ne_top.lt_top
    have hae := ae_lt_top ((measurable_L2LrNorm_comp hr'_pos hF₀_sm).pow_const q') hfin.ne
    filter_upwards [hae] with s hs htop_s
    rw [htop_s, ENNReal.top_rpow_of_pos hq'_pos] at hs
    exact lt_irrefl ⊤ hs
  have hw_eq_ae : ∀ᵐ s ∂volume.restrict E, ENNReal.ofReal (w s) = L2LrNorm r' (F s) := by
    filter_upwards [ae_restrict_mem hE, hF₀_ae, hL2_ae_ne_top] with s hs hFs hne
    dsimp only [w]; rw [if_pos hs, hFs, ENNReal.ofReal_toReal hne]
  have hw_int : Integrable (fun s => (w s) ^ q') volume := by
    have hm : AEStronglyMeasurable (fun s => (w s) ^ q') volume := (hw_m.pow_const q').aestronglyMeasurable
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => rpow_nonneg (hw_nn s) _)]
    have hind : ∀ s, ENNReal.ofReal ((w s) ^ q') = E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := fun s => by
      by_cases hs : s ∈ E
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]; dsimp only [w]; rw [if_neg hs, Real.zero_rpow hq'_pos.ne', ENNReal.ofReal_zero]
    have hcongr_ind : (∫⁻ s, ENNReal.ofReal ((w s) ^ q')) =
        ∫⁻ s, E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := lintegral_congr hind
    rw [hcongr_ind, lintegral_indicator hE]
    have hcongr : ∫⁻ s in E, ENNReal.ofReal ((w s) ^ q') = ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' := by
      refine lintegral_congr_ae ?_
      filter_upwards [hw_eq_ae] with s hs
      rw [← ENNReal.ofReal_rpow_of_nonneg (hw_nn s) hq'_pos.le, hs]
    rw [hcongr]
    exact hpow_ne_top.lt_top
  have hw_int_eq : ENNReal.ofReal (∫ s, (w s) ^ q') = ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' := by
    rw [ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun s => rpow_nonneg (hw_nn s) _)]
    have hind : ∀ s, ENNReal.ofReal ((w s) ^ q') = E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := fun s => by
      by_cases hs : s ∈ E
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]; dsimp only [w]; rw [if_neg hs, Real.zero_rpow hq'_pos.ne', ENNReal.ofReal_zero]
    have hcongr_ind : (∫⁻ s, ENNReal.ofReal ((w s) ^ q')) =
        ∫⁻ s, E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := lintegral_congr hind
    rw [hcongr_ind, lintegral_indicator hE]
    refine lintegral_congr_ae ?_
    filter_upwards [hw_eq_ae] with s hs
    rw [← ENNReal.ofReal_rpow_of_nonneg (hw_nn s) hq'_pos.le, hs]
  set I : L2R3 := ∫ s in E, schrodL2 (-s) (F s) with hI_def
  have hG_int : IntegrableOn (fun s => schrodL2 (-s) (F s)) E volume := integrableOn_schrodL2_neg hF_int
  have hinner_I : inner ℂ I I = ∫ t in E, inner ℂ I (schrodL2 (-t) (F t)) := by
    have h1 := ((innerSL ℂ I).integral_comp_comm hG_int).symm
    simpa [hI_def] using h1
  have hinner_t : ∀ t : ℝ, inner ℂ I (schrodL2 (-t) (F t)) =
      ∫ s in E, inner ℂ (schrodL2 (-s) (F s)) (schrodL2 (-t) (F t)) := fun t => by
    have h1 : inner ℂ (schrodL2 (-t) (F t)) I =
        ∫ s in E, inner ℂ (schrodL2 (-t) (F t)) (schrodL2 (-s) (F s)) := by
      have h0 := ((innerSL ℂ (schrodL2 (-t) (F t))).integral_comp_comm hG_int).symm
      simpa [hI_def] using h0
    have h2 : inner ℂ I (schrodL2 (-t) (F t)) =
        starRingEnd ℂ (inner ℂ (schrodL2 (-t) (F t)) I) := (inner_conj_symm _ _).symm
    rw [h2, h1, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    exact inner_conj_symm _ _
  have hint_t_inner : IntegrableOn (fun t => ∫ s in E, ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) E volume := by
    have hdom : IntegrableOn (fun t => (∫ s in E, ‖F s‖) * ‖F t‖) E volume :=
      hF_int.norm.const_mul _
    have hm_inner : AEStronglyMeasurable
        (fun t => ∫ s in E, ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) (volume.restrict E) := by
      have harg1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ => schrodL2 (p.1 - p.2) (F p.2))
          ((volume.restrict E).prod (volume.restrict E)) :=
        aestronglyMeasurable_schrodL2_comp
          (continuous_fst.sub continuous_snd).aestronglyMeasurable
          hF_int.aestronglyMeasurable.comp_snd
      have harg2 : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.1)
          ((volume.restrict E).prod (volume.restrict E)) :=
        hF_int.aestronglyMeasurable.comp_fst
      have hjoint : AEStronglyMeasurable
          (Function.uncurry fun t s => ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖)
          ((volume.restrict E).prod (volume.restrict E)) :=
        (harg1.inner harg2).norm
      exact hjoint.integral_prod_right'
    refine hdom.mono' hm_inner (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hF_int.norm.mul_const _) (Eventually.of_forall fun s => ?_)
    calc ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
        ≤ ‖schrodL2 (t - s) (F s)‖ * ‖F t‖ := norm_inner_le_norm _ _
      _ = ‖F s‖ * ‖F t‖ := by rw [(schrodL2 (t - s)).norm_map]
  have hnorm_sq_le : ‖I‖ ^ 2 ≤
      ∫ t in E, ∫ s in E, ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ := by
    have h1 : ‖I‖ ^ 2 = ‖inner ℂ I I‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp
    have h2 : ‖inner ℂ I I‖ ≤ ∫ t in E, ‖inner ℂ I (schrodL2 (-t) (F t))‖ := by
      rw [hinner_I]; exact norm_integral_le_integral_norm _
    have h3 : ∀ t, ‖inner ℂ I (schrodL2 (-t) (F t))‖ ≤
        ∫ s in E, ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ := fun t => by
      rw [hinner_t t]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [← inner_schrodL2 t, schrodL2_comp, show t + -s = t - s by ring]
    rw [h1]
    exact h2.trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      hint_t_inner (Eventually.of_forall h3))
  have hofReal_sq : ENNReal.ofReal (‖I‖ ^ 2) ≤
      ∫⁻ t in E, ∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ := by
    have hstep1 : ENNReal.ofReal (‖I‖ ^ 2) ≤
        ENNReal.ofReal (∫ t in E, ∫ s in E, ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) :=
      ENNReal.ofReal_le_ofReal hnorm_sq_le
    refine hstep1.trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_t_inner (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)]
    refine lintegral_mono fun t => ?_
    have hint_s : IntegrableOn (fun s => ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) E volume := by
      have hdom : IntegrableOn (fun s => ‖F s‖ * ‖F t‖) E volume := hF_int.norm.mul_const _
      have hm_s : AEStronglyMeasurable (fun s => ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) (volume.restrict E) := by
        have h1 : AEStronglyMeasurable (fun s => schrodL2 (t - s) (F s)) (volume.restrict E) :=
          aestronglyMeasurable_schrodL2_comp
            (continuous_const.sub continuous_id).aestronglyMeasurable hF_int.aestronglyMeasurable
        exact (h1.inner aestronglyMeasurable_const).norm
      refine hdom.mono' hm_s (Eventually.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
          ≤ ‖schrodL2 (t - s) (F s)‖ * ‖F t‖ := norm_inner_le_norm _ _
        _ = ‖F s‖ * ‖F t‖ := by rw [(schrodL2 (t - s)).norm_map]
    rw [ofReal_integral_eq_lintegral_ofReal hint_s (Eventually.of_forall fun _ => norm_nonneg _)]
  have hinner_pt : ∀ t s : ℝ, t - s ≠ 0 →
      ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ ≤
        ENNReal.ofReal C_disp * ENNReal.ofReal (|t - s| ^ (-(2 / q))) *
          L2LrNorm r' (F s) * L2LrNorm r' (F t) := fun t s hts => by
    have hL2 : ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ ≤
        ∫ x, ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖ := by
      rw [L2.inner_def]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
    have hint_prod : Integrable (fun x => ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) volume :=
      (Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm
    have hhol : ENNReal.ofReal (∫ x, ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) ≤
        L2LrNorm r (schrodL2 (t - s) (F s)) * L2LrNorm r' (F t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_prod
        (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have heq : (fun x => ENNReal.ofReal (‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖)) =
          fun x => ENNReal.ofReal ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ENNReal.ofReal ‖(F t : R3 → ℂ) x‖ := by
        ext x; exact ENNReal.ofReal_mul (norm_nonneg _)
      rw [heq]
      have hhl := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj_r
        ((Lp.aestronglyMeasurable (schrodL2 (t - s) (F s))).norm.aemeasurable.ennreal_ofReal)
        ((Lp.aestronglyMeasurable (F t)).norm.aemeasurable.ennreal_ofReal)
      refine hhl.trans_eq ?_
      congr 1
      · unfold L2LrNorm L2LrPow; congr 1
        refine lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le
      · unfold L2LrNorm L2LrPow; congr 1
        refine lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'_pos.le
    have hdisp := L2LrNorm_schrodL2_dispersive hts hr (F s)
    rw [hadm_exp] at hdisp
    have hdisp' : L2LrNorm r (schrodL2 (t - s) (F s)) ≤
        ENNReal.ofReal C_disp * ENNReal.ofReal (|t - s| ^ (-(2 / q))) * L2LrNorm r' (F s) := by
      refine hdisp.trans_eq ?_
      rw [ENNReal.ofReal_mul hC_disp_pos.le]
    calc ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
        ≤ ENNReal.ofReal (∫ x, ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) :=
          ENNReal.ofReal_le_ofReal hL2
      _ ≤ L2LrNorm r (schrodL2 (t - s) (F s)) * L2LrNorm r' (F t) := hhol
      _ ≤ (ENNReal.ofReal C_disp * ENNReal.ofReal (|t - s| ^ (-(2 / q))) * L2LrNorm r' (F s)) *
            L2LrNorm r' (F t) := mul_le_mul' hdisp' le_rfl
  have hriesz_step : ∫⁻ t in E, ∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ ≤
      ENNReal.ofReal C_disp * ∫⁻ t, ENNReal.ofReal (w t) *
        riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t := by
    have hinner_t_le : ∀ᵐ t ∂volume.restrict E,
        (∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) ≤
        ENNReal.ofReal C_disp * (ENNReal.ofReal (w t) *
          riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t) := by
      filter_upwards [hw_eq_ae] with t ht_eq
      have hne_ae : ∀ᵐ s ∂volume.restrict E, t - s ≠ 0 := by
        have h0 : volume ({t} : Set ℝ) = 0 := Real.volume_singleton
        have h1 : ∀ᵐ s ∂volume, s ≠ t := by
          rw [ae_iff]; simp [h0]
        filter_upwards [ae_restrict_of_ae h1] with s hs
        exact sub_ne_zero.mpr hs.symm
      calc ∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
          ≤ ∫⁻ s in E, ENNReal.ofReal C_disp * ENNReal.ofReal (|t - s| ^ (-(2 / q))) *
              ENNReal.ofReal (w s) * ENNReal.ofReal (w t) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hne_ae, hw_eq_ae] with s hts hs_eq
            rw [hs_eq, ht_eq]
            exact hinner_pt t s hts
        _ = ENNReal.ofReal C_disp * ENNReal.ofReal (w t) *
              ∫⁻ s in E, ENNReal.ofReal (|t - s| ^ (-(2 / q))) * ENNReal.ofReal (w s) := by
            rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
            refine lintegral_congr fun s => ?_; ring
        _ ≤ ENNReal.ofReal C_disp * (ENNReal.ofReal (w t) *
              riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t) := by
            rw [mul_assoc, riesz1D]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
    calc ∫⁻ t in E, ∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
        ≤ ∫⁻ t in E, ENNReal.ofReal C_disp * (ENNReal.ofReal (w t) *
            riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t) := lintegral_mono_ae hinner_t_le
      _ = ENNReal.ofReal C_disp * ∫⁻ t in E, ENNReal.ofReal (w t) *
            riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C_disp * ∫⁻ t, ENNReal.ofReal (w t) *
            riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  have hholder_t : ∫⁻ t, ENNReal.ofReal (w t) * riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t ≤
      (∫⁻ t, (ENNReal.ofReal (w t)) ^ q') ^ (1 / q') *
      (∫⁻ t, (riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t) ^ q) ^ (1 / q) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj_q
      (ENNReal.measurable_ofReal.comp hw_m).aemeasurable
      (measurable_riesz1D (2 / q) (ENNReal.measurable_ofReal.comp hw_m)).aemeasurable
  have hhls := hC_hls w hw_m hw_nn hw_int
  have hW_int : ∫⁻ t, (ENNReal.ofReal (w t)) ^ q' = ENNReal.ofReal (∫ s, (w s) ^ q') := by
    rw [ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun s => rpow_nonneg (hw_nn s) _)]
    refine lintegral_congr fun s => ENNReal.ofReal_rpow_of_nonneg (hw_nn s) hq'_pos.le
  have hI_sq_bound : ENNReal.ofReal (‖I‖ ^ 2) ≤
      ENNReal.ofReal (C_disp * C_hls ^ (1 / q)) *
        (ENNReal.ofReal (∫ s, (w s) ^ q')) ^ (2 / q') := by
    have hA_nn : 0 ≤ ∫ s, (w s) ^ q' := integral_nonneg fun s => rpow_nonneg (hw_nn s) _
    calc ENNReal.ofReal (‖I‖ ^ 2)
        ≤ ENNReal.ofReal C_disp * ∫⁻ t, ENNReal.ofReal (w t) *
            riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t := hofReal_sq.trans hriesz_step
      _ ≤ ENNReal.ofReal C_disp * ((ENNReal.ofReal (∫ s, (w s) ^ q')) ^ (1 / q') *
            (ENNReal.ofReal (C_hls * (∫ s, (w s) ^ q') ^ (q - 1))) ^ (1 / q)) := by
          refine mul_le_mul' le_rfl (hholder_t.trans ?_)
          rw [hW_int]
          exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hhls (by positivity))
      _ = ENNReal.ofReal (C_disp * C_hls ^ (1 / q)) *
            (ENNReal.ofReal (∫ s, (w s) ^ q')) ^ (2 / q') := by
          rw [ENNReal.ofReal_rpow_of_nonneg hA_nn (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hA_nn (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_disp_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_rpow hC_hls_pos.le (rpow_nonneg hA_nn _), ← rpow_mul hA_nn]
          have hexp : (q - 1) * (1 / q) = 1 / q' := by
            rw [hq'_def]; field_simp [hq_pos.ne', hq1.ne']
          rw [hexp]
          have hadd : (∫ s, (w s) ^ q') ^ (1 / q') * (∫ s, (w s) ^ q') ^ (1 / q') =
              (∫ s, (w s) ^ q') ^ (2 / q') := by
            by_cases hA0 : ∫ s, (w s) ^ q' = 0
            · rw [hA0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
            · have hA_pos : 0 < ∫ s, (w s) ^ q' := lt_of_le_of_ne hA_nn (Ne.symm hA0)
              rw [← rpow_add hA_pos]; congr 1; ring
          calc C_disp * ((∫ s, (w s) ^ q') ^ (1 / q') * (C_hls ^ (1 / q) * (∫ s, (w s) ^ q') ^ (1 / q')))
              = C_disp * C_hls ^ (1 / q) * ((∫ s, (w s) ^ q') ^ (1 / q') * (∫ s, (w s) ^ q') ^ (1 / q')) := by ring
            _ = C_disp * C_hls ^ (1 / q) * (∫ s, (w s) ^ q') ^ (2 / q') := by rw [hadd]
  have hsqrt_le := ENNReal.rpow_le_rpow hI_sq_bound (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs : (ENNReal.ofReal (‖I‖ ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖I‖ := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← rpow_natCast ‖I‖ 2, ← rpow_mul (norm_nonneg _)]
    norm_num
  have hrhs : (ENNReal.ofReal (C_disp * C_hls ^ (1 / q)) *
        (ENNReal.ofReal (∫ s, (w s) ^ q')) ^ (2 / q')) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal C * (∫⁻ s in E, (L2LrNorm r' (F s)) ^ q') ^ (1 / q') := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.sqrt_eq_rpow, ← hC_def,
      ← ENNReal.rpow_mul, show 2 / q' * (1 / 2) = 1 / q' by ring, hw_int_eq]
  rw [hlhs, hrhs] at hsqrt_le
  exact hsqrt_le

/- Homogeneous Strichartz estimate (`S`) -/

/-- Homogeneous Strichartz estimate: for any 3D Schrödinger-admissible pair `(q, r)` with
`2 < q, 2 < r`, `‖schrodL2 · f‖_{L^q([-T, T]; L^r)} ≤ C * ‖f‖_{L²}`. -/
lemma homogeneous_strichartz {q r : ℝ} (hq : 2 < q) (hr : 2 < r) (hadm : 2 / q + 3 / r = 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (f : L2R3),
      (∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖f‖ := by
  have hq_pos : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hr_pos : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hr2 : 0 < r - 2 := by linarith
  set q' : ℝ := q / (q - 1) with hq'_def
  set r' : ℝ := r / (r - 1) with hr'_def
  have hq'_pos : 0 < q' := by positivity
  have hr'_pos : 0 < r' := by positivity
  obtain ⟨C, hC_pos, hdual⟩ := dual_strichartz hq hr hadm
  refine ⟨C, hC_pos, fun T hT => ?_⟩
  have hschwartz : ∀ ψ : SchwartzMap R3 ℂ,
      (∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t (ψ.toLp 2 volume))) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖ψ.toLp 2 volume‖ := by
    intro ψ
    let f : L2R3 := ψ.toLp 2 volume
    let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
    let U : ℝ → R3 → ℂ := fun t x =>
      ∫ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ • (schrodMult t ξ * (Fψ : R3 → ℂ) ξ)
    have hU_ae : ∀ t : ℝ, (schrodL2 t f : R3 → ℂ) =ᵐ[volume] U t := fun t => by
      have h1 : schrodL2 t f =
          (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t (Fψ.toLp 2 volume)) := by
        show (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ f)) = _
        congr 2
        exact SchwartzMap.toLp_fourier_eq ψ
      have hg1 : Integrable (fun ξ => schrodMult t ξ * (Fψ : R3 → ℂ) ξ) volume := by
        refine Fψ.integrable.norm.mono'
          ((measurable_schrodMult t).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => ?_)
        rw [norm_mul, norm_schrodMult, one_mul]
      have hg2 : MemLp (fun ξ => schrodMult t ξ * (Fψ : R3 → ℂ) ξ) 2 volume := by
        refine (Fψ.memLp 2 volume).mono
          ((measurable_schrodMult t).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => ?_)
        rw [norm_mul, norm_schrodMult, one_mul]
      have heq_lp : schrodMultL2 t (Fψ.toLp 2 volume) = hg2.toLp (fun ξ => schrodMult t ξ * (Fψ : R3 → ℂ) ξ) := by
        apply Lp.ext
        filter_upwards [schrodMultL2_coeFn t (Fψ.toLp 2 volume), SchwartzMap.coeFn_toLp Fψ 2 volume,
          hg2.coeFn_toLp] with ξ ha hb hc
        rw [ha, hb, hc]
      rw [h1, heq_lp]
      refine (fourierInvL2_eq_ae_fourierInv hg1 hg2).trans (Eventually.of_forall fun x => ?_)
      exact Real.fourierInv_eq _ _
    have hU_bdd : ∀ t x, ‖U t x‖ ≤ ∫ ξ, ‖(Fψ : R3 → ℂ) ξ‖ := fun t x => by
      dsimp only [U]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp [Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]
    have hU_cont : Continuous (Function.uncurry U) := by
      have hdom : Integrable (fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) volume := Fψ.integrable.norm
      refine continuous_of_dominated (bound := fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) ?_ ?_ hdom ?_
      · intro ⟨t, x⟩
        have hc : Continuous (fun ξ => Real.fourierChar ⟪ξ, x⟫_ℝ • (schrodMult t ξ * (Fψ : R3 → ℂ) ξ)) :=
          (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
            ((continuous_schrodMult t).mul Fψ.continuous)
        exact hc.aestronglyMeasurable
      · intro ⟨t, x⟩
        exact Eventually.of_forall fun ξ => by
          simp [Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]
      · refine Eventually.of_forall fun ξ => ?_
        have hc_mult : Continuous (fun t : ℝ => schrodMult t ξ) := by
          unfold schrodMult
          exact Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
        exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
          ((hc_mult.comp continuous_fst).mul continuous_const)
    have hU_cont_x : ∀ t : ℝ, Continuous (U t) := fun t => by
      have hc : Continuous (fun x : R3 => Function.uncurry U (t, x)) :=
        hU_cont.comp (continuous_const.prodMk continuous_id)
      exact hc
    have hU_cont_t : ∀ x : R3, Continuous (fun t => U t x) := fun x => by
      have hc : Continuous (fun t : ℝ => Function.uncurry U (t, x)) :=
        hU_cont.comp (continuous_id.prodMk continuous_const)
      exact hc
    set B0 : ℝ := ∫ ξ, ‖(Fψ : R3 → ℂ) ξ‖
    have hB0_nn : 0 ≤ B0 := integral_nonneg fun _ => norm_nonneg _
    let uN : ℕ → ℝ → R3 → ℂ := fun N t x => if ‖x‖ ≤ (N : ℝ) + 1 then U t x else 0
    let MN : ℕ → ℝ → ℝ := fun N t => ∫ x, ‖uN N t x‖ ^ r
    have hball_meas : ∀ N : ℕ, volume (Metric.closedBall (0 : R3) ((N : ℝ) + 1)) < ⊤ := fun N =>
      measure_closedBall_lt_top
    have hball_int : ∀ N : ℕ, Integrable (fun x : R3 => if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0) volume := fun N => by
      have hind : (fun x : R3 => if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0) =
          (Metric.closedBall (0 : R3) ((N : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) := by
        ext x; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
      rw [hind]
      exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (hs := (hball_meas N).ne))
    have huN_int_r : ∀ N t, Integrable (fun x => ‖uN N t x‖ ^ r) volume := fun N t => by
      refine ((hball_int N).const_mul (B0 ^ r)).mono' ?_ ?_
      · have hm : Measurable (fun x : R3 => ‖uN N t x‖ ^ r) :=
          (((hU_cont_x t).measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
            measurable_const).norm).pow_const r
        exact hm.aestronglyMeasurable
      · exact Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
          dsimp only [uN]
          split_ifs with hx
          · rw [mul_one]; exact rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr_pos.le
          · simp [Real.zero_rpow hr_pos.ne']
    have hMN_cont : ∀ N : ℕ, Continuous (MN N) := fun N => by
      refine continuous_of_dominated (bound := fun x => B0 ^ r * if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0)
        ?_ ?_ ((hball_int N).const_mul (B0 ^ r)) ?_
      · intro t
        exact (huN_int_r N t).aestronglyMeasurable
      · intro t
        exact Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
          dsimp only [uN]
          split_ifs with hx
          · rw [mul_one]; exact rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr_pos.le
          · simp [Real.zero_rpow hr_pos.ne']
      · refine Eventually.of_forall fun x => ?_
        dsimp only [uN]
        by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
        · simp only [if_pos hx]
          exact ((hU_cont_t x).norm).rpow_const fun _ => Or.inr hr_pos.le
        · simp only [if_neg hx]; exact continuous_const
    have hMN_nn : ∀ N t, 0 ≤ MN N t := fun N t => integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
    have hN_bound : ∀ N : ℕ,
        let EN : Set ℝ := {t ∈ Icc (-T) T | 1 / ((N : ℝ) + 1) ≤ MN N t}
        (∫⁻ t in EN, ENNReal.ofReal ((MN N t) ^ (q / r))) ^ (1 / q) ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖f‖ := by
      intro N EN
      have hEN_m : MeasurableSet EN :=
        measurableSet_Icc.inter (measurableSet_le measurable_const (hMN_cont N).measurable)
      set εN : ℝ := 1 / ((N : ℝ) + 1)
      have hεN_pos : 0 < εN := by positivity
      let coefN : ℝ → ℝ := fun t => (max (MN N t) εN) ^ ((q - r) / r)
      have hcoefN_cont : Continuous coefN :=
        ((hMN_cont N).max continuous_const).rpow_const fun t =>
          Or.inl (lt_of_lt_of_le hεN_pos (le_max_right _ _)).ne'
      have hcoefN_pos : ∀ t, 0 < coefN t := fun t =>
        rpow_pos_of_pos (lt_of_lt_of_le hεN_pos (le_max_right _ _)) _
      have hcoefN_eq : ∀ t ∈ EN, coefN t = (MN N t) ^ ((q - r) / r) := fun t ht => by
        dsimp only [coefN]; rw [max_eq_left ht.2]
      let gN : ℝ → R3 → ℂ := fun t x =>
        ((coefN t : ℝ) : ℂ) * (((‖uN N t x‖ ^ (r - 2) : ℝ) : ℂ) * uN N t x)
      have hgN_norm : ∀ t x, ‖gN t x‖ = coefN t * ‖uN N t x‖ ^ (r - 1) := fun t x => by
        dsimp only [gN]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hcoefN_pos t).le,
          Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
        congr 1
        by_cases h0 : ‖uN N t x‖ = 0
        · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr1.ne', zero_mul]
        · have hpos : 0 < ‖uN N t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          conv_rhs => rw [show r - 1 = (r - 2) + 1 by ring]
          rw [rpow_add hpos, rpow_one]
      have hgN_L2 : ∀ t, MemLp (gN t) 2 volume := fun t => by
        have hm : AEStronglyMeasurable (gN t) volume := by
          have hu_m : Measurable (uN N t) :=
            (hU_cont_x t).measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
          exact (measurable_const.mul ((Complex.continuous_ofReal.measurable.comp
            (hu_m.norm.pow_const (r - 2))).mul hu_m)).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hm]
        refine ((hball_int N).const_mul ((coefN t * B0 ^ (r - 1)) ^ 2)).mono'
          (hm.norm.pow 2) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), hgN_norm]
        dsimp only [uN]
        split_ifs with hx
        · rw [mul_one]
          have hle : coefN t * ‖U t x‖ ^ (r - 1) ≤ coefN t * B0 ^ (r - 1) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr1.le) (hcoefN_pos t).le
          exact pow_le_pow_left₀ (by positivity) hle 2
        · simp [Real.zero_rpow hr1.ne']
      let GN : ℝ → L2R3 := fun t => (hgN_L2 t).toLp (gN t)
      have hGN_cont : Continuous GN := by
        rw [continuous_iff_continuousAt]
        intro t₀
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        have hnorm_sq : ∀ t, ‖GN t - GN t₀‖ ^ 2 = ∫ x, ‖gN t x - gN t₀ x‖ ^ 2 := fun t => by
          have hsub_ae : ((GN t - GN t₀ : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => gN t x - gN t₀ x := by
            filter_upwards [Lp.coeFn_sub (GN t) (GN t₀), (hgN_L2 t).coeFn_toLp,
              (hgN_L2 t₀).coeFn_toLp] with x h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
          have hmem := (Lp.memLp (GN t - GN t₀)).ae_eq hsub_ae
          have h2 : eLpNorm ((GN t - GN t₀ : L2R3) : R3 → ℂ) 2 volume =
              (∫⁻ x, ENNReal.ofReal (‖gN t x - gN t₀ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
            rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
            simp only [ENNReal.toReal_ofNat]
            congr 1
            refine lintegral_congr fun x => ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
          rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
            ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
              (Eventually.of_forall fun _ => sq_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
        have hcoef_ev : ∀ᶠ t in 𝓝 t₀, coefN t ≤ coefN t₀ + 1 :=
          (hcoefN_cont.tendsto t₀).eventually (Iio_mem_nhds (by linarith)) |>.mono fun _ h => h.le
        have hsq_lim : Tendsto (fun t => ∫ x, ‖gN t x - gN t₀ x‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
          set K := (2 * (coefN t₀ + 1) * B0 ^ (r - 1)) ^ 2
          have h0 : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_integral_filter_of_dominated_convergence
            (fun x => K * if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0)
            ?_ ?_ ((hball_int N).const_mul K) ?_
          · exact Eventually.of_forall fun t =>
              (((hgN_L2 t).aestronglyMeasurable.sub (hgN_L2 t₀).aestronglyMeasurable).norm.pow 2)
          · refine hcoef_ev.mono fun t ht => Eventually.of_forall fun x => ?_
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
            · rw [if_pos hx, mul_one]
              have hle : ‖gN t x - gN t₀ x‖ ≤ 2 * (coefN t₀ + 1) * B0 ^ (r - 1) := by
                calc ‖gN t x - gN t₀ x‖ ≤ ‖gN t x‖ + ‖gN t₀ x‖ := norm_sub_le _ _
                  _ = coefN t * ‖uN N t x‖ ^ (r - 1) + coefN t₀ * ‖uN N t₀ x‖ ^ (r - 1) := by
                      rw [hgN_norm, hgN_norm]
                  _ ≤ (coefN t₀ + 1) * B0 ^ (r - 1) + (coefN t₀ + 1) * B0 ^ (r - 1) := by
                      dsimp only [uN]; rw [if_pos hx, if_pos hx]
                      exact add_le_add
                        (mul_le_mul ht (rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr1.le)
                          (rpow_nonneg (norm_nonneg _) _) (by linarith [hcoefN_pos t₀]))
                        (mul_le_mul (by linarith) (rpow_le_rpow (norm_nonneg _) (hU_bdd t₀ x) hr1.le)
                          (rpow_nonneg (norm_nonneg _) _) (by linarith [hcoefN_pos t₀]))
                  _ = 2 * (coefN t₀ + 1) * B0 ^ (r - 1) := by ring
              exact pow_le_pow_left₀ (norm_nonneg _) hle 2
            · rw [if_neg hx, mul_zero]
              have h0t : gN t x = 0 := by simp [gN, uN, if_neg hx]
              have h0t0 : gN t₀ x = 0 := by simp [gN, uN, if_neg hx]
              simp [h0t, h0t0]
          · refine Eventually.of_forall fun x => ?_
            have hc_g : Continuous (fun t => gN t x) := by
              dsimp only [gN, uN]
              by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
              · simp only [if_pos hx]
                have hcU : Continuous (fun t => U t x) := hU_cont_t x
                exact (Complex.continuous_ofReal.comp hcoefN_cont).mul
                  ((Complex.continuous_ofReal.comp
                    (hcU.norm.rpow_const fun _ => Or.inr hr2.le)).mul hcU)
              · simp only [if_neg hx, mul_zero]; exact continuous_const
            have h1 := ((hc_g.tendsto t₀).sub (tendsto_const_nhds (x := gN t₀ x))).norm.pow 2
            simpa using h1
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
        rw [Real.sqrt_zero] at hsqrt
        refine hsqrt.congr fun t => ?_
        dsimp only [Function.comp_apply]
        rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]
      have hGN_int : IntegrableOn GN EN volume :=
        (hGN_cont.integrableOn_Icc (a := -T) (b := T)).mono_set fun _ ht => ht.1
      have hGN_Lr' : ∀ t ∈ EN, (L2LrNorm r' (GN t)) ^ q' = ENNReal.ofReal ((MN N t) ^ (q / r)) := fun t ht => by
        have hMN_pos : 0 < MN N t := lt_of_lt_of_le hεN_pos ht.2
        rw [L2LrNorm_eq_of_ae_eq (hgN_L2 t).coeFn_toLp]
        have hpt : ∀ x, ENNReal.ofReal (‖gN t x‖ ^ r') =
            ENNReal.ofReal ((coefN t) ^ r') * ENNReal.ofReal (‖uN N t x‖ ^ r) := fun x => by
          rw [hgN_norm, mul_rpow (hcoefN_pos t).le (rpow_nonneg (norm_nonneg _) _),
            ← rpow_mul (norm_nonneg _), show (r - 1) * r' = r by
              rw [hr'_def]; field_simp [hr1.ne'],
            ENNReal.ofReal_mul (rpow_nonneg (hcoefN_pos t).le _)]
        simp_rw [hpt]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (huN_int_r N t)
            (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_mul (rpow_nonneg (hcoefN_pos t).le _),
          ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        congr 1
        rw [hcoefN_eq t ht, ← rpow_mul hMN_pos.le,
          show (q - r) / r * r' = (q - r) / (r - 1) by rw [hr'_def]; field_simp [hr_pos.ne', hr1.ne']]
        conv_lhs =>
          rw [show (MN N t) ^ ((q - r) / (r - 1)) * MN N t = (MN N t) ^ ((q - 1) / (r - 1)) by
            rw [show (MN N t) ^ ((q - r) / (r - 1)) * MN N t =
              (MN N t) ^ ((q - r) / (r - 1)) * (MN N t) ^ (1 : ℝ) by rw [rpow_one],
              ← rpow_add hMN_pos]
            congr 1; field_simp [hr1.ne']; ring]
        rw [← rpow_mul hMN_pos.le]
        congr 1
        rw [hq'_def, hr'_def]
        field_simp [hq_pos.ne', hq1.ne', hr_pos.ne', hr1.ne']
      have hGN_inner : ∀ t ∈ EN, inner ℂ (GN t) (schrodL2 t f) = ((MN N t ^ (q / r) : ℝ) : ℂ) := fun t ht => by
        have hMN_pos : 0 < MN N t := lt_of_lt_of_le hεN_pos ht.2
        rw [L2.inner_def]
        have hcongr : ∫ x, inner ℂ ((GN t : R3 → ℂ) x) ((schrodL2 t f : R3 → ℂ) x) =
            ∫ x, (((coefN t * ‖uN N t x‖ ^ r : ℝ) : ℂ)) := by
          refine integral_congr_ae ?_
          filter_upwards [(hgN_L2 t).coeFn_toLp, hU_ae t] with x h1 h2
          rw [h1, h2, RCLike.inner_apply]
          dsimp only [gN, uN]
          by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
          · simp only [if_pos hx, map_mul, Complex.conj_ofReal]
            have hsq : U t x * starRingEnd ℂ (U t x) = ((‖U t x‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
            calc U t x * ((coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) * starRingEnd ℂ (U t x)))
                = (coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) : ℂ) * (U t x * starRingEnd ℂ (U t x)) := by ring
              _ = (coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) : ℂ) * ((‖U t x‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
              _ = ((coefN t * (‖U t x‖ ^ (r - 2) * ‖U t x‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
              _ = ((coefN t * ‖U t x‖ ^ r : ℝ) : ℂ) := by
                  congr 2
                  by_cases h0 : ‖U t x‖ = 0
                  · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr_pos.ne', zero_mul]
                  · have hpos : 0 < ‖U t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
                    rw [← rpow_natCast ‖U t x‖ 2, ← rpow_add hpos]
                    congr 1; norm_num
          · simp [if_neg hx, Real.zero_rpow hr_pos.ne']
        rw [hcongr]
        have hofR : (∫ x, ((coefN t * ‖uN N t x‖ ^ r : ℝ) : ℂ)) =
            ((∫ x, coefN t * ‖uN N t x‖ ^ r : ℝ) : ℂ) := by
          exact Complex.ofRealCLM.integral_comp_comm ((huN_int_r N t).const_mul (coefN t))
        rw [hofR, integral_const_mul, hcoefN_eq t ht]
        congr 1
        rw [show (MN N t) ^ ((q - r) / r) * MN N t = (MN N t) ^ ((q - r) / r) * (MN N t) ^ (1 : ℝ) by
          rw [rpow_one], ← rpow_add hMN_pos]
        congr 1; field_simp [hr_pos.ne']; ring
      have hMN_qr_int : IntegrableOn (fun t => (MN N t) ^ (q / r)) EN volume := by
        have hc : Continuous (fun t => (max (MN N t) εN) ^ (q / r)) :=
          ((hMN_cont N).max continuous_const).rpow_const fun t =>
            Or.inl (lt_of_lt_of_le hεN_pos (le_max_right _ _)).ne'
        refine ((hc.integrableOn_Icc (a := -T) (b := T)).mono_set fun _ ht => ht.1).congr_fun ?_ hEN_m
        intro t ht; dsimp only; rw [max_eq_left ht.2]
      set J : ℝ := ∫ t in EN, (MN N t) ^ (q / r) with hJ_def
      have hJ_nn : 0 ≤ J := integral_nonneg fun t => rpow_nonneg (hMN_nn N t) _
      have hJ_lint : ∫⁻ t in EN, ENNReal.ofReal ((MN N t) ^ (q / r)) = ENNReal.ofReal J :=
        (ofReal_integral_eq_lintegral_ofReal hMN_qr_int
          (Eventually.of_forall fun t => rpow_nonneg (hMN_nn N t) _)).symm
      rw [hJ_lint, ENNReal.ofReal_rpow_of_nonneg hJ_nn (by positivity),
        ← ENNReal.ofReal_mul hC_pos.le]
      apply ENNReal.ofReal_le_ofReal
      by_cases hJ0 : J = 0
      · rw [hJ0, Real.zero_rpow (by positivity)]; positivity
      have hJ_pos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hJ0)
      have hdual_N := hdual EN hEN_m GN hGN_int
      have hGN_norm_eq : ∫⁻ s in EN, (L2LrNorm r' (GN s)) ^ q' = ENNReal.ofReal J := by
        rw [← hJ_lint]
        exact setLIntegral_congr_fun hEN_m hGN_Lr'
      rw [hGN_norm_eq, ENNReal.ofReal_rpow_of_nonneg hJ_nn (by positivity),
        ← ENNReal.ofReal_mul hC_pos.le] at hdual_N
      have hnorm_dual : ‖∫ s in EN, schrodL2 (-s) (GN s)‖ ≤ C * J ^ (1 / q') :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hdual_N
      have hJ_le : J ≤ ‖∫ s in EN, schrodL2 (-s) (GN s)‖ * ‖f‖ := by
        have hI_eq : ((J : ℝ) : ℂ) = inner ℂ (∫ s in EN, schrodL2 (-s) (GN s)) f := by
          have h1 : inner ℂ f (∫ s in EN, schrodL2 (-s) (GN s)) =
              ∫ s in EN, inner ℂ f (schrodL2 (-s) (GN s)) := by
            have h0 := ((innerSL ℂ f).integral_comp_comm (integrableOn_schrodL2_neg hGN_int)).symm
            simpa using h0
          have h2 : inner ℂ (∫ s in EN, schrodL2 (-s) (GN s)) f =
              starRingEnd ℂ (inner ℂ f (∫ s in EN, schrodL2 (-s) (GN s))) := (inner_conj_symm _ _).symm
          rw [h2, h1, ← integral_conj]
          have h3 : (∫ s in EN, starRingEnd ℂ (inner ℂ f (schrodL2 (-s) (GN s)))) =
              ∫ s in EN, inner ℂ (GN s) (schrodL2 s f) := by
            refine integral_congr_ae (Eventually.of_forall fun s => ?_)
            dsimp only
            rw [inner_conj_symm, inner_schrodL2 (-s), neg_neg]
          have hofR : ((J : ℝ) : ℂ) = ∫ t in EN, (((MN N t) ^ (q / r) : ℝ) : ℂ) :=
            (Complex.ofRealCLM.integral_comp_comm hMN_qr_int).symm
          rw [h3, hofR]
          exact setIntegral_congr_fun hEN_m fun t ht => (hGN_inner t ht).symm
        calc J = ‖((J : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hJ_nn]
          _ = ‖inner ℂ (∫ s in EN, schrodL2 (-s) (GN s)) f‖ := by rw [hI_eq]
          _ ≤ ‖∫ s in EN, schrodL2 (-s) (GN s)‖ * ‖f‖ := norm_inner_le_norm _ _
      have hJ_ineq : J ≤ C * J ^ (1 / q') * ‖f‖ :=
        hJ_le.trans (mul_le_mul_of_nonneg_right hnorm_dual (norm_nonneg _))
      have hJ_div : J ^ (1 / q) = J / J ^ (1 / q') := by
        rw [eq_div_iff (rpow_pos_of_pos hJ_pos _).ne', ← rpow_add hJ_pos, hq'_def]
        have : 1 / q + 1 / (q / (q - 1)) = 1 := by field_simp [hq_pos.ne', hq1.ne']; ring
        rw [this, rpow_one]
      rw [hJ_div, div_le_iff₀ (rpow_pos_of_pos hJ_pos _)]
      linarith
    have hpow_lim : ∀ t ∈ Icc (-T) T,
        (L2LrNorm r (schrodL2 t f)) ^ q ≤
          atTop.liminf (fun N : ℕ =>
            if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0) := by
      intro t _
      have hL2_eq : L2LrPow r (schrodL2 t f) = ∫⁻ x, ENNReal.ofReal (‖U t x‖ ^ r) :=
        L2LrPow_eq_of_ae_eq (hU_ae t)
      have hMN_tendsto : Tendsto (fun N : ℕ => ENNReal.ofReal (MN N t)) atTop
          (𝓝 (L2LrPow r (schrodL2 t f))) := by
        rw [hL2_eq]
        have hstep : ∀ N : ℕ, ENNReal.ofReal (MN N t) =
            ∫⁻ x, (if ‖x‖ ≤ (N : ℝ) + 1 then ENNReal.ofReal (‖U t x‖ ^ r) else 0) := fun N => by
          rw [ofReal_integral_eq_lintegral_ofReal (huN_int_r N t)
            (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
          refine lintegral_congr fun x => ?_
          dsimp only [uN]
          split_ifs with hx
          · rfl
          · simp [Real.zero_rpow hr_pos.ne']
        simp_rw [hstep]
        have hmono : Monotone (fun N : ℕ => fun x : R3 =>
            if ‖x‖ ≤ (N : ℝ) + 1 then ENNReal.ofReal (‖U t x‖ ^ r) else 0) := by
          intro n m hnm x
          dsimp only
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; linarith [show (n : ℝ) ≤ m by exact_mod_cast hnm]
          · exact bot_le
          · exact le_rfl
        have hmeas : ∀ N : ℕ, Measurable (fun x : R3 =>
            if ‖x‖ ≤ (N : ℝ) + 1 then ENNReal.ofReal (‖U t x‖ ^ r) else 0) := fun N =>
          (((hU_cont_x t).norm.measurable.pow_const r).ennreal_ofReal).ite
            (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
        have hsup : (fun x => ⨆ N : ℕ, if ‖x‖ ≤ (N : ℝ) + 1 then ENNReal.ofReal (‖U t x‖ ^ r) else 0) =
            fun x => ENNReal.ofReal (‖U t x‖ ^ r) := by
          ext x
          apply le_antisymm
          · exact iSup_le fun N => by split_ifs <;> [exact le_rfl; exact bot_le]
          · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
            exact le_iSup_of_le N (by rw [if_pos (by linarith)])
        rw [← hsup, lintegral_iSup hmeas hmono]
        exact tendsto_atTop_iSup fun n m hnm => lintegral_mono (hmono hnm)
      by_cases h0 : L2LrPow r (schrodL2 t f) = 0
      · unfold L2LrNorm; rw [h0, ENNReal.zero_rpow_of_pos (by positivity),
          ENNReal.zero_rpow_of_pos hq_pos]
        exact bot_le
      have hpos_pow : 0 < L2LrPow r (schrodL2 t f) := pos_iff_ne_zero.mpr h0
      have hev : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) ≤ MN N t := by
        obtain ⟨c, hc_pos, hc_lt⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < L2LrPow r (schrodL2 t f) := by
          by_cases htop : L2LrPow r (schrodL2 t f) = ⊤
          · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
          · have htr : 0 < (L2LrPow r (schrodL2 t f)).toReal := ENNReal.toReal_pos h0 htop
            refine ⟨(L2LrPow r (schrodL2 t f)).toReal / 2, by linarith, ?_⟩
            conv_rhs => rw [← ENNReal.ofReal_toReal htop]
            exact (ENNReal.ofReal_lt_ofReal_iff htr).mpr (by linarith)
        have h1 : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal c < ENNReal.ofReal (MN N t) :=
          hMN_tendsto.eventually (Ioi_mem_nhds hc_lt)
        have h2 : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) < c :=
          tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hc_pos)
        filter_upwards [h1, h2] with N h1N h2N
        have hcm : c < MN N t := (ENNReal.ofReal_lt_ofReal_iff (by
          by_contra hle; push Not at hle
          rw [ENNReal.ofReal_eq_zero.mpr hle] at h1N
          exact not_lt.mpr bot_le h1N)).mp h1N
        linarith
      have hlim_pow : Tendsto (fun N : ℕ =>
            if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0)
          atTop (𝓝 ((L2LrNorm r (schrodL2 t f)) ^ q)) := by
        have h1 : Tendsto (fun N : ℕ => (ENNReal.ofReal (MN N t)) ^ (q / r)) atTop
            (𝓝 ((L2LrPow r (schrodL2 t f)) ^ (q / r))) :=
          (ENNReal.continuous_rpow_const.tendsto _).comp hMN_tendsto
        have htarget : (L2LrPow r (schrodL2 t f)) ^ (q / r) = (L2LrNorm r (schrodL2 t f)) ^ q := by
          unfold L2LrNorm; rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
        rw [htarget] at h1
        refine h1.congr' (hev.mono fun N hN => ?_)
        dsimp only
        rw [if_pos hN, ENNReal.ofReal_rpow_of_nonneg (hMN_nn N t) (by positivity)]
      exact hlim_pow.liminf_eq.ge
    have hfatou : ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q ≤
        atTop.liminf (fun N : ℕ => ∫⁻ t in Icc (-T) T,
          if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0) := by
      refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hpow_lim)).trans ?_
      refine lintegral_liminf_le fun N => ?_
      exact (((hMN_cont N).measurable.pow_const (q / r)).ennreal_ofReal).ite
        (measurableSet_le measurable_const (hMN_cont N).measurable) measurable_const
    have hterm_le : ∀ N : ℕ,
        (∫⁻ t in Icc (-T) T,
          if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0) ≤
        (ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q := fun N => by
      let EN : Set ℝ := {t ∈ Icc (-T) T | 1 / ((N : ℝ) + 1) ≤ MN N t}
      have hEN_m : MeasurableSet EN :=
        measurableSet_Icc.inter (measurableSet_le measurable_const (hMN_cont N).measurable)
      have heq : (∫⁻ t in Icc (-T) T,
            if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0) =
          ∫⁻ t in EN, ENNReal.ofReal ((MN N t) ^ (q / r)) := by
        have hind : ∀ t ∈ Icc (-T) T,
            (if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0) =
            EN.indicator (fun t => ENNReal.ofReal ((MN N t) ^ (q / r))) t := fun t ht => by
          by_cases h : 1 / ((N : ℝ) + 1) ≤ MN N t
          · rw [if_pos h, Set.indicator_of_mem (show t ∈ EN from ⟨ht, h⟩)]
          · rw [if_neg h, Set.indicator_of_notMem (fun hmem => h hmem.2)]
        rw [setLIntegral_congr_fun measurableSet_Icc hind, lintegral_indicator hEN_m,
          Measure.restrict_restrict hEN_m, Set.inter_eq_left.mpr (fun _ h => h.1)]
      rw [heq]
      have h1 := ENNReal.rpow_le_rpow (hN_bound N) hq_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h1
    have hlim_le : ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q ≤
        (ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q :=
      hfatou.trans (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hterm_le).frequently)
    have hroot := ENNReal.rpow_le_rpow hlim_le (by positivity : 0 ≤ 1 / q)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hroot
  intro f
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have hex_seq : ∀ n : ℕ, ∃ ψ : SchwartzMap R3 ℂ,
      dist (ψ.toLp 2 volume) f < 1 / ((n : ℝ) + 1) := fun n => by
    have hmem : f ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3))) := hdense f
    obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨ψ, by rwa [dist_comm] at hdist⟩
  choose ψ hψ using hex_seq
  have hψ_lim : Tendsto (fun n : ℕ => (ψ n).toLp 2 volume) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => (hψ n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
  have hpt_lsc : ∀ t, (L2LrNorm r (schrodL2 t f)) ^ q ≤
      atTop.liminf (fun n => (L2LrNorm r (schrodL2 t ((ψ n).toLp 2 volume))) ^ q) := fun t => by
    have ht_lim : Tendsto (fun n => schrodL2 t ((ψ n).toLp 2 volume)) atTop (𝓝 (schrodL2 t f)) :=
      ((schrodL2 t).continuous.tendsto f).comp hψ_lim
    have h1 := ENNReal.rpow_le_rpow (L2LrNorm_le_liminf hr_pos ht_lim) hq_pos.le
    refine h1.trans_eq ?_
    exact (Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ q)
      (fun a b hab => ENNReal.rpow_le_rpow hab hq_pos.le)
      (fun n => L2LrNorm r (schrodL2 t ((ψ n).toLp 2 volume)))
      ENNReal.continuous_rpow_const.continuousAt)
  have hfatou : ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q ≤
      atTop.liminf (fun n => ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t ((ψ n).toLp 2 volume))) ^ q) := by
    refine (lintegral_mono hpt_lsc).trans ?_
    refine lintegral_liminf_le fun n => ?_
    exact (measurable_L2LrNorm_comp hr_pos (continuous_schrodL2_apply _).stronglyMeasurable).pow_const q
  have hseq_bdd : ∀ n : ℕ,
      ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t ((ψ n).toLp 2 volume))) ^ q ≤
        (ENNReal.ofReal C * ENNReal.ofReal ‖(ψ n).toLp 2 volume‖) ^ q := fun n => by
    have h1 := ENNReal.rpow_le_rpow (hschwartz (ψ n)) hq_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h1
  have hrhs_lim : Tendsto (fun n : ℕ => (ENNReal.ofReal C * ENNReal.ofReal ‖(ψ n).toLp 2 volume‖) ^ q)
      atTop (𝓝 ((ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q)) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp hψ_lim.norm
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal C * ENNReal.ofReal ‖(ψ n).toLp 2 volume‖)
        atTop (𝓝 (ENNReal.ofReal C * ENNReal.ofReal ‖f‖)) :=
      ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    exact (ENNReal.continuous_rpow_const.tendsto _).comp h2
  have hle_q : ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q ≤
      (ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q := by
    calc ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q
        ≤ atTop.liminf (fun n => ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t ((ψ n).toLp 2 volume))) ^ q) := hfatou
      _ ≤ atTop.liminf (fun n => (ENNReal.ofReal C * ENNReal.ofReal ‖(ψ n).toLp 2 volume‖) ^ q) :=
          Filter.liminf_le_liminf (Eventually.of_forall hseq_bdd)
      _ = (ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q := hrhs_lim.liminf_eq
  have hroot := ENNReal.rpow_le_rpow hle_q (by positivity : 0 ≤ 1 / q)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hroot

end StrichartzEstimates


section FreeWaveB8Core

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal ContDiff InnerProductSpace RealInnerProductSpace Laplacian Topology

noncomputable def Ufree (t : ℝ) (f : R3 → ℂ) (x : R3) : ℂ :=
  𝓕⁻ (fun ξ => schrodMult t ξ * 𝓕 f ξ) x

noncomputable def h1NormSq (w : SchwartzMap R3 ℂ) : ℝ :=
  ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2

lemma freq_kin_integrable (w : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) volume := by
  let Fw : SchwartzMap R3 ℂ := 𝓕 w
  have hF : ∀ ξ : R3, 𝓕 (w : R3 → ℂ) ξ = Fw ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe w) ξ).symm
  simp_rw [hF]
  obtain ⟨M, hM⟩ := Fw.decay' 0 0
  have hMle : ∀ ξ : R3, ‖Fw ξ‖ ≤ M := fun ξ => by
    have h1 := hM ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1; exact h1
  have hint1 : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖Fw ξ‖) volume := Fw.integrable_pow_mul volume 2
  refine (hint1.const_mul M).mono' (((continuous_norm.pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖Fw ξ‖ ^ 2 ≤ M * ‖Fw ξ‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hMle ξ) (norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖ξ‖)
  linarith

lemma plancherel_kinetic_exact (w : SchwartzMap R3 ℂ) :
    ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) =
      (4 * π ^ 2) * h1NormSq w := by
  let Fw : SchwartzMap R3 ℂ := 𝓕 w
  have hF_eq : ∀ ξ : R3, 𝓕 (w : R3 → ℂ) ξ = Fw ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe w) ξ).symm
  have hint_norm2 : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) volume :=
    freq_kin_integrable w
  have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 => (ξ j) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
    refine hint_norm2.mono'
      (by simp_rw [hF_eq]; exact (((PiLp.continuous_apply 2 _ j).pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)).memLp 2 volume).norm.integrable_sq
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
        (4 * π ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2 := fun j => by
    let djw : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)
    have hl2 : ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = ∫ ξ : R3, ‖𝓕 (djw : R3 → ℂ) ξ‖ ^ 2 := by
      have hsq : ∀ φ : SchwartzMap R3 ℂ, ∫ x : R3, ‖(φ : R3 → ℂ) x‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun φ => by
        have hmem := φ.memLp 2 volume
        have hnorm : ‖φ.toLp 2 volume‖ = (eLpNorm (φ : R3 → ℂ) 2 volume).toReal := by
          have hcoe : (φ.toLp 2 volume : R3 → ℂ) =ᵐ[volume] (φ : R3 → ℂ) := hmem.coeFn_toLp
          rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
        rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
        have hint : Integrable (fun x : R3 => ‖(φ : R3 → ℂ) x‖ ^ 2) volume := by
          simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hint.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
      have hF : (fun ξ : R3 => ‖𝓕 (djw : R3 → ℂ) ξ‖ ^ 2) =
          fun ξ => ‖((𝓕 djw : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
        ext ξ; exact congrArg (fun z => ‖z‖ ^ 2) (congrFun (SchwartzMap.fourier_coe djw) ξ).symm
      rw [hF, hsq (𝓕 djw), hsq djw, ← SchwartzMap.toLp_fourier_eq djw]
      change ‖djw.toLp 2 volume‖ ^ 2 = ‖Lp.fourierTransformₗᵢ R3 ℂ (djw.toLp 2 volume)‖ ^ 2
      rw [(Lp.fourierTransformₗᵢ R3 ℂ).norm_map]
    change ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = _
    rw [hl2]
    have hF_dj : ∀ ξ : R3, 𝓕 (djw : R3 → ℂ) ξ =
        (2 * π * Complex.I * (ξ j : ℂ)) * 𝓕 (w : R3 → ℂ) ξ := fun ξ => by
      have hline : LineDeriv.lineDerivOp (single j (1 : ℝ)) w = djw := rfl
      have h := congr_arg (fun f : SchwartzMap R3 ℂ => f ξ) (SchwartzMap.fourier_lineDerivOp_eq w (single j (1 : ℝ)))
      rw [hline] at h
      have h1 : (𝓕 djw : SchwartzMap R3 ℂ) ξ = 𝓕 (djw : R3 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe djw) ξ
      have h2 : (inner ℝ ξ (single j (1 : ℝ)) : ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
      have htemp : Function.HasTemperateGrowth (fun y : R3 => inner ℝ y (single j (1 : ℝ))) :=
        ((innerSL ℝ).flip (single j (1 : ℝ))).hasTemperateGrowth
      rw [← h1, h]
      simp only [SchwartzMap.smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe w) ξ, Complex.real_smul]
      ring
    have hfun : (fun ξ : R3 => ‖𝓕 (djw : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => (4 * π ^ 2) * ((ξ j) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) := by
      ext ξ; rw [hF_dj ξ, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * π * |ξ j|) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2
          = (4 * π ^ 2) * (|ξ j| ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * π ^ 2) * ((ξ j) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  rw [integral_finset_sum Finset.univ fun j _ => hdj_int j]
  have hsum : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
      ∑ j : Fin 3, (4 * π ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum, ← Finset.mul_sum]; congr 1
  rw [← integral_finset_sum Finset.univ (fun j _ => hint_j j)]; congr 1; ext ξ
  rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

lemma Ufree_eq_ae_schrodFun (d : SchwartzMap R3 ℂ) (t : ℝ) :
    (fun y : R3 => Ufree t (d : R3 → ℂ) y) =ᵐ[volume] schrodFun t (d : R3 → ℂ) := by
  symm
  rw [schrodFun_of_memLp _ (d.memLp 2 volume)]
  let g : R3 → ℂ := fun ζ => schrodMult t ζ * 𝓕 (d : R3 → ℂ) ζ
  have hFd : ∀ ζ, 𝓕 (d : R3 → ℂ) ζ = (𝓕 d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  have hg1 : Integrable g volume := by
    refine (𝓕 d).integrable.norm.mono'
      (by dsimp only [g]; simp_rw [hFd]; exact ((continuous_schrodMult _).mul (𝓕 d).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun ζ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hFd])
  have hg2 : MemLp g 2 volume := by
    refine ((𝓕 d).memLp 2 volume).norm.mono'
      (by dsimp only [g]; simp_rw [hFd]; exact ((continuous_schrodMult _).mul (𝓕 d).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun ζ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hFd])
  have hlp : schrodL2 t ((d.memLp 2 volume).toLp (d : R3 → ℂ)) = (Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) := by
    unfold schrodL2
    simp only [LinearIsometry.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
    refine congrArg (Lp.fourierTransformₗᵢ R3 ℂ).symm ?_
    apply Lp.ext
    filter_upwards [schrodMultL2_coeFn t (Lp.fourierTransformₗᵢ R3 ℂ ((d.memLp 2 volume).toLp (d : R3 → ℂ))),
      fourierL2_eq_ae_fourier d.integrable (d.memLp 2 volume), hg2.coeFn_toLp] with ζ h1 h2 h3
    change ((schrodMultL2 t) ((Lp.fourierTransformₗᵢ R3 ℂ) ((d.memLp 2 volume).toLp (d : R3 → ℂ))) : R3 → ℂ) ζ = _
    rw [h1, h2, h3]
  rw [hlp]
  filter_upwards [fourierInvL2_eq_ae_fourierInv hg1 hg2] with z hz
  rw [hz]; rfl

lemma Ufree_continuous_joint (d : SchwartzMap R3 ℂ) :
    Continuous (fun p : ℝ × R3 => Ufree p.1 (d : R3 → ℂ) p.2) := by
  have hFd : ∀ ζ, 𝓕 (d : R3 → ℂ) ζ = (𝓕 d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  have heq : (fun p : ℝ × R3 => Ufree p.1 (d : R3 → ℂ) p.2) =
      fun p => ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ p.2) : ℂ) *
        (schrodMult p.1 ξ * (𝓕 d : SchwartzMap R3 ℂ) ξ) := by
    ext p; unfold Ufree; rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, hFd]
  rw [heq]
  refine continuous_of_dominated (bound := fun ξ : R3 => ‖(𝓕 d : SchwartzMap R3 ℂ) ξ‖) ?_ ?_
    (𝓕 d).integrable.norm ?_
  · intro p
    have hc : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ) *
        (schrodMult p.1 ξ * (𝓕 d : SchwartzMap R3 ℂ) ξ)) := by
      have h1 : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) := by
        have h : (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) =
            fun ξ => Complex.exp (((2 * π * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) := by
          ext ξ; rw [Real.fourierChar_apply]
        rw [h]
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ).flip p.2).continuous)).mul continuous_const)
      exact h1.mul ((continuous_schrodMult p.1).mul (𝓕 d).continuous)
    exact hc.aestronglyMeasurable
  · intro p; refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul, norm_fourierChar_coe, one_mul, norm_mul, norm_schrodMult, one_mul]
  · refine Eventually.of_forall fun ξ => ?_
    have h1 : Continuous (fun p : ℝ × R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) := by
      have h : (fun p : ℝ × R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) =
          fun p => Complex.exp (((2 * π * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) := by
        ext p; rw [Real.fourierChar_apply]
      rw [h]
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ ξ).continuous.comp continuous_snd))).mul continuous_const)
    have h2 : Continuous (fun p : ℝ × R3 => schrodMult p.1 ξ) := by
      unfold schrodMult
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).mul continuous_const).neg).mul continuous_const)
    exact h1.mul (h2.mul continuous_const)

lemma Ufree_L10_spatial_integrable (d : SchwartzMap R3 ℂ) (t : ℝ) :
    Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 10) volume := by
  have hFd : ∀ ζ, 𝓕 (d : R3 → ℂ) ζ = (𝓕 d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  set C₁ : ℝ := ∫ ξ : R3, ‖(𝓕 d : SchwartzMap R3 ℂ) ξ‖
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun _ => norm_nonneg _
  have hlinf : ∀ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ≤ C₁ := fun y => by
    unfold Ufree; rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ?_ (𝓕 d).integrable.norm fun ξ => ?_
    · refine (𝓕 d).integrable.norm.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
        norm_schrodMult, one_mul, hFd]
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
        norm_schrodMult, one_mul, hFd]
  have h2_int : Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 2) volume := by
    have hs2 : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
      rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
    exact hs2.congr (by filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy; rw [hy])
  refine (h2_int.const_mul (C₁ ^ 8)).mono'
    ((((Ufree_continuous_joint d).comp (continuous_const.prodMk continuous_id)).norm.pow 10).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h8 : ‖Ufree t (d : R3 → ℂ) y‖ ^ 8 ≤ C₁ ^ 8 := pow_le_pow_left₀ (norm_nonneg _) (hlinf y) 8
  have hm := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖Ufree t (d : R3 → ℂ) y‖)
  linarith only [hm, show ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 = ‖Ufree t (d : R3 → ℂ) y‖ ^ 8 * ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 by ring]

lemma Ufree_L10_time_integrable (d : SchwartzMap R3 ℂ) :
    Integrable (fun t : ℝ => ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10) volume := by
  have hFd : ∀ ζ, 𝓕 (d : R3 → ℂ) ζ = (𝓕 d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  set C₁ : ℝ := ∫ ξ : R3, ‖(𝓕 d : SchwartzMap R3 ℂ) ξ‖
  set L1 : ℝ := ∫ y : R3, ‖(d : R3 → ℂ) y‖
  set L2 : ℝ := ∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 2
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun _ => norm_nonneg _
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ => norm_nonneg _
  have hL2_nn : 0 ≤ L2 := integral_nonneg fun _ => sq_nonneg _
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10) volume :=
    ((((Ufree_continuous_joint d).norm.pow 10).aestronglyMeasurable).integral_prod_right')
  have h2_val : ∀ t : ℝ, ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 = L2 := fun t => by
    have h2s : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
      rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
    have hcongr : ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 = ∫ y : R3, ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy; rw [hy])
    rw [hcongr, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) h2s.aestronglyMeasurable,
      schrodFun_L2_isometry t (d.memLp 2 volume),
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) ((d.memLp 2 volume).norm.integrable_sq).aestronglyMeasurable]
  have hbd_all : ∀ t : ℝ, ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 ≤ C₁ ^ 8 * L2 := fun t => by
    have h2_int : Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 2) volume := by
      have hs2 : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
        rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
      exact hs2.congr (by filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy; rw [hy])
    have hlinf : ∀ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ≤ C₁ := fun y => by
      unfold Ufree; rw [Real.fourierInv_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono ?_ (𝓕 d).integrable.norm fun ξ => ?_
      · refine (𝓕 d).integrable.norm.congr (Eventually.of_forall fun ξ => ?_)
        dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
          norm_schrodMult, one_mul, hFd]
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
          norm_schrodMult, one_mul, hFd]
    have hmono := integral_mono (Ufree_L10_spatial_integrable d t) (h2_int.const_mul (C₁ ^ 8)) fun y => by
      have h8 := pow_le_pow_left₀ (norm_nonneg _) (hlinf y) 8
      have hm := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖Ufree t (d : R3 → ℂ) y‖)
      linarith only [hm, show ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 = ‖Ufree t (d : R3 → ℂ) y‖ ^ 8 * ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 by ring]
    rwa [integral_const_mul, h2_val t] at hmono
  have hbd_far : ∀ t : ℝ, 1 ≤ |t| → ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 ≤ L1 ^ 8 * L2 / (1 + t ^ 2) := fun t ht => by
    have ht_ne : t ≠ 0 := by intro h0; subst h0; norm_num at ht
    have hdisp := schrodFun_dispersive_L1_Linf ht_ne d.integrable (d.memLp 2 volume)
    set B : ℝ := (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * L1
    have hB_nn : 0 ≤ B := by positivity
    have h2_int : Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 2) volume := by
      have hs2 : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
        rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
      exact hs2.congr (by filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy; rw [hy])
    have hmono := integral_mono_ae (Ufree_L10_spatial_integrable d t) (h2_int.const_mul (B ^ 8)) (by
      filter_upwards [Ufree_eq_ae_schrodFun d t, hdisp] with y hy hz
      rw [hy]
      have h8 := pow_le_pow_left₀ (norm_nonneg _) hz 8
      have hm := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖schrodFun t (d : R3 → ℂ) y‖)
      linarith only [hm, show ‖schrodFun t (d : R3 → ℂ) y‖ ^ 10 = ‖schrodFun t (d : R3 → ℂ) y‖ ^ 8 * ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2 by ring])
    rw [integral_const_mul, h2_val t] at hmono
    refine hmono.trans ?_
    have hB8 : B ^ 8 = (4 * π * |t|) ^ (-(12 : ℝ)) * L1 ^ 8 := by
      dsimp only [B]; rw [mul_pow, ← Real.rpow_natCast ((4 * π * |t|) ^ (-(3 / 2 : ℝ))),
        ← Real.rpow_mul (by positivity)]; norm_num
    rw [hB8, mul_assoc]
    have h4pi : (4 * π * |t|) ^ (-(12 : ℝ)) ≤ (1 + t ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine inv_anti₀ (by positivity) ?_
      have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
      have h1 : 1 + t ^ 2 ≤ 2 * t ^ 2 := by linarith
      have h2 : 2 * t ^ 2 ≤ (4 * π * |t|) ^ 2 := by
        have hp : 3 < π := Real.pi_gt_three
        have : (4 * π * |t|) ^ 2 = 16 * π ^ 2 * t ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
        rw [this]; have hp2 : 9 < π ^ 2 := by nlinarith [hp]
        nlinarith [sq_nonneg t, hp2]
      have h3 : (1 : ℝ) ≤ 4 * π * |t| := by nlinarith [Real.pi_gt_three]
      have h4 : (4 * π * |t|) ^ 2 ≤ (4 * π * |t|) ^ 12 := pow_le_pow_right₀ h3 (by norm_num)
      linarith only [h1, h2, h4]
    have hm := mul_le_mul_of_nonneg_right h4pi (mul_nonneg (pow_nonneg hL1_nn 8) hL2_nn)
    rwa [inv_mul_eq_div] at hm
  set K : ℝ := 2 * C₁ ^ 8 * L2 + L1 ^ 8 * L2 + 1
  have hK_pos : 0 < K := by positivity
  have hdom : Integrable (fun t : ℝ => K * (1 + t ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul K
  refine hdom.mono' hmeas (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
  by_cases ht : 1 ≤ |t|
  · have h1 := hbd_far t ht
    rw [div_eq_mul_inv] at h1
    have h2 : L1 ^ 8 * L2 ≤ K := by dsimp only [K]; linarith [show (0 : ℝ) ≤ 2 * C₁ ^ 8 * L2 by positivity]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  · push Not at ht
    have h1 := hbd_all t
    have h2 : 1 + t ^ 2 ≤ 2 := by nlinarith [abs_lt.mp ht]
    have h3 : (2 : ℝ)⁻¹ ≤ (1 + t ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : C₁ ^ 8 * L2 = (2 * C₁ ^ 8 * L2) * 2⁻¹ := by ring
    have h5 : (2 * C₁ ^ 8 * L2) * 2⁻¹ ≤ K * (1 + t ^ 2)⁻¹ :=
      mul_le_mul (by dsimp only [K]; linarith [show (0 : ℝ) ≤ L1 ^ 8 * L2 by positivity]) h3 (by positivity) hK_pos.le
    linarith only [h1, h4, h5]

/- ### Gaussian Heat Kernels & Convolution Identities -/

noncomputable def heatMult (r : ℝ) (ξ : R3) : ℝ :=
  Real.exp (-(4 * π ^ 2 * r * ‖ξ‖ ^ 2))

noncomputable def heatKern (r : ℝ) (x : R3) : ℝ :=
  (4 * π * r) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖x‖ ^ 2 / (4 * r)))

lemma heatMult_pos (r : ℝ) (ξ : R3) : 0 < heatMult r ξ := Real.exp_pos _

lemma heatMult_le_one {r : ℝ} (hr : 0 ≤ r) (ξ : R3) : heatMult r ξ ≤ 1 := by
  unfold heatMult; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma heatKern_pos {r : ℝ} (hr : 0 < r) (x : R3) : 0 < heatKern r x := by
  unfold heatKern; positivity

lemma continuous_heatMult (r : ℝ) : Continuous (heatMult r) := by
  unfold heatMult; exact Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)

lemma continuous_heatKern (r : ℝ) : Continuous (heatKern r) := by
  unfold heatKern; exact continuous_const.mul (Real.continuous_exp.comp (((continuous_norm.pow 2).div_const _).neg))

lemma heatKern_integrable {r : ℝ} (hr : 0 < r) : Integrable (heatKern r) volume := by
  have hb : (0 : ℝ) < (((1 / (4 * r) : ℝ) : ℂ)).re := by simp; positivity
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R3) hb 0 0
  have hre : Integrable (fun x : R3 => Real.exp (-(‖x‖ ^ 2 / (4 * r)))) volume := by
    refine hc.norm.congr (Eventually.of_forall fun x => ?_)
    simp only [sub_zero, zero_mul, add_zero, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq]; ring
  exact hre.const_mul _

lemma fourier_heatKern_eq_heatMult {r : ℝ} (hr : 0 < r) (ξ : R3) :
    𝓕 (fun x : R3 => (heatKern r x : ℂ)) ξ = (heatMult r ξ : ℂ) := by
  have hb : (0 : ℝ) < (((1 / (4 * r) : ℝ) : ℂ)).re := by simp; positivity
  have hgf := fourier_gaussian_innerProductSpace (V := R3) hb ξ
  have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  rw [hdim] at hgf
  have hfun : (fun x : R3 => (heatKern r x : ℂ)) =
      fun x => (((4 * π * r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-((1 / (4 * r) : ℝ) : ℂ) * ((‖x‖ : ℂ) ^ 2)) := by
    ext x; unfold heatKern
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2; push_cast; ring
  rw [hfun, Real.fourier_eq]
  have hpull : ∫ x : R3, Real.fourierChar (-⟪x, ξ⟫_ℝ) •
        ((((4 * π * r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-((1 / (4 * r) : ℝ) : ℂ) * ((‖x‖ : ℂ) ^ 2))) =
      (((4 * π * r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        𝓕 (fun x : R3 => Complex.exp (-((1 / (4 * r) : ℝ) : ℂ) * ((‖x‖ : ℂ) ^ 2))) ξ := by
    rw [Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hpull, hgf]
  have h4pr : 0 < 4 * π * r := by positivity
  have hdiv : ((π : ℂ) / ((1 / (4 * r) : ℝ) : ℂ)) = ((4 * π * r : ℝ) : ℂ) := by
    push_cast; field_simp [hr.ne']
  rw [hdiv]
  have hcpow : (((4 * π * r : ℝ) : ℂ) ^ (((3 : ℕ) : ℂ) / 2)) = (((4 * π * r) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow h4pr.le]; norm_num
  rw [hcpow, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add h4pr, neg_add_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_mul]
  unfold heatMult; rw [Complex.ofReal_exp]
  congr 1; push_cast; field_simp [hr.ne']

lemma heatKern_integral {r : ℝ} (hr : 0 < r) : ∫ x : R3, heatKern r x = 1 := by
  have h0 := fourier_heatKern_eq_heatMult hr 0
  rw [Real.fourier_eq] at h0
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, heatMult, norm_zero,
    sq, mul_zero, Real.exp_zero, Complex.ofReal_one] at h0
  have hre := congrArg Complex.re h0
  have hci : Integrable (fun x : R3 => (heatKern r x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (heatKern_integrable hr)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hci] at hre
  simpa using hre

lemma fourierInv_heatMult_mul {r : ℝ} (hr : 0 < r) {F : R3 → ℂ} (hF : Integrable F volume) (x : R3) :
    𝓕⁻ (fun ξ => (heatMult r ξ : ℂ) * F ξ) x =
      ∫ y : R3, (heatKern r (x - y) : ℂ) * 𝓕⁻ F y := by
  have hK1 : Integrable (fun y : R3 => (heatKern r (x - y) : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp (heatKern_integrable hr)).comp_sub_left x
  have hprod : Integrable (Function.uncurry fun y ξ : R3 =>
      (heatKern r (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫_ℝ • F ξ)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun y ξ : R3 =>
        (heatKern r (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫_ℝ • F ξ)) (volume.prod volume) := by
      have hc1 : Continuous (fun p : R3 × R3 => (heatKern r (x - p.1) : ℂ) * (Real.fourierChar ⟪p.2, p.1⟫_ℝ : ℂ)) :=
        (Complex.continuous_ofReal.comp ((continuous_heatKern r).comp (continuous_const.sub continuous_fst))).mul
          (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst)))
      have heq : (Function.uncurry fun y ξ : R3 => (heatKern r (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫_ℝ • F ξ)) =
          fun p => ((heatKern r (x - p.1) : ℂ) * (Real.fourierChar ⟪p.2, p.1⟫_ℝ : ℂ)) * F p.2 := by
        ext ⟨y, ξ⟩; simp [Function.uncurry, Circle.smul_def, mul_assoc]
      rw [heq]; exact hc1.aestronglyMeasurable.mul hF.aestronglyMeasurable.comp_snd
    refine (hK1.norm.mul_prod hF.norm).mono' hmeas (Eventually.of_forall fun ⟨y, ξ⟩ => ?_)
    simp [Function.uncurry, Circle.smul_def, norm_fourierChar_coe]
  symm
  have hrhs : ∫ y : R3, (heatKern r (x - y) : ℂ) * 𝓕⁻ F y =
      ∫ y : R3, ∫ ξ : R3, (heatKern r (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫_ℝ • F ξ) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [Real.fourierInv_eq, ← integral_const_mul]
  rw [hrhs, integral_integral_swap hprod, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hinner : ∫ y : R3, (heatKern r (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫_ℝ • F ξ) =
      (∫ y : R3, (heatKern r (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫_ℝ : ℂ)) * F ξ := by
    have hfn : (fun y : R3 => (heatKern r (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫_ℝ • F ξ)) =
        fun y => ((heatKern r (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫_ℝ : ℂ)) * F ξ := by
      ext y; simp only [Circle.smul_def, smul_eq_mul, mul_assoc]
    rw [hfn, integral_mul_const]
  dsimp only; rw [hinner]
  have hsub : ∫ y : R3, (heatKern r (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫_ℝ : ℂ) =
      (Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * 𝓕 (fun z : R3 => (heatKern r z : ℂ)) ξ := by
    have hch := integral_sub_left_eq_self (μ := (volume : Measure R3))
      (fun z : R3 => (heatKern r z : ℂ) * (Real.fourierChar ⟪ξ, x - z⟫_ℝ : ℂ)) x
    have hstep : ∫ y : R3, (heatKern r (x - y) : ℂ) * (Real.fourierChar ⟪ξ, y⟫_ℝ : ℂ) =
        ∫ z : R3, (heatKern r z : ℂ) * (Real.fourierChar ⟪ξ, x - z⟫_ℝ : ℂ) := by
      rw [← hch]; refine integral_congr_ae (Eventually.of_forall fun y => ?_); simp [sub_sub_cancel]
    rw [hstep, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    have hchar : (Real.fourierChar ⟪ξ, x - z⟫_ℝ : ℂ) =
        (Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (Real.fourierChar (-⟪z, ξ⟫_ℝ) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
      congr 1; rw [inner_sub_right, real_inner_comm z ξ]; push_cast; ring
    rw [hchar]; ring
  rw [hsub, fourier_heatKern_eq_heatMult hr ξ]
  simp only [Circle.smul_def, smul_eq_mul, mul_assoc]

lemma heatKern_translate_L1_le {r : ℝ} (hr : 0 < r) (h : R3) :
    ∫⁻ z : R3, ENNReal.ofReal |heatKern r (z + h) - heatKern r z| ≤
      ENNReal.ofReal (min 2 (4 * (‖h‖ / Real.sqrt r))) := by
  have htriv : ∫⁻ z : R3, ENNReal.ofReal |heatKern r (z + h) - heatKern r z| ≤ ENNReal.ofReal 2 := by
    have hpt : ∀ z : R3, ENNReal.ofReal |heatKern r (z + h) - heatKern r z| ≤
        ENNReal.ofReal (heatKern r (z + h)) + ENNReal.ofReal (heatKern r z) := fun z => by
      rw [← ENNReal.ofReal_add (heatKern_pos hr _).le (heatKern_pos hr _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := abs_sub (heatKern r (z + h)) (heatKern r z)
      rwa [abs_of_pos (heatKern_pos hr _), abs_of_pos (heatKern_pos hr _)] at this
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (f := fun z => ENNReal.ofReal (heatKern r (z + h)))
        (((continuous_heatKern r).comp (continuous_id.add continuous_const)).measurable.ennreal_ofReal),
      lintegral_add_right_eq_self (fun z => ENNReal.ofReal (heatKern r z)) h,
      ← ofReal_integral_eq_lintegral_ofReal (heatKern_integrable hr) (Eventually.of_forall fun _ => (heatKern_pos hr _).le),
      heatKern_integral hr, ← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num
  have hgrad : ∫⁻ z : R3, ENNReal.ofReal |heatKern r (z + h) - heatKern r z| ≤
      ENNReal.ofReal (4 * (‖h‖ / Real.sqrt r)) := by
    have hftc : ∀ z : R3, |heatKern r (z + h) - heatKern r z| ≤
        ∫ θ in (0 : ℝ)..1, (‖z + θ • h‖ * ‖h‖ / (2 * r)) * heatKern r (z + θ • h) := fun z => by
      let g : ℝ → ℝ := fun θ => heatKern r (z + θ • h)
      have hder : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt g (-(inner ℝ (z + θ • h) h / (2 * r)) * heatKern r (z + θ • h)) θ := fun θ _ => by
        have hline : HasDerivAt (fun t : ℝ => z + t • h) h θ := by
          simpa using ((hasDerivAt_id θ).smul_const h).const_add z
        have hsq : HasDerivAt (fun t : ℝ => ‖z + t • h‖ ^ 2) (2 * inner ℝ (z + θ • h) h) θ := by
          have h1 := hline.inner ℝ hline
          have heq : (fun t : ℝ => inner ℝ (z + t • h) (z + t • h)) = fun t => ‖z + t • h‖ ^ 2 := by
            ext t; exact real_inner_self_eq_norm_sq _
          rw [heq] at h1
          simpa [real_inner_comm, two_mul] using h1
        have harg : HasDerivAt (fun t : ℝ => -(‖z + t • h‖ ^ 2 / (4 * r))) (-(inner ℝ (z + θ • h) h / (2 * r))) θ := by
          have h1 := (hsq.div_const (4 * r)).neg
          have h2 : -(2 * inner ℝ (z + θ • h) h / (4 * r)) = -(inner ℝ (z + θ • h) h / (2 * r)) := by ring
          rwa [h2] at h1
        have hexp := (harg.exp).const_mul ((4 * π * r) ^ (-(3 / 2 : ℝ)))
        have h3 : (4 * π * r) ^ (-(3 / 2 : ℝ)) * (Real.exp (-(‖z + θ • h‖ ^ 2 / (4 * r))) * -(inner ℝ (z + θ • h) h / (2 * r))) =
            -(inner ℝ (z + θ • h) h / (2 * r)) * heatKern r (z + θ • h) := by unfold heatKern; ring
        rwa [h3] at hexp
      have hcont_d : Continuous (fun θ : ℝ => -(inner ℝ (z + θ • h) h / (2 * r)) * heatKern r (z + θ • h)) :=
        ((((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const).div_const _).neg).mul
          ((continuous_heatKern r).comp (continuous_const.add (continuous_id.smul continuous_const)))
      have hcont_b : Continuous (fun θ : ℝ => (‖z + θ • h‖ * ‖h‖ / (2 * r)) * heatKern r (z + θ • h)) :=
        ((((continuous_const.add (continuous_id.smul continuous_const)).norm.mul continuous_const).div_const _)).mul
          ((continuous_heatKern r).comp (continuous_const.add (continuous_id.smul continuous_const)))
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont_d.intervalIntegrable 0 1)
      simp only [g, one_smul, zero_smul, add_zero] at hi
      rw [← hi, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      refine intervalIntegral.integral_mono_on zero_le_one (hcont_d.norm.intervalIntegrable 0 1) (hcont_b.intervalIntegrable 0 1) fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * r),
        abs_of_pos (heatKern_pos hr _)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity))
        (heatKern_pos hr _).le
    have hpt_e : ∀ z : R3, ENNReal.ofReal |heatKern r (z + h) - heatKern r z| ≤
        ∫⁻ θ in Icc (0 : ℝ) 1, ENNReal.ofReal ((‖z + θ • h‖ * ‖h‖ / (2 * r)) * heatKern r (z + θ • h)) := fun z => by
      refine (ENNReal.ofReal_le_ofReal (hftc z)).trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hc : Continuous (fun θ : ℝ => (‖z + θ • h‖ * ‖h‖ / (2 * r)) * heatKern r (z + θ • h)) :=
        ((((continuous_const.add (continuous_id.smul continuous_const)).norm.mul continuous_const).div_const _)).mul
          ((continuous_heatKern r).comp (continuous_const.add (continuous_id.smul continuous_const)))
      have hint : IntegrableOn (fun θ : ℝ => (‖z + θ • h‖ * ‖h‖ / (2 * r)) * heatKern r (z + θ • h)) (Ioc 0 1) volume :=
        (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => mul_nonneg (by positivity) (heatKern_pos hr _).le),
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hm_pair : Measurable (fun p : R3 × ℝ =>
        ENNReal.ofReal ((‖p.1 + p.2 • h‖ * ‖h‖ / (2 * r)) * heatKern r (p.1 + p.2 • h))) :=
      ((((((continuous_fst.add (continuous_snd.smul continuous_const)).norm.mul continuous_const).div_const _)).mul
        ((continuous_heatKern r).comp (continuous_fst.add (continuous_snd.smul continuous_const)))).measurable).ennreal_ofReal
    calc ∫⁻ z : R3, ENNReal.ofReal |heatKern r (z + h) - heatKern r z|
        ≤ ∫⁻ z : R3, ∫⁻ θ in Icc (0 : ℝ) 1, ENNReal.ofReal ((‖z + θ • h‖ * ‖h‖ / (2 * r)) * heatKern r (z + θ • h)) :=
          lintegral_mono hpt_e
      _ = ∫⁻ θ in Icc (0 : ℝ) 1, ∫⁻ z : R3, ENNReal.ofReal ((‖z + θ • h‖ * ‖h‖ / (2 * r)) * heatKern r (z + θ • h)) :=
          lintegral_lintegral_swap hm_pair.aemeasurable
      _ = ∫⁻ _θ in Icc (0 : ℝ) 1, ∫⁻ w : R3, ENNReal.ofReal ((‖w‖ * ‖h‖ / (2 * r)) * heatKern r w) := by
          refine setLIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
          exact lintegral_add_right_eq_self (fun w : R3 => ENNReal.ofReal ((‖w‖ * ‖h‖ / (2 * r)) * heatKern r w)) (θ • h)
      _ = ∫⁻ w : R3, ENNReal.ofReal ((‖w‖ * ‖h‖ / (2 * r)) * heatKern r w) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ w : R3, ENNReal.ofReal ((4 * (‖h‖ / Real.sqrt r)) * heatKern (2 * r) w) := by
          refine lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_
          set u : ℝ := ‖w‖ / Real.sqrt r
          have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
          have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
          have hexp_bd : u * Real.exp (-(u ^ 2 / 4)) ≤ 2 * Real.exp (-(u ^ 2 / 8)) := by
            have h1 : u / 2 ≤ Real.exp (u ^ 2 / 8) := by
              have h2 : u / 2 ≤ 1 + u ^ 2 / 8 := by nlinarith [sq_nonneg (u / 2 - 1)]
              exact h2.trans (by linarith [Real.add_one_le_exp (u ^ 2 / 8)])
            have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(u ^ 2 / 4))).le
            have h4 : Real.exp (u ^ 2 / 8) * Real.exp (-(u ^ 2 / 4)) = Real.exp (-(u ^ 2 / 8)) := by
              rw [← Real.exp_add]; congr 1; ring
            linarith
          have hu_eq : ‖w‖ ^ 2 / (4 * r) = u ^ 2 / 4 := by
            dsimp only [u]; rw [div_pow, hsq]; ring
          have hu_eq2 : ‖w‖ ^ 2 / (4 * (2 * r)) = u ^ 2 / 8 := by
            dsimp only [u]; rw [div_pow, hsq]; ring
          have hpow2 : (4 * π * r) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) * (4 * π * (2 * r)) ^ (-(3 / 2 : ℝ)) := by
            have h21 : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by
              rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
            conv_rhs => rw [show 4 * π * (2 * r) = 2 * (4 * π * r) by ring, Real.mul_rpow (by norm_num) (by positivity)]
            rw [← mul_assoc, h21, one_mul]
          have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
            calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := by rw [Real.rpow_ofNat]; norm_num
          unfold heatKern
          rw [hu_eq, hu_eq2, hpow2]
          have hfac : ‖w‖ * ‖h‖ / (2 * r) = (‖h‖ / (2 * Real.sqrt r)) * u := by
            dsimp only [u]; rw [div_mul_div_comm, mul_assoc 2, ← sq, hsq]; ring
          rw [hfac]
          calc (‖h‖ / (2 * Real.sqrt r)) * u * ((2 : ℝ) ^ (3 / 2 : ℝ) * (4 * π * (2 * r)) ^ (-(3 / 2 : ℝ)) * Real.exp (-(u ^ 2 / 4)))
              = (‖h‖ / (2 * Real.sqrt r)) * (2 : ℝ) ^ (3 / 2 : ℝ) * (4 * π * (2 * r)) ^ (-(3 / 2 : ℝ)) * (u * Real.exp (-(u ^ 2 / 4))) := by ring
            _ ≤ (‖h‖ / (2 * Real.sqrt r)) * (2 : ℝ) ^ (3 / 2 : ℝ) * (4 * π * (2 * r)) ^ (-(3 / 2 : ℝ)) * (2 * Real.exp (-(u ^ 2 / 8))) :=
                mul_le_mul_of_nonneg_left hexp_bd (by positivity)
            _ = (2 : ℝ) ^ (3 / 2 : ℝ) * ((‖h‖ / Real.sqrt r) * ((4 * π * (2 * r)) ^ (-(3 / 2 : ℝ)) * Real.exp (-(u ^ 2 / 8)))) := by ring
            _ ≤ 4 * ((‖h‖ / Real.sqrt r) * ((4 * π * (2 * r)) ^ (-(3 / 2 : ℝ)) * Real.exp (-(u ^ 2 / 8)))) :=
                mul_le_mul_of_nonneg_right h23 (by positivity)
            _ = 4 * (‖h‖ / Real.sqrt r) * ((4 * π * (2 * r)) ^ (-(3 / 2 : ℝ)) * Real.exp (-(u ^ 2 / 8))) := by ring
      _ = ENNReal.ofReal (4 * (‖h‖ / Real.sqrt r)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal ((heatKern_integrable (by positivity : 0 < 2 * r)).const_mul _)
            (Eventually.of_forall fun w => mul_nonneg (by positivity) (heatKern_pos (by positivity) w).le),
            integral_const_mul, heatKern_integral (by positivity), mul_one]
  by_cases hle : 2 ≤ 4 * (‖h‖ / Real.sqrt r)
  · rwa [min_eq_left hle]
  · rw [min_eq_right (le_of_not_ge hle)]; exact hgrad

/- ### Young's Convolution Inequality in `ℝ≥0∞` -/

lemma ennreal_young_L1_Lp {p : ℝ} (hp : 1 < p) {K : R3 → ℝ} (hKm : Measurable K)
    {g : R3 → ℂ} (hgm : Measurable g) {f : R3 → ℂ}
    (hf_bd : ∀ y : R3, ENNReal.ofReal ‖f y‖ ≤ ∫⁻ z : R3, ENNReal.ofReal (K z) * ENNReal.ofReal ‖g (y - z)‖) :
    ∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ p) ≤
      (∫⁻ z : R3, ENNReal.ofReal (K z)) ^ p * ∫⁻ y : R3, ENNReal.ofReal (‖g y‖ ^ p) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hconj : Real.HolderConjugate p (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    field_simp [hp_pos.ne', hp1_pos.ne']; ring
  have hpt : ∀ y : R3, ENNReal.ofReal (‖f y‖ ^ p) ≤
      (∫⁻ z : R3, ENNReal.ofReal (K z)) ^ (p - 1) *
        ∫⁻ z : R3, ENNReal.ofReal (K z) * ENNReal.ofReal (‖g (y - z)‖ ^ p) := fun y => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    have h1 := ENNReal.rpow_le_rpow (hf_bd y) hp_pos.le
    refine h1.trans ?_
    have hsplit : (fun z : R3 => ENNReal.ofReal (K z) * ENNReal.ofReal ‖g (y - z)‖) =
        fun z => (ENNReal.ofReal (K z) ^ (1 / p) * ENNReal.ofReal ‖g (y - z)‖) *
          (ENNReal.ofReal (K z) ^ ((p - 1) / p)) := by
      ext z
      rw [mul_assoc, mul_comm (ENNReal.ofReal ‖g (y - z)‖), ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        show 1 / p + (p - 1) / p = 1 by field_simp [hp_pos.ne']; ring, ENNReal.rpow_one]
    rw [hsplit]
    have hm1 : AEMeasurable (fun z : R3 => ENNReal.ofReal (K z) ^ (1 / p) * ENNReal.ofReal ‖g (y - z)‖) volume :=
      ((hKm.ennreal_ofReal.pow_const _).mul ((hgm.comp (measurable_const.sub measurable_id)).norm.ennreal_ofReal)).aemeasurable
    have hm2 : AEMeasurable (fun z : R3 => ENNReal.ofReal (K z) ^ ((p - 1) / p)) volume :=
      (hKm.ennreal_ofReal.pow_const _).aemeasurable
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hm1 hm2
    have hhp := ENNReal.rpow_le_rpow hhold hp_pos.le
    refine hhp.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, show 1 / (p / (p - 1)) * p = p - 1 by field_simp [hp_pos.ne', hp1_pos.ne'], mul_comm]
    congr 1
    · congr 1; refine lintegral_congr fun z => ?_
      rw [← ENNReal.rpow_mul, show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp_pos.ne', hp1_pos.ne'], ENNReal.rpow_one]
    · refine lintegral_congr fun z => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hm_pair : Measurable (fun p' : R3 × R3 => ENNReal.ofReal (K p'.2) * ENNReal.ofReal (‖g (p'.1 - p'.2)‖ ^ p)) :=
    (hKm.comp measurable_snd).ennreal_ofReal.mul
      ((((hgm.comp (measurable_fst.sub measurable_snd)).norm).pow_const p).ennreal_ofReal)
  calc ∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ p)
      ≤ ∫⁻ y : R3, (∫⁻ z : R3, ENNReal.ofReal (K z)) ^ (p - 1) *
          ∫⁻ z : R3, ENNReal.ofReal (K z) * ENNReal.ofReal (‖g (y - z)‖ ^ p) := lintegral_mono hpt
    _ = (∫⁻ z : R3, ENNReal.ofReal (K z)) ^ (p - 1) *
          ∫⁻ y : R3, ∫⁻ z : R3, ENNReal.ofReal (K z) * ENNReal.ofReal (‖g (y - z)‖ ^ p) :=
        lintegral_const_mul _ (hm_pair.lintegral_prod_right')
    _ = (∫⁻ z : R3, ENNReal.ofReal (K z)) ^ (p - 1) *
          ∫⁻ z : R3, ∫⁻ y : R3, ENNReal.ofReal (K z) * ENNReal.ofReal (‖g (y - z)‖ ^ p) := by
        rw [lintegral_lintegral_swap hm_pair.aemeasurable]
    _ = (∫⁻ z : R3, ENNReal.ofReal (K z)) ^ (p - 1) *
          ∫⁻ z : R3, ENNReal.ofReal (K z) * ∫⁻ y : R3, ENNReal.ofReal (‖g y‖ ^ p) := by
        congr 1; refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun y : R3 => ENNReal.ofReal (‖g y‖ ^ p)) z]
    _ = (∫⁻ z : R3, ENNReal.ofReal (K z)) ^ (p - 1) *
          ((∫⁻ z : R3, ENNReal.ofReal (K z)) * ∫⁻ y : R3, ENNReal.ofReal (‖g y‖ ^ p)) := by
        rw [lintegral_mul_const _ hKm.ennreal_ofReal]
    _ = (∫⁻ z : R3, ENNReal.ofReal (K z)) ^ p * ∫⁻ y : R3, ENNReal.ofReal (‖g y‖ ^ p) := by
        rw [← mul_assoc]
        congr 1
        conv_lhs => arg 2; rw [← ENNReal.rpow_one (∫⁻ z : R3, ENNReal.ofReal (K z))]
        rw [← ENNReal.rpow_add_of_nonneg _ _ hp1_pos.le zero_le_one, sub_add_cancel]

/- ### Geometric Series & Schur Kernel Integral -/

lemma tsum_zpow_min_le {b : ℝ} (hb : 1 < b) {a : ℝ} (ha : 0 < a) :
    ∑' k : ℤ, ENNReal.ofReal (min (a * b ^ k) (a * b ^ k)⁻¹) ≤
      ENNReal.ofReal (2 / (1 - b⁻¹)) := by
  have hb0 : 0 < b := by linarith
  have hbi_lt : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hbi_nn : 0 ≤ b⁻¹ := by positivity
  set k₀ : ℤ := -(⌈Real.logb b a⌉ : ℤ)
  have hk0_le : a * b ^ k₀ ≤ 1 := by
    have hlog : Real.logb b a ≤ (⌈Real.logb b a⌉ : ℝ) := Int.le_ceil _
    have h1 : a ≤ b ^ (⌈Real.logb b a⌉ : ℝ) := by
      have h2 := Real.rpow_le_rpow_of_exponent_le hb.le hlog
      rwa [Real.rpow_logb hb0 hb.ne' ha] at h2
    rw [Real.rpow_intCast] at h1
    dsimp only [k₀]; rw [zpow_neg, ← div_eq_mul_inv, div_le_one (zpow_pos hb0 _)]
    exact h1
  have hk0_gt : b⁻¹ < a * b ^ k₀ := by
    have hlog : (⌈Real.logb b a⌉ : ℝ) - 1 < Real.logb b a := by linarith [Int.ceil_lt_add_one (Real.logb b a)]
    have h1 : b ^ ((⌈Real.logb b a⌉ : ℝ) - 1) < a := by
      have h2 := Real.rpow_lt_rpow_of_exponent_lt hb hlog
      rwa [Real.rpow_logb hb0 hb.ne' ha] at h2
    rw [Real.rpow_sub hb0, Real.rpow_intCast, Real.rpow_one, div_eq_mul_inv] at h1
    have h2 := mul_lt_mul_of_pos_right h1 (zpow_pos hb0 k₀)
    dsimp only [k₀] at h2 ⊢
    rw [zpow_neg] at h2 ⊢
    have hmul : b ^ (⌈Real.logb b a⌉ : ℤ) * b⁻¹ * (b ^ (⌈Real.logb b a⌉ : ℤ))⁻¹ = b⁻¹ := by
      rw [mul_right_comm, mul_inv_cancel₀ (zpow_pos hb0 _).ne', one_mul]
    linarith
  have hsplit : ∑' k : ℤ, ENNReal.ofReal (min (a * b ^ k) (a * b ^ k)⁻¹) ≤
      (∑' n : ℕ, ENNReal.ofReal (min (a * b ^ (k₀ - (n : ℤ))) (a * b ^ (k₀ - (n : ℤ)))⁻¹)) +
      (∑' n : ℕ, ENNReal.ofReal (min (a * b ^ (k₀ + 1 + (n : ℤ))) (a * b ^ (k₀ + 1 + (n : ℤ)))⁻¹)) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let s1 : Finset ℕ := (s.filter (fun k : ℤ => k ≤ k₀)).image (fun k => Int.toNat (k₀ - k))
    let s2 : Finset ℕ := (s.filter (fun k : ℤ => ¬ k ≤ k₀)).image (fun k => Int.toNat (k - (k₀ + 1)))
    have hle1 : ∑ k ∈ s.filter (fun k : ℤ => k ≤ k₀), ENNReal.ofReal (min (a * b ^ k) (a * b ^ k)⁻¹) ≤
        ∑ n ∈ s1, ENNReal.ofReal (min (a * b ^ (k₀ - (n : ℤ))) (a * b ^ (k₀ - (n : ℤ)))⁻¹) := by
      refine le_of_eq (Finset.sum_nbij (fun k => Int.toNat (k₀ - k)) ?_ ?_ ?_ ?_)
      · intro k hk; exact Finset.mem_image_of_mem _ hk
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
        have h1 : ((Int.toNat (k₀ - k₁) : ℕ) : ℤ) = k₀ - k₁ := Int.toNat_of_nonneg (by omega)
        have h2 : ((Int.toNat (k₀ - k₂) : ℕ) : ℤ) = k₀ - k₂ := Int.toNat_of_nonneg (by omega)
        have h' : ((Int.toNat (k₀ - k₁) : ℕ) : ℤ) = ((Int.toNat (k₀ - k₂) : ℕ) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) h
        omega
      · intro n hn; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn; exact ⟨k, hk, rfl⟩
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter] at hk
        have h1 : ((Int.toNat (k₀ - k) : ℕ) : ℤ) = k₀ - k := Int.toNat_of_nonneg (by omega)
        have h2 : k₀ - ((Int.toNat (k₀ - k) : ℕ) : ℤ) = k := by omega
        rw [h2]
    have hle2 : ∑ k ∈ s.filter (fun k : ℤ => ¬ k ≤ k₀), ENNReal.ofReal (min (a * b ^ k) (a * b ^ k)⁻¹) ≤
        ∑ n ∈ s2, ENNReal.ofReal (min (a * b ^ (k₀ + 1 + (n : ℤ))) (a * b ^ (k₀ + 1 + (n : ℤ)))⁻¹) := by
      refine le_of_eq (Finset.sum_nbij (fun k => Int.toNat (k - (k₀ + 1))) ?_ ?_ ?_ ?_)
      · intro k hk; exact Finset.mem_image_of_mem _ hk
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
        have h1 : ((Int.toNat (k₁ - (k₀ + 1)) : ℕ) : ℤ) = k₁ - (k₀ + 1) := Int.toNat_of_nonneg (by omega)
        have h2 : ((Int.toNat (k₂ - (k₀ + 1)) : ℕ) : ℤ) = k₂ - (k₀ + 1) := Int.toNat_of_nonneg (by omega)
        have h' : ((Int.toNat (k₁ - (k₀ + 1)) : ℕ) : ℤ) = ((Int.toNat (k₂ - (k₀ + 1)) : ℕ) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) h
        omega
      · intro n hn; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn; exact ⟨k, hk, rfl⟩
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter] at hk
        have h1 : ((Int.toNat (k - (k₀ + 1)) : ℕ) : ℤ) = k - (k₀ + 1) := Int.toNat_of_nonneg (by omega)
        have h2 : k₀ + 1 + ((Int.toNat (k - (k₀ + 1)) : ℕ) : ℤ) = k := by omega
        rw [h2]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun k : ℤ => k ≤ k₀)]
    exact add_le_add (hle1.trans (ENNReal.sum_le_tsum s1)) (hle2.trans (ENNReal.sum_le_tsum s2))
  have hgeom : ∑' n : ℕ, ENNReal.ofReal (b⁻¹ ^ n) = ENNReal.ofReal ((1 - b⁻¹)⁻¹) := by
    have h1 : ∀ n : ℕ, ENNReal.ofReal (b⁻¹ ^ n) = (ENNReal.ofReal b⁻¹) ^ n := fun n =>
      ENNReal.ofReal_pow hbi_nn n
    simp_rw [h1]
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hbi_nn,
      ENNReal.ofReal_inv_of_pos (sub_pos.mpr hbi_lt)]
  have hleft : ∑' n : ℕ, ENNReal.ofReal (min (a * b ^ (k₀ - (n : ℤ))) (a * b ^ (k₀ - (n : ℤ)))⁻¹) ≤
      ENNReal.ofReal ((1 - b⁻¹)⁻¹) := by
    rw [← hgeom]; refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
    refine (min_le_left _ _).trans ?_
    rw [zpow_sub₀ hb0.ne', zpow_natCast, div_eq_mul_inv, ← mul_assoc, ← inv_pow]
    exact mul_le_of_le_one_left (pow_nonneg hbi_nn n) hk0_le
  have hright : ∑' n : ℕ, ENNReal.ofReal (min (a * b ^ (k₀ + 1 + (n : ℤ))) (a * b ^ (k₀ + 1 + (n : ℤ)))⁻¹) ≤
      ENNReal.ofReal ((1 - b⁻¹)⁻¹) := by
    rw [← hgeom]; refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
    refine (min_le_right _ _).trans ?_
    have hge1 : 1 ≤ a * b ^ (k₀ + 1) := by
      rw [zpow_add_one₀ hb0.ne', ← mul_assoc]
      have h1 := mul_lt_mul_of_pos_right hk0_gt hb0
      rw [inv_mul_cancel₀ hb0.ne'] at h1; exact h1.le
    rw [zpow_add₀ hb0.ne', zpow_natCast, ← mul_assoc, mul_inv, ← inv_pow]
    exact mul_le_of_le_one_left (pow_nonneg hbi_nn n) (inv_le_one_of_one_le₀ hge1)
  refine hsplit.trans ((add_le_add hleft hright).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

noncomputable def schurKern (u : R3) : ℝ :=
  ‖u‖ ^ (-(3 : ℝ)) * min (‖u‖ ^ (1 / 2 : ℝ)) (‖u‖ ^ (-(1 / 2 : ℝ)))

lemma schurKern_nonneg (u : R3) : 0 ≤ schurKern u := by
  unfold schurKern; exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_min (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))

lemma measurable_schurKern : Measurable schurKern := by
  unfold schurKern
  exact (continuous_norm.measurable.pow_const _).mul
    ((continuous_norm.measurable.pow_const _).min (continuous_norm.measurable.pow_const _))

lemma schurKern_integrable : Integrable schurKern volume := by
  refine ⟨measurable_schurKern.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall schurKern_nonneg)]
  let S : ℤ → Set R3 := fun m => {u : R3 | (2 : ℝ) ^ m ≤ ‖u‖ ∧ ‖u‖ < (2 : ℝ) ^ (m + 1)}
  have hSm : ∀ m : ℤ, MeasurableSet (S m) := fun m =>
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hcov : ({0}ᶜ : Set R3) ⊆ ⋃ m : ℤ, S m := fun u hu => by
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hu)
    refine Set.mem_iUnion.mpr ⟨⌊Real.logb 2 ‖u‖⌋, ?_, ?_⟩
    · rw [← Real.rpow_intCast]
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Int.floor_le (Real.logb 2 ‖u‖))
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hpos] at h1
    · rw [← Real.rpow_intCast]; push_cast
      have h1 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (Int.lt_floor_add_one (Real.logb 2 ‖u‖))
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hpos] at h1
  have hvol_ball : ∀ R : ℝ, 0 < R → volume {u : R3 | ‖u‖ ≤ R} ≤ ENNReal.ofReal ((2 * R) ^ 3) := fun R hR => by
    let box : Set R3 := WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin 3 => Icc (-R) R)
    have hsub : {u : R3 | ‖u‖ ≤ R} ⊆ box := fun u hu i _ => by
      have h1 : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) u i
      exact abs_le.mp (h1.trans hu)
    have hmeas_eq : volume box = ENNReal.ofReal ((2 * R) ^ 3) := by
      dsimp only [box]
      rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, MeasureTheory.volume_pi_pi]
      simp [Real.volume_Icc, show R - -R = 2 * R by ring, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)]
    exact (measure_mono hsub).trans hmeas_eq.le
  have hzero : volume ({0} : Set R3) = 0 := measure_singleton 0
  have hsplit : ∫⁻ u : R3, ENNReal.ofReal (schurKern u) ≤
      ∑' m : ℤ, ∫⁻ u in S m, ENNReal.ofReal (schurKern u) := by
    have hcompl : (({0}ᶜ : Set R3) : Set R3) =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ]; simpa using hzero
    have h1 : ∫⁻ u : R3, ENNReal.ofReal (schurKern u) =
        ∫⁻ u in ({0}ᶜ : Set R3), ENNReal.ofReal (schurKern u) := by
      rw [← setLIntegral_univ, Measure.restrict_congr_set hcompl.symm]
    rw [h1]
    exact (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
  set b : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hshell : ∀ m : ℤ,
      ∫⁻ u in S m, ENNReal.ofReal (schurKern u) ≤
        ENNReal.ofReal 128 * ENNReal.ofReal (min (1 * b ^ m) (1 * b ^ m)⁻¹) := fun m => by
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
    have h2m1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := zpow_pos (by norm_num) (m + 1)
    have hbd_u : ∀ u ∈ S m, schurKern u ≤
        ((2 : ℝ) ^ m) ^ (-(3 : ℝ)) * (2 * min (1 * b ^ m) (1 * b ^ m)⁻¹) := fun u hu => by
      have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le h2m hu.1
      have h3 : ‖u‖ ^ (-(3 : ℝ)) ≤ ((2 : ℝ) ^ m) ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h2m hu.1 (by norm_num)
      have hmin : min (‖u‖ ^ (1 / 2 : ℝ)) (‖u‖ ^ (-(1 / 2 : ℝ))) ≤
          2 * min (1 * b ^ m) (1 * b ^ m)⁻¹ := by
        have hpos_m : ((2 : ℝ) ^ m) ^ (1 / 2 : ℝ) = b ^ m := by
          dsimp only [b]; rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast,
            ← Real.rpow_mul (by norm_num), mul_comm]
        have hneg_m : ((2 : ℝ) ^ m) ^ (-(1 / 2 : ℝ)) = (b ^ m)⁻¹ := by
          rw [Real.rpow_neg h2m.le, hpos_m]
        rw [one_mul, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        refine le_min ?_ ?_
        · have h1 : ‖u‖ ^ (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hu_pos.le hu.2.le (by norm_num)
          have h2 : ((2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ) = b * b ^ m := by
            rw [zpow_add_one₀ (by norm_num), mul_comm, Real.mul_rpow (by norm_num) h2m.le, hpos_m]
          have h3' : b ≤ 2 := by
            dsimp only [b]; calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          calc min (‖u‖ ^ (1 / 2 : ℝ)) (‖u‖ ^ (-(1 / 2 : ℝ))) ≤ ‖u‖ ^ (1 / 2 : ℝ) := min_le_left _ _
            _ ≤ b * b ^ m := by linarith
            _ ≤ 2 * b ^ m := mul_le_mul_of_nonneg_right h3' (by positivity)
        · have h1 : ‖u‖ ^ (-(1 / 2 : ℝ)) ≤ ((2 : ℝ) ^ m) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos h2m hu.1 (by norm_num)
          rw [hneg_m] at h1
          have h2 : (b ^ m)⁻¹ ≤ 2 * (b ^ m)⁻¹ := by linarith [inv_nonneg.mpr (zpow_nonneg (by positivity : 0 ≤ b) m)]
          exact (min_le_right _ _).trans (h1.trans h2)
      exact mul_le_mul h3 hmin (by positivity) (by positivity)
    have hvol_S : volume (S m) ≤ ENNReal.ofReal (64 * ((2 : ℝ) ^ m) ^ 3) := by
      have hsub : S m ⊆ {u : R3 | ‖u‖ ≤ (2 : ℝ) ^ (m + 1)} := fun u hu => hu.2.le
      refine (measure_mono hsub).trans ((hvol_ball _ h2m1).trans (le_of_eq ?_))
      congr 1; rw [zpow_add_one₀ (by norm_num)]; ring
    have hle1 : ∫⁻ u in S m, ENNReal.ofReal (schurKern u) ≤
        ENNReal.ofReal (((2 : ℝ) ^ m) ^ (-(3 : ℝ)) * (2 * min (1 * b ^ m) (1 * b ^ m)⁻¹)) * volume (S m) := by
      calc ∫⁻ u in S m, ENNReal.ofReal (schurKern u)
          ≤ ∫⁻ _u in S m, ENNReal.ofReal (((2 : ℝ) ^ m) ^ (-(3 : ℝ)) * (2 * min (1 * b ^ m) (1 * b ^ m)⁻¹)) :=
            setLIntegral_mono_ae' (hSm m) (Eventually.of_forall fun u hu => ENNReal.ofReal_le_ofReal (hbd_u u hu))
        _ = _ := setLIntegral_const _ _
    refine hle1.trans ((mul_le_mul' le_rfl hvol_S).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [Real.rpow_neg h2m.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hne : ((2 : ℝ) ^ m) ^ 3 ≠ 0 := pow_ne_zero 3 h2m.ne'
    field_simp [hne]; ring
  calc ∫⁻ u : R3, ENNReal.ofReal (schurKern u)
      ≤ ∑' m : ℤ, ENNReal.ofReal 128 * ENNReal.ofReal (min (1 * b ^ m) (1 * b ^ m)⁻¹) :=
        hsplit.trans (ENNReal.tsum_le_tsum hshell)
    _ = ENNReal.ofReal 128 * ∑' m : ℤ, ENNReal.ofReal (min (1 * b ^ m) (1 * b ^ m)⁻¹) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal 128 * ENNReal.ofReal (2 / (1 - b⁻¹)) :=
        mul_le_mul' le_rfl (tsum_zpow_min_le hb zero_lt_one)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

noncomputable def schurConst : ℝ := ∫ u : R3, schurKern u

lemma schurConst_nonneg : 0 ≤ schurConst := integral_nonneg schurKern_nonneg

lemma schur_kernel_scale_inv (k : ℤ) :
    ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) *
        min (((2 : ℝ) ^ k * ‖h‖) ^ (1 / 2 : ℝ)) (((2 : ℝ) ^ k * ‖h‖) ^ (-(1 / 2 : ℝ)))) =
      ENNReal.ofReal schurConst := by
  set c : ℝ := (2 : ℝ) ^ k
  have hc : 0 < c := zpow_pos (by norm_num) k
  have hcomp : ∫ h : R3, schurKern (c • h) = (c ^ 3)⁻¹ * schurConst := by
    have h1 := Measure.integral_comp_smul (μ := (volume : Measure R3)) (f := schurKern) c
    have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    simpa [hdim, schurConst, smul_eq_mul, abs_of_pos (pow_pos hc 3)] using h1
  have hpt : ∀ h : R3, schurKern (c • h) =
      (c ^ 3)⁻¹ * (‖h‖ ^ (-(3 : ℝ)) * min ((c * ‖h‖) ^ (1 / 2 : ℝ)) ((c * ‖h‖) ^ (-(1 / 2 : ℝ)))) := fun h => by
    unfold schurKern
    rw [norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg h),
      Real.rpow_neg hc.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc]
  have hint_c : Integrable (fun h : R3 => schurKern (c • h)) volume := by
    have h1 := schurKern_integrable.comp_smul hc.ne'
    simpa using h1
  have hint_k : Integrable (fun h : R3 => ‖h‖ ^ (-(3 : ℝ)) * min ((c * ‖h‖) ^ (1 / 2 : ℝ)) ((c * ‖h‖) ^ (-(1 / 2 : ℝ)))) volume := by
    have hfn : (fun h : R3 => ‖h‖ ^ (-(3 : ℝ)) * min ((c * ‖h‖) ^ (1 / 2 : ℝ)) ((c * ‖h‖) ^ (-(1 / 2 : ℝ)))) =
        fun h => c ^ 3 * schurKern (c • h) := by
      ext h; rw [hpt h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hc.ne'), one_mul]
    rw [hfn]; exact hint_c.const_mul (c ^ 3)
  have heq_r : ∫ h : R3, ‖h‖ ^ (-(3 : ℝ)) * min ((c * ‖h‖) ^ (1 / 2 : ℝ)) ((c * ‖h‖) ^ (-(1 / 2 : ℝ))) = schurConst := by
    have h1 : (c ^ 3)⁻¹ * ∫ h : R3, ‖h‖ ^ (-(3 : ℝ)) * min ((c * ‖h‖) ^ (1 / 2 : ℝ)) ((c * ‖h‖) ^ (-(1 / 2 : ℝ))) =
        (c ^ 3)⁻¹ * schurConst := by
      rw [← integral_const_mul]
      simpa [hpt] using hcomp
    exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 3 hc.ne')) h1
  rw [← heq_r, ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun h => by
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_min (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)))]

/- ### Dyadic Gaussian Heat Shells & Free-Wave `B8` Interpolation -/

noncomputable def rk (k : ℤ) : ℝ := (4 : ℝ) ^ (-k : ℤ)

lemma rk_pos (k : ℤ) : 0 < rk k := zpow_pos (by norm_num) _

noncomputable def ψShell (k : ℤ) (ξ : R3) : ℝ :=
  heatMult (rk k) ξ - heatMult (4 * rk k) ξ

noncomputable def ψTilde (k : ℤ) (ξ : R3) : ℝ :=
  heatMult (rk k / 2) ξ - heatMult (7 * rk k / 2) ξ

lemma ψShell_eq_mul (k : ℤ) (ξ : R3) :
    ψShell k ξ = heatMult (rk k / 2) ξ * ψTilde k ξ := by
  unfold ψShell ψTilde heatMult
  rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
  congr 2 <;> ring

lemma ψTilde_nonneg (k : ℤ) (ξ : R3) : 0 ≤ ψTilde k ξ := by
  unfold ψTilde heatMult
  have hr : 0 < rk k := rk_pos k
  have hle : -(4 * π ^ 2 * (7 * rk k / 2) * ‖ξ‖ ^ 2) ≤ -(4 * π ^ 2 * (rk k / 2) * ‖ξ‖ ^ 2) := by
    have h0 : 0 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
    nlinarith
  linarith [Real.exp_le_exp.mpr hle]

lemma ψTilde_le_one (k : ℤ) (ξ : R3) : ψTilde k ξ ≤ 1 := by
  unfold ψTilde
  have h1 := heatMult_le_one (by linarith [rk_pos k] : 0 ≤ rk k / 2) ξ
  have h2 := heatMult_pos (7 * rk k / 2) ξ
  linarith

lemma ψShell_abs_le_one (k : ℤ) (ξ : R3) : |ψShell k ξ| ≤ 1 := by
  rw [ψShell_eq_mul, abs_mul, abs_of_pos (heatMult_pos _ _), abs_of_nonneg (ψTilde_nonneg k ξ)]
  exact mul_le_one₀ (heatMult_le_one (by linarith [rk_pos k]) ξ) (ψTilde_nonneg k ξ) (ψTilde_le_one k ξ)

lemma tsum_ψTilde_sq_le (ξ : R3) (hξ : ξ ≠ 0) :
    ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ k * (ψTilde k ξ) ^ 2) ≤
      ENNReal.ofReal (27 * (4 * π ^ 2 * ‖ξ‖ ^ 2)) := by
  have ha : 0 < 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
    have hnp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    positivity
  have hpt : ∀ k : ℤ, (4 : ℝ) ^ k * (ψTilde k ξ) ^ 2 ≤
      9 * (4 * π ^ 2 * ‖ξ‖ ^ 2) * min ((4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹ * (4 : ℝ) ^ k)
        (((4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹ * (4 : ℝ) ^ k)⁻¹) := fun k => by
    set u : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2 * rk k
    have hu : 0 < u := mul_pos ha (rk_pos k)
    have h4k_eq : (4 : ℝ) ^ k = (4 * π ^ 2 * ‖ξ‖ ^ 2) * u⁻¹ := by
      dsimp only [u, rk]; rw [zpow_neg, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    have hu_inv : ((4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹ * (4 : ℝ) ^ k) = u⁻¹ := by
      dsimp only [u, rk]; rw [zpow_neg]; field_simp [ha.ne', (zpow_pos (by norm_num : (0 : ℝ) < 4) k).ne']
    have hψ_eq : ψTilde k ξ = Real.exp (-(u / 2)) * (1 - Real.exp (-(3 * u))) := by
      unfold ψTilde heatMult; dsimp only [u]
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2 <;> ring
    have h1sub : 1 - Real.exp (-(3 * u)) ≤ min 1 (3 * u) := by
      refine le_min (by linarith [Real.exp_pos (-(3 * u))]) ?_
      linarith [Real.add_one_le_exp (-(3 * u))]
    have hψ_bd : ψTilde k ξ ≤ Real.exp (-(u / 2)) * min 1 (3 * u) := by
      rw [hψ_eq]; exact mul_le_mul_of_nonneg_left h1sub (Real.exp_pos _).le
    have hsq_bd : (ψTilde k ξ) ^ 2 ≤ Real.exp (-u) * (min 1 (3 * u)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (ψTilde_nonneg k ξ) hψ_bd 2
      rw [mul_pow, ← Real.exp_nat_mul] at h1
      rw [show ((2 : ℕ) : ℝ) * -(u / 2) = -u by push_cast; ring] at h1
      exact h1
    rw [hu_inv, inv_inv, h4k_eq, mul_assoc]
    have hmin_bd : u⁻¹ * (ψTilde k ξ) ^ 2 ≤ 9 * min u⁻¹ u := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9)]
      refine le_min ?_ ?_
      · have h1 : (ψTilde k ξ) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (ψTilde_nonneg k ξ) (ψTilde_le_one k ξ) 2; simpa using this
        have h2 : u⁻¹ * (ψTilde k ξ) ^ 2 ≤ u⁻¹ := mul_le_of_le_one_right (inv_nonneg.mpr hu.le) h1
        linarith [inv_pos.mpr hu]
      · have h1 : (ψTilde k ξ) ^ 2 ≤ (3 * u) ^ 2 := by
          refine hsq_bd.trans ?_
          have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hm : (min 1 (3 * u)) ^ 2 ≤ (3 * u) ^ 2 := pow_le_pow_left₀ (le_min zero_le_one (by positivity)) (min_le_right _ _) 2
          nlinarith [sq_nonneg (min 1 (3 * u)), sq_nonneg (3 * u)]
        have h2 : u⁻¹ * (ψTilde k ξ) ^ 2 ≤ u⁻¹ * (3 * u) ^ 2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hu.le)
        have h3 : u⁻¹ * (3 * u) ^ 2 = 9 * u := by field_simp [hu.ne']; ring
        linarith
    have hmul := mul_le_mul_of_nonneg_left hmin_bd ha.le
    linarith
  have hsum := tsum_zpow_min_le (b := (4 : ℝ)) (by norm_num) (inv_pos.mpr ha)
  have h1 : ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ k * (ψTilde k ξ) ^ 2) ≤
      ENNReal.ofReal (9 * (4 * π ^ 2 * ‖ξ‖ ^ 2)) *
        ∑' k : ℤ, ENNReal.ofReal (min ((4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹ * (4 : ℝ) ^ k)
          (((4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹ * (4 : ℝ) ^ k)⁻¹)) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hpt k)
  refine h1.trans ((mul_le_mul' le_rfl hsum).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h23 : (2 : ℝ) / (1 - (4 : ℝ)⁻¹) ≤ 3 := by norm_num
  nlinarith

noncomputable def vShell (f : SchwartzMap R3 ℂ) (k : ℤ) (s : ℝ) (x : R3) : ℂ :=
  𝓕⁻ (fun ξ => (ψShell k ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)) x

noncomputable def wShell (f : SchwartzMap R3 ℂ) (k : ℤ) (s : ℝ) (x : R3) : ℂ :=
  𝓕⁻ (fun ξ => (ψTilde k ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)) x

lemma continuous_vShell (f : SchwartzMap R3 ℂ) (k : ℤ) (s : ℝ) : Continuous (vShell f k s) := by
  have hFd : ∀ ξ, 𝓕 (f : R3 → ℂ) ξ = (𝓕 f : SchwartzMap R3 ℂ) ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  have heq : vShell f k s = fun x => ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ x) : ℂ) *
      ((ψShell k ξ : ℂ) * (schrodMult s ξ * (𝓕 f : SchwartzMap R3 ℂ) ξ)) := by
    ext x; unfold vShell; rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, hFd]
  rw [heq]
  refine continuous_of_dominated (bound := fun ξ : R3 => ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖) ?_ ?_ (𝓕 f).integrable.norm ?_
  · intro x
    have h1 : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ)) := by
      have h : (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ)) =
          fun ξ => Complex.exp (((2 * π * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) := by
        ext ξ; rw [Real.fourierChar_apply]
      rw [h]
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ).flip x).continuous)).mul continuous_const)
    exact (h1.mul ((Complex.continuous_ofReal.comp ((continuous_heatMult _).sub (continuous_heatMult _))).mul
      ((continuous_schrodMult s).mul (𝓕 f).continuous))).aestronglyMeasurable
  · intro x; refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul, norm_fourierChar_coe, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, norm_schrodMult, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ψShell_abs_le_one k ξ)
  · refine Eventually.of_forall fun ξ => ?_
    have h1 : Continuous (fun x : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ)) := by
      have h : (fun x : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ)) =
          fun x => Complex.exp (((2 * π * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) := by
        ext x; rw [Real.fourierChar_apply]
      rw [h]
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul (innerSL ℝ ξ).continuous)).mul continuous_const)
    exact h1.mul continuous_const

set_option maxHeartbeats 800000 in
lemma continuous_wShell_joint (f : SchwartzMap R3 ℂ) (k : ℤ) :
    Continuous (fun p : ℝ × R3 => wShell f k p.1 p.2) := by
  have hFd : ∀ ξ, 𝓕 (f : R3 → ℂ) ξ = (𝓕 f : SchwartzMap R3 ℂ) ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  have heq : (fun p : ℝ × R3 => wShell f k p.1 p.2) =
      fun p => ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ p.2) : ℂ) *
        ((ψTilde k ξ : ℂ) * (schrodMult p.1 ξ * (𝓕 f : SchwartzMap R3 ℂ) ξ)) := by
    ext p; unfold wShell; rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, hFd]
  rw [heq]
  refine continuous_of_dominated (bound := fun ξ : R3 => ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖) ?_ ?_
    (𝓕 f).integrable.norm ?_
  · intro p
    have h1 : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) := by
      have h : (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) =
          fun ξ => Complex.exp (((2 * π * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) := by
        ext ξ; rw [Real.fourierChar_apply]
      rw [h]
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ).flip p.2).continuous)).mul continuous_const)
    exact (h1.mul ((Complex.continuous_ofReal.comp ((continuous_heatMult _).sub (continuous_heatMult _))).mul
      ((continuous_schrodMult p.1).mul (𝓕 f).continuous))).aestronglyMeasurable
  · intro p; refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul, norm_fourierChar_coe, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ψTilde_nonneg k ξ), norm_mul, norm_schrodMult, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ψTilde_le_one k ξ)
  · refine Eventually.of_forall fun ξ => ?_
    have h1 : Continuous (fun p : ℝ × R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) := by
      have h : (fun p : ℝ × R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) =
          fun p => Complex.exp (((2 * π * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) := by
        ext p; rw [Real.fourierChar_apply]
      rw [h]
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ ξ).continuous.comp continuous_snd))).mul continuous_const)
    have h2 : Continuous (fun p : ℝ × R3 => schrodMult p.1 ξ) := by
      unfold schrodMult
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).mul continuous_const).neg).mul continuous_const)
    exact h1.mul (continuous_const.mul (h2.mul continuous_const))

set_option maxHeartbeats 800000 in
lemma vShell_diff_eq_conv (f : SchwartzMap R3 ℂ) (k : ℤ) (s : ℝ) (y h : R3) :
    vShell f k s (y + h) - vShell f k s y =
      ∫ z : R3, ((heatKern (rk k / 2) (z + h) - heatKern (rk k / 2) z : ℝ) : ℂ) * wShell f k s (y - z) := by
  have hFd : ∀ ξ, 𝓕 (f : R3 → ℂ) ξ = (𝓕 f : SchwartzMap R3 ℂ) ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  have hF_int : Integrable (fun ξ => (ψTilde k ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)) volume := by
    refine (𝓕 f).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · simp_rw [hFd]
      exact ((Complex.continuous_ofReal.comp ((continuous_heatMult _).sub (continuous_heatMult _))).mul
        ((continuous_schrodMult s).mul (𝓕 f).continuous)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψTilde_nonneg k ξ),
        norm_mul, norm_schrodMult, one_mul, hFd]
      exact mul_le_of_le_one_left (norm_nonneg _) (ψTilde_le_one k ξ)
  have hv_conv : ∀ x : R3, vShell f k s x = ∫ y' : R3, (heatKern (rk k / 2) (x - y') : ℂ) * wShell f k s y' := fun x => by
    unfold vShell wShell
    have hfn : (fun ξ => (ψShell k ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)) =
        fun ξ => (heatMult (rk k / 2) ξ : ℂ) * ((ψTilde k ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)) := by
      ext ξ; rw [ψShell_eq_mul, Complex.ofReal_mul, mul_assoc]
    rw [hfn]
    exact fourierInv_heatMult_mul (by linarith [rk_pos k]) hF_int x
  have hch1 : vShell f k s (y + h) = ∫ z : R3, (heatKern (rk k / 2) (z + h) : ℂ) * wShell f k s (y - z) := by
    rw [hv_conv (y + h)]
    have hsub := integral_sub_left_eq_self (μ := (volume : Measure R3))
      (fun z : R3 => (heatKern (rk k / 2) (z + h) : ℂ) * wShell f k s (y - z)) y
    rw [← hsub]; refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    dsimp only; rw [sub_sub_cancel, show y - y' + h = y + h - y' by abel]
  have hch2 : vShell f k s y = ∫ z : R3, (heatKern (rk k / 2) z : ℂ) * wShell f k s (y - z) := by
    rw [hv_conv y]
    have hsub := integral_sub_left_eq_self (μ := (volume : Measure R3))
      (fun z : R3 => (heatKern (rk k / 2) z : ℂ) * wShell f k s (y - z)) y
    rw [← hsub]; refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    dsimp only; rw [sub_sub_cancel]
  have hw_bdd : ∀ u : R3, ‖wShell f k s u‖ ≤ ∫ ξ : R3, ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖ := fun u => by
    unfold wShell; rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ?_ (𝓕 f).integrable.norm fun ξ => ?_
    · refine hF_int.norm.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [Circle.smul_def, smul_eq_mul,
        show ‖((Real.fourierChar ⟪ξ, u⟫_ℝ : Circle) : ℂ) * ((ψTilde k ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ))‖ =
          ‖((Real.fourierChar ⟪ξ, u⟫_ℝ : Circle) : ℂ)‖ * ‖(ψTilde k ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)‖ from norm_mul _ _,
        norm_fourierChar_coe, one_mul]
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψTilde_nonneg k ξ),
        norm_mul, norm_schrodMult, one_mul, hFd]
      exact mul_le_of_le_one_left (norm_nonneg _) (ψTilde_le_one k ξ)
  have hint_shift : ∀ v : R3, Integrable (fun z : R3 => (heatKern (rk k / 2) (z + v) : ℂ) * wShell f k s (y - z)) volume := fun v => by
    have hK : Integrable (fun z : R3 => heatKern (rk k / 2) (z + v)) volume :=
      (heatKern_integrable (by linarith [rk_pos k])).comp_add_right v
    have hc : Continuous (fun z : R3 => (heatKern (rk k / 2) (z + v) : ℂ) * wShell f k s (y - z)) :=
      (Complex.continuous_ofReal.comp ((continuous_heatKern _).comp (continuous_id.add continuous_const))).mul
        (Continuous.comp (f := fun z : R3 => (s, y - z)) (g := fun p : ℝ × R3 => wShell f k p.1 p.2)
          (continuous_wShell_joint f k) (continuous_const.prodMk (continuous_const.sub continuous_id)))
    refine (hK.const_mul (∫ ξ : R3, ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatKern_pos (by linarith [rk_pos k]) _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hw_bdd _) (heatKern_pos (by linarith [rk_pos k]) _).le
  rw [hch1, hch2, ← integral_sub (hint_shift h) (by simpa using hint_shift 0)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only; rw [Complex.ofReal_sub, sub_mul]

set_option maxHeartbeats 1600000 in
lemma wShell_eq_conv_Ufree (f : SchwartzMap R3 ℂ) (k : ℤ) (s : ℝ) (y : R3) :
    wShell f k s y = ∫ z : R3, ((heatKern (rk k / 2) z - heatKern (7 * rk k / 2) z : ℝ) : ℂ) * Ufree s (f : R3 → ℂ) (y - z) := by
  have hFd : ∀ ξ, 𝓕 (f : R3 → ℂ) ξ = (𝓕 f : SchwartzMap R3 ℂ) ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  have hF_int : Integrable (fun ξ => schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ) volume := by
    refine (𝓕 f).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · simp_rw [hFd]; exact ((continuous_schrodMult s).mul (𝓕 f).continuous).aestronglyMeasurable
    · rw [norm_mul, norm_schrodMult, one_mul, hFd]
  have hr1 : 0 < rk k / 2 := by linarith [rk_pos k]
  have hr2 : 0 < 7 * rk k / 2 := by linarith [rk_pos k]
  have hsub_f : ∀ r : ℝ, 0 < r → Integrable (fun ξ => (heatMult r ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)) volume := fun r hr => by
    refine hF_int.norm.mono' ((Complex.continuous_ofReal.comp (continuous_heatMult r)).aestronglyMeasurable.mul hF_int.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatMult_pos r ξ).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (heatMult_le_one hr.le ξ)
  have hsplit : wShell f k s y =
      𝓕⁻ (fun ξ => (heatMult (rk k / 2) ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)) y -
      𝓕⁻ (fun ξ => (heatMult (7 * rk k / 2) ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)) y := by
    unfold wShell ψTilde
    rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
    have hi : ∀ r : ℝ, 0 < r → Integrable (fun ξ : R3 => Real.fourierChar ⟪ξ, y⟫_ℝ •
        ((heatMult r ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ))) volume := fun r hr => by
      refine (hsub_f r hr).norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((Real.continuous_fourierChar.comp ((innerSL ℝ).flip y).continuous).aestronglyMeasurable.smul (hsub_f r hr).aestronglyMeasurable)
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul]
    rw [← integral_sub (hi _ hr1) (hi _ hr2)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [Complex.ofReal_sub, sub_mul, smul_sub]
  rw [hsplit, fourierInv_heatMult_mul hr1 hF_int y, fourierInv_heatMult_mul hr2 hF_int y]
  have hU_bdd : ∀ u : R3, ‖Ufree s (f : R3 → ℂ) u‖ ≤ ∫ ξ : R3, ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖ := fun u => by
    unfold Ufree; rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ?_ (𝓕 f).integrable.norm fun ξ => ?_
    · refine hF_int.norm.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [Circle.smul_def, smul_eq_mul,
        show ‖((Real.fourierChar ⟪ξ, u⟫_ℝ : Circle) : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)‖ =
          ‖((Real.fourierChar ⟪ξ, u⟫_ℝ : Circle) : ℂ)‖ * ‖schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ‖ from norm_mul _ _,
        norm_fourierChar_coe, one_mul]
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul, norm_schrodMult, one_mul, hFd]
  have hch : ∀ r : ℝ, 0 < r →
      ∫ y' : R3, (heatKern r (y - y') : ℂ) * 𝓕⁻ (fun ξ => schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ) y' =
        ∫ z : R3, (heatKern r z : ℂ) * Ufree s (f : R3 → ℂ) (y - z) := fun r _ => by
    have hsub := integral_sub_left_eq_self (μ := (volume : Measure R3))
      (fun z : R3 => (heatKern r z : ℂ) * Ufree s (f : R3 → ℂ) (y - z)) y
    rw [← hsub]; refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    dsimp only; rw [sub_sub_cancel]; rfl
  have hint_r : ∀ r : ℝ, 0 < r → Integrable (fun z : R3 => (heatKern r z : ℂ) * Ufree s (f : R3 → ℂ) (y - z)) volume := fun r hr => by
    have hc : Continuous (fun z : R3 => (heatKern r z : ℂ) * Ufree s (f : R3 → ℂ) (y - z)) :=
      (Complex.continuous_ofReal.comp (continuous_heatKern r)).mul
        (Continuous.comp (f := fun z : R3 => (s, y - z)) (g := fun p : ℝ × R3 => Ufree p.1 (f : R3 → ℂ) p.2)
          (Ufree_continuous_joint f) (continuous_const.prodMk (continuous_const.sub continuous_id)))
    refine ((heatKern_integrable hr).const_mul (∫ ξ : R3, ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatKern_pos hr z).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hU_bdd _) (heatKern_pos hr z).le
  rw [hch _ hr1, hch _ hr2, ← integral_sub (hint_r _ hr1) (hint_r _ hr2)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only; rw [Complex.ofReal_sub, sub_mul]

lemma wShell_L10_le (f : SchwartzMap R3 ℂ) (k : ℤ) (s : ℝ) :
    ∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 10) ≤
      ENNReal.ofReal (2 ^ 10) * ∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) y‖ ^ 10) := by
  have hr1 : 0 < rk k / 2 := by linarith [rk_pos k]
  have hr2 : 0 < 7 * rk k / 2 := by linarith [rk_pos k]
  let K : R3 → ℝ := fun z => heatKern (rk k / 2) z + heatKern (7 * rk k / 2) z
  have hKm : Measurable K := ((continuous_heatKern _).add (continuous_heatKern _)).measurable
  have hK_int : ∫⁻ z : R3, ENNReal.ofReal (K z) = ENNReal.ofReal 2 := by
    have hi : Integrable K volume := (heatKern_integrable hr1).add (heatKern_integrable hr2)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => add_nonneg (heatKern_pos hr1 z).le (heatKern_pos hr2 z).le),
      integral_add (heatKern_integrable hr1) (heatKern_integrable hr2), heatKern_integral hr1, heatKern_integral hr2]
    norm_num
  have hbd : ∀ y : R3, ENNReal.ofReal ‖wShell f k s y‖ ≤ ∫⁻ z : R3, ENNReal.ofReal (K z) * ENNReal.ofReal ‖Ufree s (f : R3 → ℂ) (y - z)‖ := fun y => by
    rw [wShell_eq_conv_Ufree f k s y]
    have hnorm : ‖∫ z : R3, ((heatKern (rk k / 2) z - heatKern (7 * rk k / 2) z : ℝ) : ℂ) * Ufree s (f : R3 → ℂ) (y - z)‖ ≤
        ∫ z : R3, K z * ‖Ufree s (f : R3 → ℂ) (y - z)‖ := by
      have hU_bdd : ∀ u : R3, ‖Ufree s (f : R3 → ℂ) u‖ ≤ ∫ ξ : R3, ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖ := fun u => by
        unfold Ufree; rw [Real.fourierInv_eq]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono ?_ (𝓕 f).integrable.norm fun ξ => ?_
        · refine (𝓕 f).integrable.norm.congr (Eventually.of_forall fun ξ => ?_)
          dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
            norm_mul, norm_schrodMult, one_mul, ← SchwartzMap.fourier_coe]
        · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
            norm_mul, norm_schrodMult, one_mul, ← SchwartzMap.fourier_coe]
      have hdom : Integrable (fun z : R3 => K z * ‖Ufree s (f : R3 → ℂ) (y - z)‖) volume := by
        have hc : Continuous (fun z : R3 => K z * ‖Ufree s (f : R3 → ℂ) (y - z)‖) :=
          ((continuous_heatKern _).add (continuous_heatKern _)).mul
            (((Ufree_continuous_joint f).comp (continuous_const.prodMk (continuous_const.sub continuous_id))).norm)
        refine (((heatKern_integrable hr1).add (heatKern_integrable hr2)).const_mul (∫ ξ : R3, ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖)).mono'
          hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (heatKern_pos hr1 z).le (heatKern_pos hr2 z).le) (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hU_bdd _) (add_nonneg (heatKern_pos hr1 z).le (heatKern_pos hr2 z).le)
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hdom
        (Eventually.of_forall fun z => ?_))
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := abs_sub (heatKern (rk k / 2) z) (heatKern (7 * rk k / 2) z)
      rwa [abs_of_pos (heatKern_pos hr1 z), abs_of_pos (heatKern_pos hr2 z)] at h1
    refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
    have hK_nn : ∀ z : R3, 0 ≤ K z := fun z => add_nonneg (heatKern_pos hr1 z).le (heatKern_pos hr2 z).le
    rw [ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall fun z => mul_nonneg (hK_nn z) (norm_nonneg _))]
    · exact lintegral_mono fun z => le_of_eq (ENNReal.ofReal_mul (hK_nn z))
    · have hU_bdd : ∀ u : R3, ‖Ufree s (f : R3 → ℂ) u‖ ≤ ∫ ξ : R3, ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖ := fun u => by
        unfold Ufree; rw [Real.fourierInv_eq]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono ?_ (𝓕 f).integrable.norm fun ξ => ?_
        · refine (𝓕 f).integrable.norm.congr (Eventually.of_forall fun ξ => ?_)
          dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
            norm_mul, norm_schrodMult, one_mul, ← SchwartzMap.fourier_coe]
        · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
            norm_mul, norm_schrodMult, one_mul, ← SchwartzMap.fourier_coe]
      have hc : Continuous (fun z : R3 => K z * ‖Ufree s (f : R3 → ℂ) (y - z)‖) :=
        ((continuous_heatKern _).add (continuous_heatKern _)).mul
          (((Ufree_continuous_joint f).comp (continuous_const.prodMk (continuous_const.sub continuous_id))).norm)
      refine (((heatKern_integrable hr1).add (heatKern_integrable hr2)).const_mul (∫ ξ : R3, ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖)).mono'
        hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nn z) (norm_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hU_bdd _) (hK_nn z)
  have hyoung := ennreal_young_L1_Lp (p := (10 : ℝ)) (by norm_num) hKm
    ((Ufree_continuous_joint f).comp (continuous_const.prodMk continuous_id)).measurable hbd
  simp only [Real.rpow_ofNat] at hyoung
  rw [hK_int, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), Real.rpow_ofNat] at hyoung
  exact hyoung

lemma vShell_diff_L4_le (f : SchwartzMap R3 ℂ) (k : ℤ) (s : ℝ) (h : R3) :
    (∫⁻ y : R3, ENNReal.ofReal (‖vShell f k s (y + h) - vShell f k s y‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (8 * min 1 ((2 : ℝ) ^ k * ‖h‖)) *
        (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (1 / 4 : ℝ) := by
  have hr : 0 < rk k / 2 := by linarith [rk_pos k]
  let K : R3 → ℝ := fun z => |heatKern (rk k / 2) (z + h) - heatKern (rk k / 2) z|
  have hKm : Measurable K := (((continuous_heatKern _).comp (continuous_id.add continuous_const)).sub (continuous_heatKern _)).abs.measurable
  have hK_le : ∫⁻ z : R3, ENNReal.ofReal (K z) ≤ ENNReal.ofReal (8 * min 1 ((2 : ℝ) ^ k * ‖h‖)) := by
    refine (heatKern_translate_L1_le hr h).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8), mul_one]
    refine le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans ?_)
    have hsqrt : Real.sqrt (rk k / 2) = (2 : ℝ) ^ (-k : ℤ) / Real.sqrt 2 := by
      have h1 : rk k = ((2 : ℝ) ^ (-k : ℤ)) ^ 2 := by
        unfold rk; rw [← zpow_natCast, ← zpow_mul]; norm_cast; rw [mul_comm, zpow_mul]; norm_num
      rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (zpow_pos (by norm_num) _).le]
    rw [hsqrt, div_div_eq_mul_div, div_eq_mul_inv, zpow_neg, inv_inv]
    have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have h4s : 4 * Real.sqrt 2 ≤ 8 := by linarith
    have heq : 4 * (‖h‖ * Real.sqrt 2 * (2 : ℝ) ^ k) = (4 * Real.sqrt 2) * ((2 : ℝ) ^ k * ‖h‖) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right h4s (by positivity)
  have hw_bdd : ∀ u : R3, ‖wShell f k s u‖ ≤ ∫ ξ : R3, ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖ := fun u => by
    have hFd : ∀ ξ, 𝓕 (f : R3 → ℂ) ξ = (𝓕 f : SchwartzMap R3 ℂ) ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
    unfold wShell; rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ?_ (𝓕 f).integrable.norm fun ξ => ?_
    · refine (𝓕 f).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · simp_rw [hFd]
        exact ((Real.continuous_fourierChar.comp ((innerSL ℝ).flip u).continuous).aestronglyMeasurable.smul
          (((Complex.continuous_ofReal.comp ((continuous_heatMult _).sub (continuous_heatMult _))).mul
            ((continuous_schrodMult s).mul (𝓕 f).continuous)).aestronglyMeasurable)).norm
      · rw [Real.norm_of_nonneg (norm_nonneg _), Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψTilde_nonneg k ξ),
          norm_mul, norm_schrodMult, one_mul, hFd]
        exact mul_le_of_le_one_left (norm_nonneg _) (ψTilde_le_one k ξ)
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψTilde_nonneg k ξ),
        norm_mul, norm_schrodMult, one_mul, hFd]
      exact mul_le_of_le_one_left (norm_nonneg _) (ψTilde_le_one k ξ)
  have hK_int : Integrable K volume :=
    (((heatKern_integrable hr).comp_add_right h).sub (heatKern_integrable hr)).abs
  have hbd : ∀ y : R3, ENNReal.ofReal ‖vShell f k s (y + h) - vShell f k s y‖ ≤
      ∫⁻ z : R3, ENNReal.ofReal (K z) * ENNReal.ofReal ‖wShell f k s (y - z)‖ := fun y => by
    rw [vShell_diff_eq_conv f k s y h]
    have hdom : Integrable (fun z : R3 => K z * ‖wShell f k s (y - z)‖) volume := by
      have hc : Continuous (fun z : R3 => K z * ‖wShell f k s (y - z)‖) :=
        (((continuous_heatKern _).comp (continuous_id.add continuous_const)).sub (continuous_heatKern _)).abs.mul
          (((continuous_wShell_joint f k).comp (continuous_const.prodMk (continuous_const.sub continuous_id))).norm)
      refine (hK_int.const_mul (∫ ξ : R3, ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖)).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hw_bdd _) (abs_nonneg _)
    have hnorm : ‖∫ z : R3, ((heatKern (rk k / 2) (z + h) - heatKern (rk k / 2) z : ℝ) : ℂ) * wShell f k s (y - z)‖ ≤
        ∫ z : R3, K z * ‖wShell f k s (y - z)‖ := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hdom
        (Eventually.of_forall fun z => ?_))
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hdom (Eventually.of_forall fun z => mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact lintegral_mono fun z => le_of_eq (ENNReal.ofReal_mul (abs_nonneg _))
  have hyoung := ennreal_young_L1_Lp (p := (4 : ℝ)) (by norm_num) hKm
    ((continuous_wShell_joint f k).comp (continuous_const.prodMk continuous_id)).measurable hbd
  simp only [Real.rpow_ofNat] at hyoung
  have hp := ENNReal.rpow_le_rpow hyoung (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (4 : ℝ) * (1 / 4) = 1 by norm_num, ENNReal.rpow_one] at hp
  exact hp.trans (mul_le_mul' hK_le le_rfl)

lemma vShell_tsum_tendsto (f : SchwartzMap R3 ℂ) (s : ℝ) (x : R3) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), vShell f k s x)
      atTop (𝓝 (Ufree s (f : R3 → ℂ) x)) := by
  have hFd : ∀ ξ, 𝓕 (f : R3 → ℂ) ξ = (𝓕 f : SchwartzMap R3 ℂ) ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  have hsum_ψ : ∀ (N : ℕ) (ξ : R3),
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψShell k ξ =
        heatMult (rk (N : ℤ)) ξ - heatMult (rk (-(N : ℤ) - 1)) ξ := fun N ξ => by
    induction N with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zero_sub]
      unfold ψShell rk; congr 2; rw [show (4 : ℝ) * (4 : ℝ) ^ (-(0 : ℤ)) = (4 : ℝ) ^ (-(-1 : ℤ)) by norm_num]
    | succ n ih =>
      have hdecomp : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem1 : -((n + 1 : ℕ) : ℤ) ∉ insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hmem2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hdecomp, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih]
      unfold ψShell
      have h4a : 4 * rk ((n + 1 : ℕ) : ℤ) = rk (n : ℤ) := by
        unfold rk; rw [← zpow_one_add₀ (by norm_num : (4 : ℝ) ≠ 0)]; congr 1; push_cast; omega
      have h4b : 4 * rk (-((n + 1 : ℕ) : ℤ)) = rk (-((n + 1 : ℕ) : ℤ) - 1) := by
        unfold rk; rw [← zpow_one_add₀ (by norm_num : (4 : ℝ) ≠ 0)]; congr 1; push_cast; omega
      have h4c : rk (-((n + 1 : ℕ) : ℤ)) = rk (-(n : ℤ) - 1) := by
        unfold rk; congr 1; push_cast; omega
      rw [h4a, h4b, h4c]; ring
  have hsum_int : ∀ N : ℕ,
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), vShell f k s x =
        ∫ ξ : R3, Real.fourierChar ⟪ξ, x⟫_ℝ •
          (((heatMult (rk (N : ℤ)) ξ - heatMult (rk (-(N : ℤ) - 1)) ξ : ℝ) : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)) := fun N => by
    unfold vShell
    simp_rw [Real.fourierInv_eq]
    rw [← integral_finset_sum]
    · refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← Finset.smul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum_ψ N ξ]
    · intro k _
      refine (𝓕 f).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · simp_rw [hFd]
        exact ((Real.continuous_fourierChar.comp ((innerSL ℝ).flip x).continuous).aestronglyMeasurable.smul
          ((Complex.continuous_ofReal.comp ((continuous_heatMult _).sub (continuous_heatMult _))).mul
            ((continuous_schrodMult s).mul (𝓕 f).continuous)).aestronglyMeasurable)
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_schrodMult, one_mul, hFd]
        exact mul_le_of_le_one_left (norm_nonneg _) (ψShell_abs_le_one k ξ)
  simp_rw [hsum_int]
  unfold Ufree; rw [Real.fourierInv_eq]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖) ?_ (𝓕 f).integrable.norm ?_ ?_
  · intro N
    simp_rw [hFd]
    exact ((Real.continuous_fourierChar.comp ((innerSL ℝ).flip x).continuous).aestronglyMeasurable.smul
      ((Complex.continuous_ofReal.comp ((continuous_heatMult _).sub (continuous_heatMult _))).mul
        ((continuous_schrodMult s).mul (𝓕 f).continuous)).aestronglyMeasurable)
  · intro N; refine Eventually.of_forall fun ξ => ?_
    rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_schrodMult, one_mul, hFd]
    have hle1 : |heatMult (rk (N : ℤ)) ξ - heatMult (rk (-(N : ℤ) - 1)) ξ| ≤ 1 := by
      have h1 : rk (N : ℤ) ≤ rk (-(N : ℤ) - 1) := by
        unfold rk; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hle_hm : heatMult (rk (-(N : ℤ) - 1)) ξ ≤ heatMult (rk (N : ℤ)) ξ := by
        unfold heatMult
        have h0 : 0 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
        exact Real.exp_le_exp.mpr (by nlinarith)
      rw [abs_of_nonneg (by linarith)]
      linarith [heatMult_le_one (rk_pos (N : ℤ)).le ξ, heatMult_pos (rk (-(N : ℤ) - 1)) ξ]
    exact mul_le_of_le_one_left (norm_nonneg _) hle1
  · have hzero : volume ({0} : Set R3) = 0 := measure_singleton 0
    filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ hξ
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hξ)
    have h1 : Tendsto (fun N : ℕ => heatMult (rk (N : ℤ)) ξ) atTop (𝓝 1) := by
      unfold heatMult rk
      have h0 : Tendsto (fun N : ℕ => (4 : ℝ) ^ (-(N : ℤ))) atTop (𝓝 0) := by
        have : (fun N : ℕ => (4 : ℝ) ^ (-(N : ℤ))) = fun N => ((4 : ℝ)⁻¹) ^ N := by
          ext N; rw [zpow_neg, zpow_natCast, inv_pow]
        rw [this]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have harg : Tendsto (fun N : ℕ => -(4 * π ^ 2 * (4 : ℝ) ^ (-(N : ℤ)) * ‖ξ‖ ^ 2)) atTop (𝓝 0) := by
        simpa using ((h0.const_mul (4 * π ^ 2)).mul_const (‖ξ‖ ^ 2)).neg
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp harg
    have h2 : Tendsto (fun N : ℕ => heatMult (rk (-(N : ℤ) - 1)) ξ) atTop (𝓝 0) := by
      unfold heatMult rk
      have hinf : Tendsto (fun N : ℕ => (4 : ℝ) ^ (-(-(N : ℤ) - 1))) atTop atTop := by
        have : (fun N : ℕ => (4 : ℝ) ^ (-(-(N : ℤ) - 1))) = fun N => 4 * (4 : ℝ) ^ N := by
          ext N; rw [show -(-(N : ℤ) - 1) = (N : ℤ) + 1 by omega, zpow_add_one₀ (by norm_num), zpow_natCast, mul_comm]
        rw [this]; exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
      have harg : Tendsto (fun N : ℕ => -(4 * π ^ 2 * (4 : ℝ) ^ (-(-(N : ℤ) - 1)) * ‖ξ‖ ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((hinf.const_mul_atTop (by positivity)).atTop_mul_const (by positivity))
      exact Real.tendsto_exp_atBot.comp harg
    have hsub : Tendsto (fun N : ℕ => ((heatMult (rk (N : ℤ)) ξ - heatMult (rk (-(N : ℤ) - 1)) ξ : ℝ) : ℂ)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (h1.sub h2)
    simpa using (hsub.mul_const (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)).const_smul (Real.fourierChar ⟪ξ, x⟫_ℝ)

lemma tsum_sq_le_sq_tsum (a : ℤ → ℝ≥0∞) : ∑' k : ℤ, a k ^ 2 ≤ (∑' k : ℤ, a k) ^ 2 := by
  simp_rw [sq]
  calc ∑' k : ℤ, a k * a k
      ≤ ∑' k : ℤ, a k * ∑' j : ℤ, a j := ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl (ENNReal.le_tsum k)
    _ = (∑' k : ℤ, a k) * ∑' j : ℤ, a j := ENNReal.tsum_mul_right

lemma B8s_le_sum_shells (f : SchwartzMap R3 ℂ) (s : ℝ) :
    ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
        (∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4)) ^ (2 : ℝ) ≤
      ENNReal.ofReal (8 ^ 8 * 7 ^ 7 * schurConst) *
        ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) *
          (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ) := by
  have hL4_sum : ∀ h : R3,
      (∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
        ∑' k : ℤ, (∫⁻ y : R3, ENNReal.ofReal (‖vShell f k s (y + h) - vShell f k s y‖ ^ 4)) ^ (1 / 4 : ℝ) := fun h => by
    let S_N : ℕ → R3 → ℂ := fun N y => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (vShell f k s (y + h) - vShell f k s y)
    have hlim : ∀ y : R3, Tendsto (fun N => ENNReal.ofReal (‖S_N N y‖ ^ 4)) atTop
        (𝓝 (ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4))) := fun y => by
      have h1 := (vShell_tsum_tendsto f s (y + h)).sub (vShell_tsum_tendsto f s y)
      have heq : (fun N : ℕ => S_N N y) = fun N : ℕ =>
          (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), vShell f k s (y + h)) -
          (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), vShell f k s y) := by
        ext N; simp [S_N, Finset.sum_sub_distrib]
      simp_rw [congrFun heq]
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((h1.norm).pow 4)
    have hfatou : ∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4) ≤
        liminf (fun N : ℕ => ∫⁻ y : R3, ENNReal.ofReal (‖S_N N y‖ ^ 4)) atTop := by
      have hpt : ∀ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4) =
          liminf (fun N : ℕ => ENNReal.ofReal (‖S_N N y‖ ^ 4)) atTop := fun y => (hlim y).liminf_eq.symm
      simp_rw [hpt]
      refine lintegral_liminf_le fun N => ?_
      have hc : Continuous (S_N N) := continuous_finset_sum _ fun k _ =>
        ((continuous_vShell f k s).comp (continuous_id.add continuous_const)).sub (continuous_vShell f k s)
      exact (hc.norm.pow 4).measurable.ennreal_ofReal
    have hmink : ∀ N : ℕ, (∫⁻ y : R3, ENNReal.ofReal (‖S_N N y‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
        ∑' k : ℤ, (∫⁻ y : R3, ENNReal.ofReal (‖vShell f k s (y + h) - vShell f k s y‖ ^ 4)) ^ (1 / 4 : ℝ) := fun N => by
      have hconv : ∀ g : R3 → ℂ, (∫⁻ y : R3, ENNReal.ofReal (‖g y‖ ^ 4)) ^ (1 / 4 : ℝ) = eLpNorm g 4 volume := fun g => by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun y => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat]
      rw [hconv (S_N N)]
      have hsum_fn : S_N N = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fun y => vShell f k s (y + h) - vShell f k s y := by
        ext y; simp [S_N]
      rw [hsum_fn]
      have htri : eLpNorm (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fun y => vShell f k s (y + h) - vShell f k s y) 4 volume ≤
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), eLpNorm (fun y => vShell f k s (y + h) - vShell f k s y) 4 volume :=
        eLpNorm_sum_le (fun k _ => (((continuous_vShell f k s).comp (continuous_id.add continuous_const)).sub
          (continuous_vShell f k s)).aestronglyMeasurable) (by norm_num)
      refine htri.trans ?_
      simp_rw [← hconv]
      exact ENNReal.sum_le_tsum _
    have hlim_bd : liminf (fun N : ℕ => ∫⁻ y : R3, ENNReal.ofReal (‖S_N N y‖ ^ 4)) atTop ≤
        (∑' k : ℤ, (∫⁻ y : R3, ENNReal.ofReal (‖vShell f k s (y + h) - vShell f k s y‖ ^ 4)) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
      refine liminf_le_of_le ⟨0, eventually_map.mpr (Eventually.of_forall fun _ => zero_le)⟩ fun b hb => ?_
      obtain ⟨N, hN⟩ := hb.exists
      have h4 := ENNReal.rpow_le_rpow (hmink N) (by norm_num : (0 : ℝ) ≤ 4)
      rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.rpow_one] at h4
      exact hN.trans h4
    have h4 := ENNReal.rpow_le_rpow (hfatou.trans hlim_bd) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← ENNReal.rpow_mul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, ENNReal.rpow_one] at h4
  let α : ℤ → R3 → ℝ := fun k h => min (((2 : ℝ) ^ k * ‖h‖) ^ (1 / 2 : ℝ)) (((2 : ℝ) ^ k * ‖h‖) ^ (-(1 / 2 : ℝ)))
  have hα_nn : ∀ k h, 0 ≤ α k h := fun k h => le_min (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  have hpt_h : ∀ h : R3, h ≠ 0 →
      ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (8 ^ 8 * 7 ^ 7) *
          ∑' k : ℤ, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * α k h) *
            (ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) * (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ)) := fun h hh => by
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hmin_id : ∀ k : ℤ, min 1 ((2 : ℝ) ^ k * ‖h‖) =
        ‖h‖ ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * α k h := fun k => by
      set u : ℝ := (2 : ℝ) ^ k * ‖h‖
      have hu : 0 < u := mul_pos (zpow_pos (by norm_num) k) hh_pos
      have hfac : ‖h‖ ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) = u ^ (1 / 2 : ℝ) := by
        dsimp only [u]; rw [mul_comm, Real.mul_rpow (zpow_pos (by norm_num) k).le hh_pos.le]
      rw [hfac]; dsimp only [α]
      by_cases hle : u ≤ 1
      · have h1 : u ^ (1 / 2 : ℝ) ≤ u ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hu.le]
          have hu1 : u ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hu.le hle (by norm_num)
          exact hu1.trans (one_le_inv₀ (Real.rpow_pos_of_pos hu _) |>.mpr hu1)
        rw [min_eq_right hle, min_eq_left h1, ← Real.rpow_add hu, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      · push Not at hle
        have h1 : u ^ (-(1 / 2 : ℝ)) ≤ u ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_neg hu.le]
          have hu1 : 1 ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow hle.le (by norm_num)
          exact (inv_le_one_of_one_le₀ hu1).trans hu1
        rw [min_eq_left hle.le, min_eq_right h1, ← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]
    have hα_sum : ∑' k : ℤ, ENNReal.ofReal (α k h) ≤ ENNReal.ofReal 7 := by
      set b : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)
      have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by norm_num)
      have hα_eq : ∀ k : ℤ, α k h = min (‖h‖ ^ (1 / 2 : ℝ) * b ^ k) (‖h‖ ^ (1 / 2 : ℝ) * b ^ k)⁻¹ := fun k => by
        dsimp only [α, b]
        have h1 : ((2 : ℝ) ^ k * ‖h‖) ^ (1 / 2 : ℝ) = ‖h‖ ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ k := by
          rw [mul_comm, Real.mul_rpow hh_pos.le (zpow_pos (by norm_num) k).le]
          congr 1
          rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_intCast ((2 : ℝ) ^ (1 / 2 : ℝ)) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        rw [Real.rpow_neg (by positivity), h1]
      simp_rw [hα_eq]
      refine (tsum_zpow_min_le hb (Real.rpow_pos_of_pos hh_pos _)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hb_ge : (7 / 5 : ℝ) ≤ b := by
        dsimp only [b]; rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        have hsq : ((7 / 5 : ℝ) : ℝ) ^ 2 ≤ 2 := by norm_num
        calc (7 / 5 : ℝ) = ((7 / 5 : ℝ) ^ 2) ^ (2 : ℝ)⁻¹ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (2 : ℝ) ^ (2 : ℝ)⁻¹ := Real.rpow_le_rpow (by norm_num) hsq (by norm_num)
      have hbi : b⁻¹ ≤ 5 / 7 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      rw [div_le_iff₀ (by linarith : 0 < 1 - b⁻¹)]; linarith
    let X : ℤ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) * (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (1 / 4 : ℝ)
    have hL4_bd : (∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4)) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal (8 * ‖h‖ ^ (1 / 2 : ℝ)) * ∑' k : ℤ, ENNReal.ofReal (α k h) * X k := by
      refine (hL4_sum h).trans ((ENNReal.tsum_le_tsum fun k => vShell_diff_L4_le f k s h).trans (le_of_eq ?_))
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [hmin_id k]; dsimp only [X]
      rw [show 8 * (‖h‖ ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * α k h) =
          (8 * ‖h‖ ^ (1 / 2 : ℝ)) * (α k h * ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (hα_nn k h), mul_assoc, mul_assoc]
    have h8_bd : (∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (8 ^ 8 * ‖h‖ ^ 4) * (∑' k : ℤ, ENNReal.ofReal (α k h) * X k) ^ (8 : ℝ) := by
      have hp := ENNReal.rpow_le_rpow hL4_bd (by norm_num : (0 : ℝ) ≤ 8)
      rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 8 = 2 by norm_num,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hp
      refine hp.trans (le_of_eq ?_)
      congr 2
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hh_pos.le,
        show (1 / 2 : ℝ) * 8 = 4 by norm_num, Real.rpow_ofNat, Real.rpow_ofNat]
    have hhold : (∑' k : ℤ, ENNReal.ofReal (α k h) * X k) ^ (8 : ℝ) ≤
        ENNReal.ofReal (7 ^ 7) * ∑' k : ℤ, ENNReal.ofReal (α k h) * (X k) ^ (8 : ℝ) := by
      have hconj : Real.HolderConjugate (8 : ℝ) (8 / 7 : ℝ) := by
        rw [Real.holderConjugate_iff]; norm_num
      have hsplit : ∀ k : ℤ, ENNReal.ofReal (α k h) * X k =
          (ENNReal.ofReal (α k h) ^ (1 / 8 : ℝ) * X k) * (ENNReal.ofReal (α k h) ^ (7 / 8 : ℝ)) := fun k => by
        rw [mul_comm (ENNReal.ofReal (α k h) ^ (1 / 8 : ℝ)) (X k), mul_assoc,
          ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          show (1 / 8 : ℝ) + 7 / 8 = 1 by norm_num, ENNReal.rpow_one, mul_comm]
      have hl := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ) hconj
        (Measurable.of_discrete.aemeasurable) (Measurable.of_discrete.aemeasurable)
        (f := fun k : ℤ => ENNReal.ofReal (α k h) ^ (1 / 8 : ℝ) * X k)
        (g := fun k : ℤ => ENNReal.ofReal (α k h) ^ (7 / 8 : ℝ))
      simp_rw [lintegral_count, Pi.mul_apply] at hl
      have hts_eq : ∑' k : ℤ, ENNReal.ofReal (α k h) * X k =
          ∑' k : ℤ, (ENNReal.ofReal (α k h) ^ (1 / 8 : ℝ) * X k) * ENNReal.ofReal (α k h) ^ (7 / 8 : ℝ) :=
        tsum_congr hsplit
      rw [← hts_eq] at hl
      have hp := ENNReal.rpow_le_rpow hl (by norm_num : (0 : ℝ) ≤ 8)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one, ← ENNReal.rpow_mul,
        show 1 / (8 / 7 : ℝ) * 8 = 7 by norm_num, mul_comm] at hp
      have h1 : (∑' k : ℤ, (ENNReal.ofReal (α k h) ^ (7 / 8 : ℝ)) ^ (8 / 7 : ℝ)) ^ (7 : ℝ) ≤ ENNReal.ofReal (7 ^ 7) := by
        have hsimp : ∀ k : ℤ, (ENNReal.ofReal (α k h) ^ (7 / 8 : ℝ)) ^ (8 / 7 : ℝ) = ENNReal.ofReal (α k h) := fun k => by
          rw [← ENNReal.rpow_mul, show (7 / 8 : ℝ) * (8 / 7) = 1 by norm_num, ENNReal.rpow_one]
        simp_rw [hsimp]
        refine (ENNReal.rpow_le_rpow hα_sum (by norm_num)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), Real.rpow_ofNat]
      have h2 : ∑' k : ℤ, (ENNReal.ofReal (α k h) ^ (1 / 8 : ℝ) * X k) ^ (8 : ℝ) =
          ∑' k : ℤ, ENNReal.ofReal (α k h) * (X k) ^ (8 : ℝ) := by
        refine tsum_congr fun k => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one]
      rw [h2] at hp
      exact hp.trans (mul_le_mul' h1 le_rfl)
    have hX8 : ∀ k : ℤ, (X k) ^ (8 : ℝ) =
        ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) * (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ) := fun k => by
      dsimp only [X]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (1 / 4 : ℝ) * 8 = 2 by norm_num, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.rpow_mul (zpow_pos (by norm_num) k).le, show (1 / 2 : ℝ) * 8 = 4 by norm_num,
        Real.rpow_ofNat, ← zpow_natCast, ← zpow_mul,
        show (4 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ (2 : ℤ)) ^ (2 * k) by norm_num, ← zpow_mul]
      congr 2; ring
    calc ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            (∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4)) ^ (2 : ℝ)
        ≤ ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            (ENNReal.ofReal (8 ^ 8 * ‖h‖ ^ 4) * (ENNReal.ofReal (7 ^ 7) * ∑' k : ℤ, ENNReal.ofReal (α k h) * (X k) ^ (8 : ℝ))) :=
          mul_le_mul' le_rfl (h8_bd.trans (mul_le_mul' le_rfl hhold))
      _ = ENNReal.ofReal (8 ^ 8 * 7 ^ 7) *
            (ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ))) * ∑' k : ℤ, ENNReal.ofReal (α k h) * (X k) ^ (8 : ℝ)) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 ^ 8 * 7 ^ 7)]
          congr 2
          have hpow : ‖h‖ ^ (-(7 : ℝ)) * ‖h‖ ^ 4 = ‖h‖ ^ (-(3 : ℝ)) := by
            rw [← Real.rpow_natCast ‖h‖ 4, ← Real.rpow_add hh_pos]; norm_num
          linarith only [hpow, show ‖h‖ ^ (-(7 : ℝ)) * (8 ^ 8 * ‖h‖ ^ 4) * 7 ^ 7 = 8 ^ 8 * 7 ^ 7 * (‖h‖ ^ (-(7 : ℝ)) * ‖h‖ ^ 4) by ring]
      _ = ENNReal.ofReal (8 ^ 8 * 7 ^ 7) *
            ∑' k : ℤ, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * α k h) *
              (ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) * (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ)) := by
          congr 1; rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), hX8 k]
  have hzero : volume ({0} : Set R3) = 0 := measure_singleton 0
  have hm_term : ∀ k : ℤ, Measurable (fun h : R3 => ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * α k h) *
      (ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) * (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ))) := fun k =>
    (((continuous_norm.measurable.pow_const _).mul
      (((measurable_const.mul continuous_norm.measurable).pow_const _).min
       ((measurable_const.mul continuous_norm.measurable).pow_const _))).ennreal_ofReal).mul measurable_const
  calc ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4)) ^ (2 : ℝ)
      ≤ ∫⁻ h : R3, ENNReal.ofReal (8 ^ 8 * 7 ^ 7) *
          ∑' k : ℤ, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * α k h) *
            (ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) * (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr hzero] with h hh
        exact hpt_h h (Set.mem_compl_singleton_iff.mp hh)
    _ = ENNReal.ofReal (8 ^ 8 * 7 ^ 7) *
          ∑' k : ℤ, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * α k h) *
            (ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) * (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ)) := by
        rw [lintegral_const_mul _ (Measurable.ennreal_tsum hm_term), lintegral_tsum fun k => (hm_term k).aemeasurable]
    _ = ENNReal.ofReal (8 ^ 8 * 7 ^ 7 * schurConst) *
          ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) *
            (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ) := by
        conv_rhs => rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 ^ 8 * 7 ^ 7), mul_assoc, ← ENNReal.tsum_mul_left]
        congr 1; refine tsum_congr fun k => ?_
        have hmk : Measurable (fun h : R3 => ENNReal.ofReal (‖h‖ ^ (-(3 : ℝ)) * α k h)) :=
          ((continuous_norm.measurable.pow_const _).mul
            (((measurable_const.mul continuous_norm.measurable).pow_const _).min
             ((measurable_const.mul continuous_norm.measurable).pow_const _))).ennreal_ofReal
        rw [lintegral_mul_const _ hmk, schur_kernel_scale_inv k]

set_option maxHeartbeats 1200000 in
lemma free_wave_B8_interpolation :
    ∀ E₀ > (0 : ℝ), ∃ C_u > (0 : ℝ), ∀ l > 0, ∀ t₀ ∈ Icc (-l) l, ∀ f₁ f₂ g₁ g₂ : SchwartzMap R3 ℂ,
      (∀ y, f₁ y - f₂ y = g₁ y + g₂ y) → energy (f₁ : R3 → ℂ) ≤ E₀ → energy (f₂ : R3 → ℂ) ≤ 2 * E₀ →
      ∫⁻ t in Icc (-l) l,
          ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            (∫⁻ y : R3, ENNReal.ofReal (‖Ufree (t - t₀) (fun z => g₁ z + g₂ z) (y + h) -
              Ufree (t - t₀) (fun z => g₁ z + g₂ z) y‖ ^ 4)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C_u * ((∫ t : ℝ, ∫ y : R3, ‖Ufree t (g₁ : R3 → ℂ) y‖ ^ 10) +
          (∫ t : ℝ, ∫ y : R3, ‖Ufree t (g₂ : R3 → ℂ) y‖ ^ 10)) ^ (2 / 5 : ℝ)) := by
  obtain ⟨C_str, hCstr_pos, h_str⟩ := homogeneous_strichartz (q := 20 / 3) (r := 5 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  intro E₀ hE₀
  set C_u : ℝ := (8 ^ 8 * 7 ^ 7 * schurConst + 1) * (2 ^ 8 * C_str ^ 4 * (324 * E₀) ^ 2)
  have hCu_pos : 0 < C_u := by
    dsimp only [C_u]
    have h1 : 0 < 8 ^ 8 * 7 ^ 7 * schurConst + 1 := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 ^ 8 * 7 ^ 7) schurConst_nonneg]
    positivity
  refine ⟨C_u, hCu_pos, fun l hl t₀ ht₀ f₁ f₂ g₁ g₂ hfg hE1 hE2 => ?_⟩
  let f : SchwartzMap R3 ℂ := g₁ + g₂
  have hf_eq : (fun z : R3 => g₁ z + g₂ z) = (f : R3 → ℂ) := rfl
  have hf_eq_sub : f = f₁ - f₂ := by
    ext y; exact (hfg y).symm
  set T : ℝ := 2 * l
  have hT_pos : 0 < T := by positivity
  have hshift_B8 :
      ∫⁻ t in Icc (-l) l,
          ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            (∫⁻ y : R3, ENNReal.ofReal (‖Ufree (t - t₀) (f : R3 → ℂ) (y + h) -
              Ufree (t - t₀) (f : R3 → ℂ) y‖ ^ 4)) ^ (2 : ℝ) ≤
      ∫⁻ s in Icc (-T) T,
          ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            (∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) -
              Ufree s (f : R3 → ℂ) y‖ ^ 4)) ^ (2 : ℝ) := by
    let B : ℝ → ℝ≥0∞ := fun s => ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
      (∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4)) ^ (2 : ℝ)
    change ∫⁻ t in Icc (-l) l, B (t - t₀) ≤ ∫⁻ s in Icc (-T) T, B s
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_sub_right_eq_self (fun t => (Icc (-l) l).indicator (fun r => B (r - t₀)) t) (-t₀)]
    refine lintegral_mono fun s => ?_
    simp only [sub_neg_eq_add]
    by_cases hs : s + t₀ ∈ Icc (-l) l
    · have hsT : s ∈ Icc (-T) T := ⟨by linarith [hs.1, ht₀.2], by linarith [hs.2, ht₀.1]⟩
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hsT, add_sub_cancel_right]
    · rw [Set.indicator_of_notMem hs]; exact zero_le
  have hkin_f : (4 * π ^ 2) * h1NormSq f ≤ 12 * E₀ := by
    have hdj_int : ∀ (w : SchwartzMap R3 ℂ) (j : Fin 3),
        Integrable (fun x : R3 => ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun w j =>
      ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)).memLp 2 volume).norm.integrable_sq
    have hsum_int : ∀ w : SchwartzMap R3 ℂ,
        Integrable (fun x : R3 => ∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun w =>
      integrable_finset_sum _ fun j _ => hdj_int w j
    have hkin_le : ∀ w : SchwartzMap R3 ℂ,
        ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) ≤ 2 * energy (w : R3 → ℂ) := fun w => by
      have h6_int : Integrable (fun x : R3 => (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6) volume :=
        (Energy3D.schwartz_integrable_pow w 6 (by norm_num)).const_mul (1 / 6)
      have hkin_int : Integrable (fun x : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume :=
        (hsum_int w).const_mul (1 / 2)
      unfold energy
      rw [integral_add hkin_int h6_int, integral_const_mul]
      linarith [integral_nonneg (μ := volume) (f := fun x : R3 => (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6) fun _ => by positivity]
    rw [← plancherel_kinetic_exact f, hf_eq_sub]
    have htri : ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x (single j 1)‖ ^ 2) ≤
        (2 * ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (f₁ : R3 → ℂ) x (single j 1)‖ ^ 2)) +
        (2 * ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (f₂ : R3 → ℂ) x (single j 1)‖ ^ 2)) := by
      calc ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x (single j 1)‖ ^ 2)
          ≤ ∫ x : R3, (2 * (∑ j : Fin 3, ‖fderiv ℝ (f₁ : R3 → ℂ) x (single j 1)‖ ^ 2) +
              2 * (∑ j : Fin 3, ‖fderiv ℝ (f₂ : R3 → ℂ) x (single j 1)‖ ^ 2)) := by
            refine integral_mono (hsum_int (f₁ - f₂)) (((hsum_int f₁).const_mul 2).add ((hsum_int f₂).const_mul 2)) fun x => ?_
            dsimp only [Pi.add_apply]
            rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            have hfd : fderiv ℝ ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x (single j 1) =
                fderiv ℝ (f₁ : R3 → ℂ) x (single j 1) - fderiv ℝ (f₂ : R3 → ℂ) x (single j 1) := by
              have h1 := ((f₁.differentiableAt (x := x)).hasFDerivAt.sub (f₂.differentiableAt (x := x)).hasFDerivAt).fderiv
              exact congrArg (fun L => L (single j 1)) h1
            rw [hfd]
            have h1 := norm_sub_le (fderiv ℝ (f₁ : R3 → ℂ) x (single j 1)) (fderiv ℝ (f₂ : R3 → ℂ) x (single j 1))
            nlinarith [sq_nonneg (‖fderiv ℝ (f₁ : R3 → ℂ) x (single j 1)‖ - ‖fderiv ℝ (f₂ : R3 → ℂ) x (single j 1)‖),
              norm_nonneg (fderiv ℝ (f₁ : R3 → ℂ) x (single j 1) - fderiv ℝ (f₂ : R3 → ℂ) x (single j 1))]
        _ = (2 * ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (f₁ : R3 → ℂ) x (single j 1)‖ ^ 2)) +
            (2 * ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (f₂ : R3 → ℂ) x (single j 1)‖ ^ 2)) := by
            rw [integral_add ((hsum_int f₁).const_mul 2) ((hsum_int f₂).const_mul 2),
              integral_const_mul, integral_const_mul]
    linarith [hkin_le f₁, hkin_le f₂]
  set I10 : ℝ := (∫ t : ℝ, ∫ y : R3, ‖Ufree t (g₁ : R3 → ℂ) y‖ ^ 10) +
    (∫ t : ℝ, ∫ y : R3, ‖Ufree t (g₂ : R3 → ℂ) y‖ ^ 10)
  have hI10_nn : 0 ≤ I10 := add_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
  have hL10_f : ∫⁻ s in Icc (-T) T, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) y‖ ^ 10) ≤
      ENNReal.ofReal (2 ^ 10 * I10) := by
    have hadd_U : ∀ s y, Ufree s (f : R3 → ℂ) y = Ufree s (g₁ : R3 → ℂ) y + Ufree s (g₂ : R3 → ℂ) y := fun s y => by
      unfold Ufree; rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
      have hi : ∀ d : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 => Real.fourierChar ⟪ξ, y⟫_ℝ •
          (schrodMult s ξ * 𝓕 (d : R3 → ℂ) ξ)) volume := fun d => by
        have hF : ∀ ξ, 𝓕 (d : R3 → ℂ) ξ = (𝓕 d : SchwartzMap R3 ℂ) ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe d) ξ).symm
        refine (𝓕 d).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
        · simp_rw [hF]
          exact (Real.continuous_fourierChar.comp ((innerSL ℝ).flip y).continuous).aestronglyMeasurable.smul
            ((continuous_schrodMult s).mul (𝓕 d).continuous).aestronglyMeasurable
        · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
            norm_mul, norm_schrodMult, one_mul, hF]
      rw [← integral_add (hi g₁) (hi g₂)]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have hFf : 𝓕 (f : R3 → ℂ) ξ = 𝓕 (g₁ : R3 → ℂ) ξ + 𝓕 (g₂ : R3 → ℂ) ξ := by
        have h1 : (𝓕 (g₁ + g₂ : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ) = 𝓕 g₁ + 𝓕 g₂ :=
          FourierTransform.fourier_add g₁ g₂
        rw [← congrFun (SchwartzMap.fourier_coe f) ξ, ← congrFun (SchwartzMap.fourier_coe g₁) ξ,
          ← congrFun (SchwartzMap.fourier_coe g₂) ξ]
        exact congrArg (fun φ : SchwartzMap R3 ℂ => φ ξ) h1
      dsimp only; rw [hFf, mul_add, smul_add]
    have hpt10 : ∀ s y, ‖Ufree s (f : R3 → ℂ) y‖ ^ 10 ≤
        2 ^ 10 * (‖Ufree s (g₁ : R3 → ℂ) y‖ ^ 10 + ‖Ufree s (g₂ : R3 → ℂ) y‖ ^ 10) := fun s y => by
      rw [hadd_U s y]
      have h1 : ‖Ufree s (g₁ : R3 → ℂ) y + Ufree s (g₂ : R3 → ℂ) y‖ ≤
          2 * max ‖Ufree s (g₁ : R3 → ℂ) y‖ ‖Ufree s (g₂ : R3 → ℂ) y‖ := by
        linarith [norm_add_le (Ufree s (g₁ : R3 → ℂ) y) (Ufree s (g₂ : R3 → ℂ) y),
          le_max_left ‖Ufree s (g₁ : R3 → ℂ) y‖ ‖Ufree s (g₂ : R3 → ℂ) y‖,
          le_max_right ‖Ufree s (g₁ : R3 → ℂ) y‖ ‖Ufree s (g₂ : R3 → ℂ) y‖]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 10
      rw [mul_pow] at h2
      have h3 : (max ‖Ufree s (g₁ : R3 → ℂ) y‖ ‖Ufree s (g₂ : R3 → ℂ) y‖) ^ 10 ≤
          ‖Ufree s (g₁ : R3 → ℂ) y‖ ^ 10 + ‖Ufree s (g₂ : R3 → ℂ) y‖ ^ 10 := by
        rcases le_total ‖Ufree s (g₁ : R3 → ℂ) y‖ ‖Ufree s (g₂ : R3 → ℂ) y‖ with hle | hle
        · rw [max_eq_right hle]; linarith [pow_nonneg (norm_nonneg (Ufree s (g₁ : R3 → ℂ) y)) 10]
        · rw [max_eq_left hle]; linarith [pow_nonneg (norm_nonneg (Ufree s (g₂ : R3 → ℂ) y)) 10]
      nlinarith
    have hfull : ∀ d : SchwartzMap R3 ℂ,
        ∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (d : R3 → ℂ) y‖ ^ 10) =
          ENNReal.ofReal (∫ s : ℝ, ∫ y : R3, ‖Ufree s (d : R3 → ℂ) y‖ ^ 10) := fun d => by
      rw [ofReal_integral_eq_lintegral_ofReal (Ufree_L10_time_integrable d)
        (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)]
      refine lintegral_congr fun s => ?_
      exact (ofReal_integral_eq_lintegral_ofReal (Ufree_L10_spatial_integrable d s)
        (Eventually.of_forall fun _ => by positivity)).symm
    calc ∫⁻ s in Icc (-T) T, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) y‖ ^ 10)
        ≤ ∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) y‖ ^ 10) :=
          setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (2 ^ 10) *
            (ENNReal.ofReal (‖Ufree s (g₁ : R3 → ℂ) y‖ ^ 10) + ENNReal.ofReal (‖Ufree s (g₂ : R3 → ℂ) y‖ ^ 10)) := by
          refine lintegral_mono fun s => lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt10 s y)
      _ = ENNReal.ofReal (2 ^ 10) *
            ((∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (g₁ : R3 → ℂ) y‖ ^ 10)) +
             (∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (g₂ : R3 → ℂ) y‖ ^ 10))) := by
          have hm : ∀ d : SchwartzMap R3 ℂ, Measurable (fun s : ℝ => ∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (d : R3 → ℂ) y‖ ^ 10)) := fun d =>
            (((Ufree_continuous_joint d).norm.pow 10).measurable.ennreal_ofReal).lintegral_prod_right'
          have hstep : ∀ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (2 ^ 10) *
                (ENNReal.ofReal (‖Ufree s (g₁ : R3 → ℂ) y‖ ^ 10) + ENNReal.ofReal (‖Ufree s (g₂ : R3 → ℂ) y‖ ^ 10)) =
              ENNReal.ofReal (2 ^ 10) *
                ((∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (g₁ : R3 → ℂ) y‖ ^ 10)) +
                 (∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (g₂ : R3 → ℂ) y‖ ^ 10))) := fun s => by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left (f := fun y : R3 => ENNReal.ofReal (‖Ufree s (g₁ : R3 → ℂ) y‖ ^ 10))
                ((((Ufree_continuous_joint g₁).comp (continuous_const.prodMk continuous_id)).norm.pow 10).measurable.ennreal_ofReal)]
          simp_rw [hstep]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm g₁)]
      _ = ENNReal.ofReal (2 ^ 10 * I10) := by
          rw [hfull g₁, hfull g₂, ← ENNReal.ofReal_add (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
            (integral_nonneg fun _ => integral_nonneg fun _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hFd : ∀ ξ, 𝓕 (f : R3 → ℂ) ξ = (𝓕 f : SchwartzMap R3 ℂ) ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  have hshell_int : ∀ k : ℤ,
      ∫⁻ s in Icc (-T) T, (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 ^ 8 * C_str ^ 4) * ENNReal.ofReal (I10 ^ (2 / 5 : ℝ)) *
          (∫⁻ ξ : R3, ENNReal.ofReal ((ψTilde k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) ^ (2 : ℝ) := fun k => by
    let F0 : R3 → ℂ := fun ξ => (ψTilde k ξ : ℂ) * 𝓕 (f : R3 → ℂ) ξ
    have hF0_1 : Integrable F0 volume := by
      refine (𝓕 f).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · dsimp only [F0]; simp_rw [hFd]
        exact ((Complex.continuous_ofReal.comp ((continuous_heatMult _).sub (continuous_heatMult _))).mul (𝓕 f).continuous).aestronglyMeasurable
      · dsimp only [F0]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψTilde_nonneg k ξ), hFd]
        exact mul_le_of_le_one_left (norm_nonneg _) (ψTilde_le_one k ξ)
    have hF0_2 : MemLp F0 2 volume := by
      refine ((𝓕 f).memLp 2 volume).norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · dsimp only [F0]; simp_rw [hFd]
        exact ((Complex.continuous_ofReal.comp ((continuous_heatMult _).sub (continuous_heatMult _))).mul (𝓕 f).continuous).aestronglyMeasurable
      · dsimp only [F0]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψTilde_nonneg k ξ), hFd]
        exact mul_le_of_le_one_left (norm_nonneg _) (ψTilde_le_one k ξ)
    let w0L2 : L2R3 := (Lp.fourierTransformₗᵢ R3 ℂ).symm (hF0_2.toLp F0)
    have hw0_norm : ENNReal.ofReal ‖w0L2‖ ^ (2 : ℝ) = ∫⁻ ξ : R3, ENNReal.ofReal ((ψTilde k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2) := by
      have hiso : ‖w0L2‖ = ‖hF0_2.toLp F0‖ := (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map _
      rw [hiso, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae hF0_2.coeFn_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      refine lintegral_congr fun ξ => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      dsimp only [F0]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hw_ae : ∀ s : ℝ, (schrodL2 s w0L2 : R3 → ℂ) =ᵐ[volume] wShell f k s := fun s => by
      let g : R3 → ℂ := fun ξ => schrodMult s ξ * F0 ξ
      have hg1 : Integrable g volume := by
        refine hF0_1.norm.mono' ((continuous_schrodMult s).aestronglyMeasurable.mul hF0_1.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul])
      have hg2 : MemLp g 2 volume := by
        refine hF0_2.norm.mono' ((continuous_schrodMult s).aestronglyMeasurable.mul hF0_2.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul])
      have hlp : schrodL2 s w0L2 = (Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) := by
        unfold schrodL2; dsimp only [w0L2]
        simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometryEquiv.apply_symm_apply]
        refine congrArg (Lp.fourierTransformₗᵢ R3 ℂ).symm ?_
        apply Lp.ext
        filter_upwards [schrodMultL2_coeFn s (hF0_2.toLp F0), hF0_2.coeFn_toLp, hg2.coeFn_toLp] with ξ h1 h2 h3
        change ((schrodMultL2 s) (hF0_2.toLp F0) : R3 → ℂ) ξ = _
        rw [h1, h2, h3]
      rw [hlp]
      have hfn : g = fun ξ => (ψTilde k ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ) := by
        ext ξ; dsimp only [g, F0]; ring
      filter_upwards [fourierInvL2_eq_ae_fourierInv hg1 hg2] with y hy
      rw [hy, hfn]; rfl
    have hsp : ∀ s : ℝ, (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ) ≤
        (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 10)) ^ (2 / 5 : ℝ) *
        (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ (5 / 2 : ℝ))) ^ (8 / 5 : ℝ) := fun s => by
      have hconj : Real.HolderConjugate (5 : ℝ) (5 / 4 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
      have hsplit : (fun y : R3 => ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) =
          fun y => ENNReal.ofReal (‖wShell f k s y‖ ^ 2) * ENNReal.ofReal (‖wShell f k s y‖ ^ 2) := by
        ext y; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      have hm2 : AEMeasurable (fun y : R3 => ENNReal.ofReal (‖wShell f k s y‖ ^ 2)) volume :=
        ((((continuous_wShell_joint f k).comp (continuous_const.prodMk continuous_id)).norm.pow 2).measurable.ennreal_ofReal).aemeasurable
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hm2 hm2
      simp only [Pi.mul_apply] at hhold
      rw [← hsplit] at hhold
      have h2 := ENNReal.rpow_le_rpow hhold (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 5 : ℝ) * 2 = 2 / 5 by norm_num, show 1 / (5 / 4 : ℝ) * 2 = 8 / 5 by norm_num] at h2
      refine h2.trans (le_of_eq ?_)
      congr 1
      · congr 1; refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (5 : ℝ) = 10 by norm_num, Real.rpow_ofNat]
      · congr 1; refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (5 / 4 : ℝ) = 5 / 2 by norm_num]
    have htime : ∫⁻ s in Icc (-T) T, (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ) ≤
        (∫⁻ s in Icc (-T) T, ∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 10)) ^ (2 / 5 : ℝ) *
        (∫⁻ s in Icc (-T) T, (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ (5 / 2 : ℝ))) ^ (8 / 3 : ℝ)) ^ (3 / 5 : ℝ) := by
      have hconj : Real.HolderConjugate (5 / 2 : ℝ) (5 / 3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
      have hm1 : AEMeasurable (fun s : ℝ => (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 10)) ^ (2 / 5 : ℝ))
          (volume.restrict (Icc (-T) T)) :=
        ((((((continuous_wShell_joint f k).norm.pow 10).measurable.ennreal_ofReal).lintegral_prod_right').pow_const _)).aemeasurable
      have hm2 : AEMeasurable (fun s : ℝ => (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ (5 / 2 : ℝ))) ^ (8 / 5 : ℝ))
          (volume.restrict (Icc (-T) T)) :=
        ((((((continuous_wShell_joint f k).norm.rpow_const fun _ => Or.inr (by norm_num)).measurable.ennreal_ofReal).lintegral_prod_right').pow_const _)).aemeasurable
      refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun s _ => hsp s)).trans ?_
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc (-T) T)) hconj hm1 hm2).trans (le_of_eq ?_)
      rw [show 1 / (5 / 2 : ℝ) = 2 / 5 by norm_num, show 1 / (5 / 3 : ℝ) = 3 / 5 by norm_num]
      congr 1
      · congr 1; refine lintegral_congr fun s => ?_
        rw [← ENNReal.rpow_mul, show (2 / 5 : ℝ) * (5 / 2) = 1 by norm_num, ENNReal.rpow_one]
      · congr 1; refine lintegral_congr fun s => ?_
        rw [← ENNReal.rpow_mul, show (8 / 5 : ℝ) * (5 / 3) = 8 / 3 by norm_num]
    have hfac1 : (∫⁻ s in Icc (-T) T, ∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 10)) ^ (2 / 5 : ℝ) ≤
        ENNReal.ofReal (2 ^ 8) * ENNReal.ofReal (I10 ^ (2 / 5 : ℝ)) := by
      have h1 : ∫⁻ s in Icc (-T) T, ∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 10) ≤ ENNReal.ofReal (2 ^ 20 * I10) := by
        refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun s _ => wShell_L10_le f k s)).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul' le_rfl hL10_f).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow (by positivity) hI10_nn, ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [show (2 : ℝ) ^ 20 = ((2 : ℝ) ^ 8) ^ (5 / 2 : ℝ) by
        rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
        ← Real.rpow_mul (by positivity), show (5 / 2 : ℝ) * (2 / 5) = 1 by norm_num, Real.rpow_one]
    have hfac2 : (∫⁻ s in Icc (-T) T, (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ (5 / 2 : ℝ))) ^ (8 / 3 : ℝ)) ^ (3 / 5 : ℝ) ≤
        ENNReal.ofReal (C_str ^ 4) * (∫⁻ ξ : R3, ENNReal.ofReal ((ψTilde k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) ^ (2 : ℝ) := by
      have hs := h_str T hT_pos w0L2
      have h4 := ENNReal.rpow_le_rpow hs (by norm_num : (0 : ℝ) ≤ 4)
      rw [← ENNReal.rpow_mul, show 1 / (20 / 3 : ℝ) * 4 = 3 / 5 by norm_num,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hCstr_pos.le (by norm_num), Real.rpow_ofNat,
        show (ENNReal.ofReal ‖w0L2‖) ^ (4 : ℝ) = ((ENNReal.ofReal ‖w0L2‖) ^ (2 : ℝ)) ^ (2 : ℝ) by
          rw [← ENNReal.rpow_mul]; norm_num, hw0_norm] at h4
      have heq_l : ∫⁻ s in Icc (-T) T, (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ (5 / 2 : ℝ))) ^ (8 / 3 : ℝ) =
          ∫⁻ s in Icc (-T) T, (L2LrNorm (5 / 2) (schrodL2 s w0L2)) ^ (20 / 3 : ℝ) := by
        refine setLIntegral_congr_fun measurableSet_Icc fun s _ => ?_
        rw [L2LrNorm_eq_of_ae_eq (hw_ae s), ← ENNReal.rpow_mul,
          show 1 / (5 / 2 : ℝ) * (20 / 3) = 8 / 3 by norm_num]
      rwa [heq_l]
    refine htime.trans ((mul_le_mul' hfac1 hfac2).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  have htsum_bound :
      ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) *
          (∫⁻ ξ : R3, ENNReal.ofReal ((ψTilde k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((324 * E₀) ^ 2) := by
    let a : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal ((4 : ℝ) ^ k) *
      ∫⁻ ξ : R3, ENNReal.ofReal ((ψTilde k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)
    have hsq : ∀ k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) *
        (∫⁻ ξ : R3, ENNReal.ofReal ((ψTilde k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) ^ (2 : ℝ) = a k ^ 2 := fun k => by
      dsimp only [a]
      rw [mul_pow, ← ENNReal.ofReal_pow (zpow_pos (by norm_num) k).le, ← zpow_natCast ((4 : ℝ) ^ k) 2,
        ← zpow_mul, show k * ((2 : ℕ) : ℤ) = 2 * k by push_cast; ring, ENNReal.rpow_two]
    simp_rw [hsq]
    refine (tsum_sq_le_sq_tsum a).trans ?_
    have hlin : ∑' k : ℤ, a k ≤ ENNReal.ofReal (324 * E₀) := by
      have hm_k : ∀ k : ℤ, Measurable (fun ξ : R3 => ENNReal.ofReal ((4 : ℝ) ^ k * (ψTilde k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) := fun k => by
        simp_rw [hFd]
        exact (((measurable_const.mul (((continuous_heatMult _).sub (continuous_heatMult _)).measurable.pow_const 2)).mul
          ((𝓕 f).continuous.norm.pow 2).measurable)).ennreal_ofReal
      have hrewrite : ∑' k : ℤ, a k =
          ∫⁻ ξ : R3, (∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ k * (ψTilde k ξ) ^ 2)) * ENNReal.ofReal (‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2) := by
        have hstep : ∀ k : ℤ, a k = ∫⁻ ξ : R3, ENNReal.ofReal ((4 : ℝ) ^ k * (ψTilde k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2) := fun k => by
          dsimp only [a]
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun ξ => ?_
          rw [← ENNReal.ofReal_mul (zpow_pos (by norm_num) k).le, mul_assoc]
        simp_rw [hstep]
        rw [← lintegral_tsum fun k => (hm_k k).aemeasurable]
        refine lintegral_congr fun ξ => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun k => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
      rw [hrewrite]
      have hzero : volume ({0} : Set R3) = 0 := measure_singleton 0
      calc ∫⁻ ξ : R3, (∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ k * (ψTilde k ξ) ^ 2)) * ENNReal.ofReal (‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)
          ≤ ∫⁻ ξ : R3, ENNReal.ofReal (27 * (4 * π ^ 2 * ‖ξ‖ ^ 2)) * ENNReal.ofReal (‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2) := by
            refine lintegral_mono_ae ?_
            filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ hξ
            exact mul_le_mul' (tsum_ψTilde_sq_le ξ (Set.mem_compl_singleton_iff.mp hξ)) le_rfl
        _ = ENNReal.ofReal (27 * (4 * π ^ 2 * h1NormSq f)) := by
            unfold h1NormSq
            rw [← integral_const_mul, ← integral_const_mul,
              ofReal_integral_eq_lintegral_ofReal (((freq_kin_integrable f).const_mul _).const_mul _)
                (Eventually.of_forall fun ξ => by positivity)]
            refine lintegral_congr fun ξ => ?_
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (324 * E₀) := ENNReal.ofReal_le_ofReal (by linarith [hkin_f])
    refine (pow_le_pow_left' hlin 2).trans (le_of_eq ?_)
    exact (ENNReal.ofReal_pow (by positivity) 2).symm
  rw [hf_eq]
  refine hshift_B8.trans ?_
  have hm_w : ∀ k : ℤ, Measurable (fun s : ℝ => ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) *
      (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ)) := fun k =>
    measurable_const.mul (((((continuous_wShell_joint f k).norm.pow 4).measurable.ennreal_ofReal).lintegral_prod_right').pow_const 2)
  calc ∫⁻ s in Icc (-T) T,
          ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            (∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) (y + h) - Ufree s (f : R3 → ℂ) y‖ ^ 4)) ^ (2 : ℝ)
      ≤ ∫⁻ s in Icc (-T) T, ENNReal.ofReal (8 ^ 8 * 7 ^ 7 * schurConst) *
          ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) *
            (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ) :=
        setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun s _ => B8s_le_sum_shells f s)
    _ = ENNReal.ofReal (8 ^ 8 * 7 ^ 7 * schurConst) *
          ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) *
            ∫⁻ s in Icc (-T) T, (∫⁻ y : R3, ENNReal.ofReal (‖wShell f k s y‖ ^ 4)) ^ (2 : ℝ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum fun k => (hm_w k).aemeasurable]
        congr 1; refine tsum_congr fun k => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (8 ^ 8 * 7 ^ 7 * schurConst) *
          ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) *
            (ENNReal.ofReal (2 ^ 8 * C_str ^ 4) * ENNReal.ofReal (I10 ^ (2 / 5 : ℝ)) *
              (∫⁻ ξ : R3, ENNReal.ofReal ((ψTilde k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) ^ (2 : ℝ)) :=
        mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl (hshell_int k))
    _ = ENNReal.ofReal (8 ^ 8 * 7 ^ 7 * schurConst) *
          (ENNReal.ofReal (2 ^ 8 * C_str ^ 4) * ENNReal.ofReal (I10 ^ (2 / 5 : ℝ)) *
            ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ (2 * k)) *
              (∫⁻ ξ : R3, ENNReal.ofReal ((ψTilde k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) ^ (2 : ℝ)) := by
        congr 1; rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => by ac_rfl
    _ ≤ ENNReal.ofReal (8 ^ 8 * 7 ^ 7 * schurConst) *
          (ENNReal.ofReal (2 ^ 8 * C_str ^ 4) * ENNReal.ofReal (I10 ^ (2 / 5 : ℝ)) *
            ENNReal.ofReal ((324 * E₀) ^ 2)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl htsum_bound)
    _ ≤ ENNReal.ofReal (C_u * I10 ^ (2 / 5 : ℝ)) := by
        have hsc : 0 ≤ schurConst := schurConst_nonneg
        rw [← mul_assoc, ← mul_assoc, mul_right_comm _ (ENNReal.ofReal (I10 ^ (2 / 5 : ℝ))),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : 8 ^ 8 * 7 ^ 7 * schurConst ≤ 8 ^ 8 * 7 ^ 7 * schurConst + 1 := by linarith
        have hm := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 ^ 8 * C_str ^ 4 * (324 * E₀) ^ 2)
        have hm2 := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hI10_nn (2 / 5 : ℝ))
        dsimp only [C_u]; linarith

end FreeWaveB8Core

end FreeWaveB8Proof

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1_H2_R1.H4 := by
  open MeasureTheory Set Filter Real FourierTransform NLSCritical Complex Function EuclideanSpace
    FreeWaveB8Proof in
  open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology in
  intro ⟨C_sob, hCsob, hsob_enn⟩
  have hsob_real : ∀ f : SchwartzMap R3 ℂ,
      ∫ x : R3, ‖f x‖ ^ 6 ≤ C_sob * (∑ j : Fin 3, ∫ x : R3, ‖Energy3D.pdc j f x‖ ^ 2) ^ 3 := fun f => by
    have h1 := hsob_enn f
    have hint6 : Integrable (fun y : R3 => ‖f y‖ ^ 6) volume := Energy3D.schwartz_integrable_pow f 6 (by norm_num)
    have hnn_sum : 0 ≤ ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (f : R3 → ℂ) y (single j (1 : ℝ))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hint6 (Eventually.of_forall fun _ => by positivity),
      ENNReal.ofReal_rpow_of_nonneg hnn_sum (by norm_num), Real.rpow_ofNat,
      ← ENNReal.ofReal_mul hCsob.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCsob.le (pow_nonneg hnn_sum 3))).mp h1
  haveI : Fact (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap R3 ℂ,
      ∫ x : R3, ‖f x‖ ^ 6 ≤ C * (∑ j : Fin 3, ∫ x : R3, ‖Energy3D.pdc j f x‖ ^ 2) ^ 3) :=
    ⟨⟨C_sob, hCsob, hsob_real⟩⟩
  refine ⟨?_, ?_⟩
  · exact free_wave_B8_interpolation
  · intro l hl s t₁ t₂ ht₁ ht₂
    exact (Energy3D.energy_conservation hl s ht₁).trans (Energy3D.energy_conservation hl s ht₂).symm
