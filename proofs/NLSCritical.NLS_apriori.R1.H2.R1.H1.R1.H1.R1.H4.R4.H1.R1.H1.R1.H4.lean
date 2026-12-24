import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H1_R1_H1_R1
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace NLSCriticalSubcritR4H1H1H4
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable def e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)
noncomputable def pd (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (e3 j)
noncomputable def pdc (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)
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

lemma ibp_coord_once_3d {g h : R3 → ℂ} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (j : Fin 3)
  (h_gdh : Integrable (fun x : R3 => g x * fderiv ℝ h x (e3 j)) volume)
  (h_dgh : Integrable (fun x : R3 => fderiv ℝ g x (e3 j) * h x) volume)
  (h_gh : Integrable (fun x : R3 => g x * h x) volume) :
  ∫ x : R3, g x * fderiv ℝ h x (e3 j) = - ∫ x : R3, fderiv ℝ g x (e3 j) * h x := by
 set v : R3 := e3 j
 let e_j : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
   (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
 have he_mp : MeasurePreserving e_j (volume : Measure R3) ((volume : Measure ℝ).prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
   (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
 have hrewrite : ∀ (F : R3 → ℂ), Integrable F volume →
   ∫ x : R3, F x = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, F (e_j.symm (t, y)) := fun F hF => by
  rw [← he_mp.symm.integral_comp e_j.symm.measurableEmbedding F]
  have hF' : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e_j.symm p)) (volume.prod volume) :=
   (he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF
  rw [integral_prod_symm _ hF']
 have hslice : ∀ (y : Fin 2 → ℝ) (t : ℝ), e_j.symm (t, y) = e_j.symm (0, y) + t • v := fun y t => by
  ext i
  dsimp only [e_j, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
   MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
   MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [v, e3]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; simp [v, e3, Fin.succAbove_ne]
 have hder_line : ∀ (F : R3 → ℂ), ContDiff ℝ 1 F → ∀ (y : Fin 2 → ℝ) (t : ℝ),
   HasDerivAt (fun s : ℝ => F (e_j.symm (s, y))) (fderiv ℝ F (e_j.symm (t, y)) v) t := fun F hF y t => by
  have h1 : (fun s : ℝ => F (e_j.symm (s, y))) = fun s => F (e_j.symm (0, y) + s • v) := funext fun s => by rw [hslice]
  rw [h1]
  have hline : HasDerivAt (fun s : ℝ => e_j.symm (0, y) + s • v) v t := by
   simpa using (hasDerivAt_id t).smul_const v |>.const_add (e_j.symm (0, y))
  have hfd : HasFDerivAt F (fderiv ℝ F (e_j.symm (t, y))) (e_j.symm (0, y) + t • v) := by
   rw [← hslice]; exact (hF.differentiable one_ne_zero (e_j.symm (t, y))).hasFDerivAt
  exact hfd.comp_hasDerivAt t hline
 have h1_ae : ∀ᵐ y : Fin 2 → ℝ, Integrable (fun t : ℝ => g (e_j.symm (t, y)) * fderiv ℝ h (e_j.symm (t, y)) v) volume :=
  ((he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr h_gdh).prod_left_ae
 have h2_ae : ∀ᵐ y : Fin 2 → ℝ, Integrable (fun t : ℝ => fderiv ℝ g (e_j.symm (t, y)) v * h (e_j.symm (t, y))) volume :=
  ((he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr h_dgh).prod_left_ae
 have h3_ae : ∀ᵐ y : Fin 2 → ℝ, Integrable (fun t : ℝ => g (e_j.symm (t, y)) * h (e_j.symm (t, y))) volume :=
  ((he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr h_gh).prod_left_ae
 rw [hrewrite _ h_gdh, hrewrite _ h_dgh, ← integral_neg]
 refine integral_congr_ae ?_
 filter_upwards [h1_ae, h2_ae, h3_ae] with y hy1 hy2 hy3
 exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
  (fun t _ => hder_line g hg y t) (fun t _ => hder_line h hh y t) hy1 hy2 hy3

-- ==========================================================================
-- Part 2: Mass Conservation for LocalSchwartzSolution
-- ==========================================================================

noncomputable def schwartzD1 (j : Fin 3) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
 SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)

lemma schwartzD1_apply (j : Fin 3) (f : SchwartzMap R3 ℂ) (x : R3) :
  (schwartzD1 j f : R3 → ℂ) x = fderiv ℝ (f : R3 → ℂ) x (e3 j) := rfl

noncomputable def schwartzLap (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
 ∑ j : Fin 3, schwartzD1 j (schwartzD1 j f)

lemma schwartzLap_eval (f : SchwartzMap R3 ℂ) (x : R3) :
  (schwartzLap f : R3 → ℂ) x = ∑ j : Fin 3, (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x := by
 unfold schwartzLap; rw [Fin.sum_univ_three, Fin.sum_univ_three]; rfl

lemma schwartzLap_apply (f : SchwartzMap R3 ℂ) (x : R3) :
  (schwartzLap f : R3 → ℂ) x = Δ (f : R3 → ℂ) x := by
 rw [laplacian_eq_sum_pdc (f.smooth 2) x, schwartzLap_eval]
 rfl

lemma memLp_conj_two {g : R3 → ℂ} (hg : MemLp g 2 volume) :
  MemLp (fun x : R3 => starRingEnd ℂ (g x)) 2 volume :=
 hg.norm.mono' (Complex.conjCLE.continuous.comp_aestronglyMeasurable hg.1)
  (Eventually.of_forall fun x => by rw [Complex.norm_conj])

lemma toLp_fourier_eq_self (g : SchwartzMap R3 ℂ) :
  Lp.fourierTransformₗᵢ R3 ℂ (g.toLp 2 volume) = (FourierTransform.fourier g).toLp 2 volume := by
 have h1 := SchwartzMap.toLp_fourierInv_eq (FourierTransform.fourier g)
 rw [FourierPair.fourierInv_fourier_eq g] at h1
 have h2 : Lp.fourierTransformₗᵢ R3 ℂ (g.toLp 2 volume) =
   Lp.fourierTransformₗᵢ R3 ℂ ((Lp.fourierTransformₗᵢ R3 ℂ).symm ((FourierTransform.fourier g).toLp 2 volume)) :=
  congrArg (Lp.fourierTransformₗᵢ R3 ℂ) h1.symm
 rwa [LinearIsometryEquiv.apply_symm_apply] at h2

lemma hasTemperateGrowth_norm_pow4 (f : SchwartzMap R3 ℂ) :
  Function.HasTemperateGrowth (fun x : R3 => ((‖f x‖ ^ 4 : ℝ) : ℂ)) := by
 have hf : Function.HasTemperateGrowth (f : R3 → ℂ) := f.hasTemperateGrowth
 have hfc : Function.HasTemperateGrowth (fun x : R3 => starRingEnd ℂ (f x)) :=
  Complex.conjCLE.hasTemperateGrowth.comp hf
 have hsq : Function.HasTemperateGrowth (fun x : R3 => (f x) * starRingEnd ℂ (f x)) := hf.mul hfc
 have h4 : Function.HasTemperateGrowth (fun x : R3 => ((f x) * starRingEnd ℂ (f x)) * ((f x) * starRingEnd ℂ (f x))) := hsq.mul hsq
 have heq : (fun x : R3 => ((f x) * starRingEnd ℂ (f x)) * ((f x) * starRingEnd ℂ (f x))) =
   fun x : R3 => ((‖f x‖ ^ 4 : ℝ) : ℂ) := by
  ext x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
 rwa [heq] at h4

noncomputable def schwartzQuintic (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
 SchwartzMap.smulLeftCLM ℂ (fun x : R3 => ((‖f x‖ ^ 4 : ℝ) : ℂ)) f

lemma schwartzQuintic_apply (f : SchwartzMap R3 ℂ) (x : R3) :
  (schwartzQuintic f : R3 → ℂ) x = ((‖f x‖ ^ 4 : ℝ) : ℂ) * f x := by
 unfold schwartzQuintic
 rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_norm_pow4 f) f x, smul_eq_mul]

lemma elliptic_positivity_schwartz (f : SchwartzMap R3 ℂ) :
  0 ≤ (∫ x : R3, ((‖(f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (f : R3 → ℂ) x * starRingEnd ℂ (-Δ (f : R3 → ℂ) x)).re := by
 have hlap : ∀ x : R3, -Δ (f : R3 → ℂ) x = -∑ j : Fin 3, (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x := fun x => by
  rw [← schwartzLap_apply f x, schwartzLap_eval]
 have hterm : ∀ j : Fin 3,
   0 ≤ (∫ x : R3, ((‖(f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (f : R3 → ℂ) x *
     starRingEnd ℂ (-(schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x)).re := fun j => by
  let g : R3 → ℂ := (schwartzQuintic f : R3 → ℂ)
  let h : R3 → ℂ := fun x => starRingEnd ℂ ((schwartzD1 j f : R3 → ℂ) x)
  have hg_cd : ContDiff ℝ 1 g := (schwartzQuintic f).smooth 1
  have hh_cd : ContDiff ℝ 1 h := Complex.conjCLE.contDiff.comp ((schwartzD1 j f).smooth 1)
  have hdh_eq : ∀ x : R3, fderiv ℝ h x (e3 j) = starRingEnd ℂ ((schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x) := fun x => by
   have hd := Complex.conjCLE.hasFDerivAt.comp x (((schwartzD1 j f).smooth 1).differentiable one_ne_zero x).hasFDerivAt
   change fderiv ℝ (Complex.conjCLE ∘ (schwartzD1 j f : R3 → ℂ)) x (e3 j) = _
   rw [hd.fderiv]; rfl
  have h_gdh : Integrable (fun x : R3 => g x * fderiv ℝ h x (e3 j)) volume := by
   simp_rw [hdh_eq]
   have h1 : MemLp (fun x : R3 => g x) 2 volume := (schwartzQuintic f).memLp 2 volume
   have h2 : MemLp (fun x : R3 => starRingEnd ℂ ((schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x)) 2 volume :=
    memLp_conj_two ((schwartzD1 j (schwartzD1 j f)).memLp 2 volume)
   exact h1.integrable_mul h2
  have h_dgh : Integrable (fun x : R3 => fderiv ℝ g x (e3 j) * h x) volume := by
   have h1 : MemLp (fun x : R3 => fderiv ℝ g x (e3 j)) 2 volume := (schwartzD1 j (schwartzQuintic f)).memLp 2 volume
   have h2 : MemLp h 2 volume := memLp_conj_two ((schwartzD1 j f).memLp 2 volume)
   exact h1.integrable_mul h2
  have h_gh : Integrable (fun x : R3 => g x * h x) volume :=
   ((schwartzQuintic f).memLp 2 volume).integrable_mul (memLp_conj_two ((schwartzD1 j f).memLp 2 volume))
  have hibp := ibp_coord_once_3d hg_cd hh_cd j h_gdh h_dgh h_gh
  have hlhs_eq : (fun x : R3 => ((‖(f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (f : R3 → ℂ) x *
      starRingEnd ℂ (-(schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x)) =
    fun x => -(g x * fderiv ℝ h x (e3 j)) := by
   ext x; rw [hdh_eq x, map_neg, mul_neg]; dsimp only [g]; rw [schwartzQuintic_apply]
  rw [hlhs_eq, integral_neg, hibp, neg_neg]
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h_dgh]
  refine integral_nonneg fun x => ?_
  change (fderiv ℝ g x (e3 j) * h x).re ≥ 0
  have hdg_x : fderiv ℝ g x (e3 j) =
    (((4 * ‖(f : R3 → ℂ) x‖ ^ 2 * (starRingEnd ℂ (f x) * fderiv ℝ (f : R3 → ℂ) x (e3 j)).re : ℝ) : ℂ)) * f x +
    ((‖(f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * fderiv ℝ (f : R3 → ℂ) x (e3 j) := by
   have hline : HasDerivAt (fun r : ℝ => x + r • e3 j) (e3 j) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e3 j) |>.const_add x
   have hdg_der : HasDerivAt (fun r : ℝ => g (x + r • e3 j)) (fderiv ℝ g x (e3 j)) 0 := by
    have hfd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e3 j) := by simpa only [zero_smul, add_zero] using (hg_cd.differentiable one_ne_zero x).hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hline
   have hdf_der : HasDerivAt (fun r : ℝ => (f : R3 → ℂ) (x + r • e3 j)) (fderiv ℝ (f : R3 → ℂ) x (e3 j)) 0 := by
    have hfd : HasFDerivAt (f : R3 → ℂ) (fderiv ℝ (f : R3 → ℂ) x) (x + (0 : ℝ) • e3 j) := by simpa only [zero_smul, add_zero] using ((f.smooth 1).differentiable one_ne_zero x).hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hline
   have hnsq_der : HasDerivAt (fun r : ℝ => ‖(f : R3 → ℂ) (x + r • e3 j)‖ ^ 2)
     (2 * (starRingEnd ℂ (f x) * fderiv ℝ (f : R3 → ℂ) x (e3 j)).re) 0 := by
    have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdf_der).pow 2
    have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdf_der).pow 2
    have hfun : (fun r : ℝ => ‖(f : R3 → ℂ) (x + r • e3 j)‖ ^ 2) =
      fun r => ((f : R3 → ℂ) (x + r • e3 j)).re ^ 2 + ((f : R3 → ℂ) (x + r • e3 j)).im ^ 2 := by
     ext r; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hfun]; refine (hre.add him).congr_deriv ?_
    simp only [Function.comp_apply, zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, Complex.reCLM_apply,
     Complex.imCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
   have hn4_der : HasDerivAt (fun r : ℝ => ((‖(f : R3 → ℂ) (x + r • e3 j)‖ ^ 4 : ℝ) : ℂ))
     (((4 * ‖(f : R3 → ℂ) x‖ ^ 2 * (starRingEnd ℂ (f x) * fderiv ℝ (f : R3 → ℂ) x (e3 j)).re : ℝ) : ℂ)) 0 := by
    have hsq := hnsq_der.pow 2
    have hfun : (fun r : ℝ => ‖(f : R3 → ℂ) (x + r • e3 j)‖ ^ 4) = fun r => (‖(f : R3 → ℂ) (x + r • e3 j)‖ ^ 2) ^ 2 := by
     ext r; ring
    have hreal : HasDerivAt (fun r : ℝ => ‖(f : R3 → ℂ) (x + r • e3 j)‖ ^ 4)
      (4 * ‖(f : R3 → ℂ) x‖ ^ 2 * (starRingEnd ℂ (f x) * fderiv ℝ (f : R3 → ℂ) x (e3 j)).re) 0 := by
     rw [hfun]; refine hsq.congr_deriv ?_; simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hreal
   have hprod := hn4_der.mul hdf_der
   have hgeq : (fun r : ℝ => g (x + r • e3 j)) = fun r => ((‖(f : R3 → ℂ) (x + r • e3 j)‖ ^ 4 : ℝ) : ℂ) * f (x + r • e3 j) := by
    ext r; dsimp only [g]; rw [schwartzQuintic_apply]
   rw [hgeq] at hdg_der
   have heq := hdg_der.unique hprod
   simpa only [zero_smul, add_zero] using heq
  rw [hdg_x]
  dsimp only [h, schwartzD1_apply]
  set u := (f : R3 → ℂ) x
  set du := fderiv ℝ (f : R3 → ℂ) x (e3 j)
  have h1 : ((4 * ‖u‖ ^ 2 * (starRingEnd ℂ u * du).re : ℝ) : ℂ) * u * starRingEnd ℂ du =
    ((4 * ‖u‖ ^ 2 * (starRingEnd ℂ u * du).re : ℝ) : ℂ) * (u * starRingEnd ℂ du) := by ring
  have h2 : (u * starRingEnd ℂ du).re = (starRingEnd ℂ u * du).re := by
   simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have h3 : du * starRingEnd ℂ du = ((‖du‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : ((‖u‖ ^ 4 : ℝ) : ℂ) * du * starRingEnd ℂ du = ((‖u‖ ^ 4 * ‖du‖ ^ 2 : ℝ) : ℂ) := by rw [mul_assoc, h3]; push_cast; ring
  rw [add_mul, Complex.add_re, h1, Complex.re_ofReal_mul, h2, h4, Complex.ofReal_re]
  have hsq1 : 0 ≤ 4 * ‖u‖ ^ 2 * ((starRingEnd ℂ u * du).re * (starRingEnd ℂ u * du).re) := mul_nonneg (by positivity) (mul_self_nonneg _)
  have hsq2 : 0 ≤ ‖u‖ ^ 4 * ‖du‖ ^ 2 := by positivity
  linarith
 have hsum_int : ∀ j : Fin 3, Integrable (fun x : R3 => ((‖(f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (f : R3 → ℂ) x *
   starRingEnd ℂ (-(schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x)) volume := fun j => by
  have h1 : MemLp (fun x : R3 => ((‖(f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (f : R3 → ℂ) x) 2 volume := by
   have heq : (fun x : R3 => ((‖(f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (f : R3 → ℂ) x) = (schwartzQuintic f : R3 → ℂ) := funext fun x => (schwartzQuintic_apply f x).symm
   rw [heq]; exact (schwartzQuintic f).memLp 2 volume
  have h2 : MemLp (fun x : R3 => starRingEnd ℂ (-(schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x)) 2 volume :=
   memLp_conj_two (((schwartzD1 j (schwartzD1 j f)).memLp 2 volume).neg)
  exact h1.integrable_mul h2
 have hexp : (fun x : R3 => ((‖(f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (f : R3 → ℂ) x * starRingEnd ℂ (-Δ (f : R3 → ℂ) x)) =
   fun x => ∑ j : Fin 3, ((‖(f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (f : R3 → ℂ) x * starRingEnd ℂ (-(schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x) := by
  ext x; rw [hlap x, ← Finset.sum_neg_distrib, map_sum, Finset.mul_sum]
 rw [hexp, integral_finset_sum Finset.univ (fun j _ => hsum_int j), Complex.re_sum]
 exact Finset.sum_nonneg fun j _ => hterm j

lemma elliptic_laplacian_le_dt {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
  {t : ℝ} (ht : t ∈ Icc (-l) l) :
  ENNReal.ofReal (∫ x : R3, ‖Δ (s.u t) x‖ ^ 2) ≤
    ∫⁻ x : R3, ENNReal.ofReal (‖deriv (fun r => s.u r x) t‖ ^ 2) := by
 obtain ⟨f, hf⟩ := s.schwartz t ht
 by_cases htop : ∫⁻ x : R3, ENNReal.ofReal (‖deriv (fun r => s.u r x) t‖ ^ 2) = ⊤
 · rw [htop]; exact le_top
 have hlap_int : Integrable (fun x : R3 => ‖Δ (s.u t) x‖ ^ 2) volume := by
  have heq : (fun x : R3 => ‖Δ (s.u t) x‖ ^ 2) = fun x => ‖(schwartzLap f : R3 → ℂ) x‖ ^ 2 := by
   ext x; rw [hf, schwartzLap_apply]
  rw [heq]; exact ((schwartzLap f).memLp 2 volume).norm.integrable_sq
 have hdt_eq : ∀ x : R3, Complex.I * deriv (fun r => s.u r x) t = -Δ (s.u t) x + ((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x := fun x => by
  have hsol := s.solution t ht x; push_cast; linear_combination hsol
 have hdt_m2 : MemLp (fun x : R3 => deriv (fun r => s.u r x) t) 2 volume := by
  have hcont : Continuous (fun x : R3 => deriv (fun r => s.u r x) t) := by
   have heq : (fun x : R3 => deriv (fun r => s.u r x) t) =
     fun x => Complex.I * (schwartzLap f : R3 → ℂ) x - Complex.I * (schwartzQuintic f : R3 → ℂ) x := by
    ext x; rw [schwartzLap_apply, schwartzQuintic_apply, ← hf]
    have hmul := congrArg (fun z => (-Complex.I) * z) (hdt_eq x)
    have hi : (-Complex.I) * Complex.I = 1 := by simp
    linear_combination hmul - deriv (fun r => s.u r x) t * hi
   rw [heq]; exact (continuous_const.mul (schwartzLap f).continuous).sub (continuous_const.mul (schwartzQuintic f).continuous)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hcongr : ∫⁻ x : R3, ‖deriv (fun r => s.u r x) t‖ₑ ^ (2 : ℝ) = ∫⁻ x : R3, ENNReal.ofReal (‖deriv (fun r => s.u r x) t‖ ^ 2) := by
   refine lintegral_congr fun x => ?_
   rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  rw [hcongr]; exact htop
 have hdt_int : Integrable (fun x : R3 => ‖deriv (fun r => s.u r x) t‖ ^ 2) volume := hdt_m2.norm.integrable_sq
 rw [← ofReal_integral_eq_lintegral_ofReal hdt_int (Eventually.of_forall fun _ => sq_nonneg _)]
 refine ENNReal.ofReal_le_ofReal ?_
 have hpos : 0 ≤ (∫ x : R3, ((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x * starRingEnd ℂ (-Δ (s.u t) x)).re := by
  rw [hf]; exact elliptic_positivity_schwartz f
 have h1_int : Integrable (fun x : R3 => (-Δ (s.u t) x) * starRingEnd ℂ (-Δ (s.u t) x)) volume := by
  have heq : (fun x : R3 => (-Δ (s.u t) x) * starRingEnd ℂ (-Δ (s.u t) x)) = fun x => ((‖Δ (s.u t) x‖ ^ 2 : ℝ) : ℂ) := by
   ext x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_neg]
  rw [heq]; exact Complex.ofRealCLM.integrable_comp hlap_int
 have h2_int : Integrable (fun x : R3 => ((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x * starRingEnd ℂ (-Δ (s.u t) x)) volume := by
  rw [hf]
  have ha : MemLp (fun x : R3 => ((‖(f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (f : R3 → ℂ) x) 2 volume := by
   have heq : (fun x : R3 => ((‖(f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (f : R3 → ℂ) x) = (schwartzQuintic f : R3 → ℂ) := funext fun x => (schwartzQuintic_apply f x).symm
   rw [heq]; exact (schwartzQuintic f).memLp 2 volume
  have hb : MemLp (fun x : R3 => starRingEnd ℂ (-Δ (f : R3 → ℂ) x)) 2 volume := by
   have heq : (fun x : R3 => starRingEnd ℂ (-Δ (f : R3 → ℂ) x)) = fun x => starRingEnd ℂ (-(schwartzLap f : R3 → ℂ) x) := by
    ext x; rw [schwartzLap_apply]
   rw [heq]; exact memLp_conj_two ((schwartzLap f).memLp 2 volume).neg
  exact ha.integrable_mul hb
 have hlap_le_re : ∫ x : R3, ‖Δ (s.u t) x‖ ^ 2 ≤
   (∫ x : R3, (Complex.I * deriv (fun r => s.u r x) t) * starRingEnd ℂ (-Δ (s.u t) x)).re := by
  have hfun : (fun x : R3 => (Complex.I * deriv (fun r => s.u r x) t) * starRingEnd ℂ (-Δ (s.u t) x)) =
    fun x => (-Δ (s.u t) x) * starRingEnd ℂ (-Δ (s.u t) x) + ((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x * starRingEnd ℂ (-Δ (s.u t) x) := by
   ext x; rw [hdt_eq x, add_mul]
  rw [hfun, integral_add h1_int h2_int, Complex.add_re]
  have h1_re : (∫ x : R3, (-Δ (s.u t) x) * starRingEnd ℂ (-Δ (s.u t) x)).re = ∫ x : R3, ‖Δ (s.u t) x‖ ^ 2 := by
   have heq : (fun x : R3 => (-Δ (s.u t) x) * starRingEnd ℂ (-Δ (s.u t) x)) = fun x => ((‖Δ (s.u t) x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_neg]
   have hint_c : Integrable (fun x : R3 => ((‖Δ (s.u t) x‖ ^ 2 : ℝ) : ℂ)) volume := Complex.ofRealCLM.integrable_comp hlap_int
   rw [heq, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
   simp only [Complex.reCLM_apply, Complex.ofReal_re]
  linarith
 have hre_le_cs : (∫ x : R3, (Complex.I * deriv (fun r => s.u r x) t) * starRingEnd ℂ (-Δ (s.u t) x)).re ≤
   Real.sqrt (∫ x : R3, ‖deriv (fun r => s.u r x) t‖ ^ 2) * Real.sqrt (∫ x : R3, ‖Δ (s.u t) x‖ ^ 2) := by
  have hlap_m2 : MemLp (fun x : R3 => ‖Δ (s.u t) x‖) 2 volume := by
   have heq : (fun x : R3 => ‖Δ (s.u t) x‖) = fun x => ‖(schwartzLap f : R3 → ℂ) x‖ := by ext x; rw [hf, schwartzLap_apply]
   rw [heq]; exact ((schwartzLap f).memLp 2 volume).norm
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (by constructor <;> norm_num)
   (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_nonneg _) (by rw [ENNReal.ofReal_ofNat]; exact hdt_m2.norm) (by rw [ENNReal.ofReal_ofNat]; exact hlap_m2)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  calc (∫ x : R3, (Complex.I * deriv (fun r => s.u r x) t) * starRingEnd ℂ (-Δ (s.u t) x)).re
    ≤ ‖∫ x : R3, (Complex.I * deriv (fun r => s.u r x) t) * starRingEnd ℂ (-Δ (s.u t) x)‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
   _ ≤ ∫ x : R3, ‖(Complex.I * deriv (fun r => s.u r x) t) * starRingEnd ℂ (-Δ (s.u t) x)‖ := norm_integral_le_integral_norm _
   _ = ∫ x : R3, ‖deriv (fun r => s.u r x) t‖ * ‖Δ (s.u t) x‖ := by
     refine integral_congr_ae (Eventually.of_forall fun x => ?_)
     dsimp only; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_conj, norm_neg]
   _ ≤ Real.sqrt (∫ x : R3, ‖deriv (fun r => s.u r x) t‖ ^ 2) * Real.sqrt (∫ x : R3, ‖Δ (s.u t) x‖ ^ 2) := hcs
 set L : ℝ := ∫ x : R3, ‖Δ (s.u t) x‖ ^ 2
 set D : ℝ := ∫ x : R3, ‖deriv (fun r => s.u r x) t‖ ^ 2
 have hL_nn : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
 have hD_nn : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
 have hsq : L ≤ Real.sqrt D * Real.sqrt L := hlap_le_re.trans hre_le_cs
 rcases eq_or_lt_of_le hL_nn with h0 | hpos
 · rw [← h0]; exact hD_nn
 · have hrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hpos
   have hle_rt : Real.sqrt L ≤ Real.sqrt D := by
    have hmul : Real.sqrt L * Real.sqrt L ≤ Real.sqrt D * Real.sqrt L := by rwa [Real.mul_self_sqrt hL_nn]
    exact le_of_mul_le_mul_right hmul hrt_pos
   rw [← Real.sq_sqrt hL_nn, ← Real.sq_sqrt hD_nn]
   exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_rt 2

lemma grad_sq_le_lap_mul_L2 (f : SchwartzMap R3 ℂ) :
  ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 ≤
    Real.sqrt (∫ x : R3, ‖Δ (f : R3 → ℂ) x‖ ^ 2) * Real.sqrt (∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2) := by
 have hterm : ∀ j : Fin 3,
   ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 =
    -(∫ x : R3, starRingEnd ℂ (f x) * (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x).re := fun j => by
  let g : R3 → ℂ := fun x => starRingEnd ℂ (f x)
  let h : R3 → ℂ := (schwartzD1 j f : R3 → ℂ)
  have hg_cd : ContDiff ℝ 1 g := Complex.conjCLE.contDiff.comp (f.smooth 1)
  have hh_cd : ContDiff ℝ 1 h := (schwartzD1 j f).smooth 1
  have hdg : ∀ x : R3, fderiv ℝ g x (e3 j) = starRingEnd ℂ (h x) := fun x => by
   have hd := Complex.conjCLE.hasFDerivAt.comp x ((f.smooth 1).differentiable one_ne_zero x).hasFDerivAt
   change fderiv ℝ (Complex.conjCLE ∘ (f : R3 → ℂ)) x (e3 j) = _
   rw [hd.fderiv]; rfl
  have h1 : Integrable (fun x : R3 => g x * fderiv ℝ h x (e3 j)) volume :=
   (memLp_conj_two (f.memLp 2 volume)).integrable_mul ((schwartzD1 j (schwartzD1 j f)).memLp 2 volume)
  have h2 : Integrable (fun x : R3 => fderiv ℝ g x (e3 j) * h x) volume := by
   simp_rw [hdg]
   exact (memLp_conj_two ((schwartzD1 j f).memLp 2 volume)).integrable_mul ((schwartzD1 j f).memLp 2 volume)
  have h3 : Integrable (fun x : R3 => g x * h x) volume :=
   (memLp_conj_two (f.memLp 2 volume)).integrable_mul ((schwartzD1 j f).memLp 2 volume)
  have hibp := ibp_coord_once_3d hg_cd hh_cd j h1 h2 h3
  have hre : (∫ x : R3, fderiv ℝ g x (e3 j) * h x).re = ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 := by
   have heq : (fun x : R3 => fderiv ℝ g x (e3 j) * h x) = fun x => ((‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 : ℝ) : ℂ) := by
    ext x; rw [hdg x, Complex.conj_mul']; push_cast; rfl
   have hint_c : Integrable (fun x : R3 => ((‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 : ℝ) : ℂ)) volume := Complex.ofRealCLM.integrable_comp (((schwartzD1 j f).memLp 2 volume).norm.integrable_sq)
   rw [heq, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
   simp only [Complex.reCLM_apply, Complex.ofReal_re]
  have hre2 := congrArg Complex.re hibp
  rw [Complex.neg_re, hre] at hre2
  change (∫ x : R3, starRingEnd ℂ (f x) * (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x).re = -∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 at hre2; linarith
 simp_rw [hterm]
 rw [Finset.sum_neg_distrib, ← Complex.re_sum]
 have hint : ∀ j : Fin 3, Integrable (fun x : R3 => starRingEnd ℂ (f x) * (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x) volume := fun j =>
  (memLp_conj_two (f.memLp 2 volume)).integrable_mul ((schwartzD1 j (schwartzD1 j f)).memLp 2 volume)
 rw [← integral_finset_sum Finset.univ (fun j _ => hint j)]
 have hsum_eq : (fun x : R3 => ∑ j : Fin 3, starRingEnd ℂ (f x) * (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x) =
   fun x => starRingEnd ℂ (f x) * Δ (f : R3 → ℂ) x := by
  ext x; rw [← Finset.mul_sum, ← schwartzLap_apply f x, schwartzLap_eval]
 rw [hsum_eq]
 have hlap_m2 : MemLp (fun x : R3 => ‖Δ (f : R3 → ℂ) x‖) 2 volume := by
  have heq : (fun x : R3 => ‖Δ (f : R3 → ℂ) x‖) = fun x => ‖(schwartzLap f : R3 → ℂ) x‖ := by ext x; rw [schwartzLap_apply]
  rw [heq]; exact ((schwartzLap f).memLp 2 volume).norm
 have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (by constructor <;> norm_num)
  (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_nonneg _) (by rw [ENNReal.ofReal_ofNat]; exact hlap_m2) (by rw [ENNReal.ofReal_ofNat]; exact (f.memLp 2 volume).norm)
 calc -(∫ x : R3, starRingEnd ℂ (f x) * Δ (f : R3 → ℂ) x).re
   ≤ |(∫ x : R3, starRingEnd ℂ (f x) * Δ (f : R3 → ℂ) x).re| := neg_le_abs _
  _ ≤ ‖∫ x : R3, starRingEnd ℂ (f x) * Δ (f : R3 → ℂ) x‖ := Complex.abs_re_le_norm _
  _ ≤ ∫ x : R3, ‖starRingEnd ℂ (f x) * Δ (f : R3 → ℂ) x‖ := norm_integral_le_integral_norm _
  _ = ∫ x : R3, ‖Δ (f : R3 → ℂ) x‖ * ‖(f : R3 → ℂ) x‖ := integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [norm_mul, Complex.norm_conj, mul_comm])
  _ ≤ Real.sqrt (∫ x : R3, ‖Δ (f : R3 → ℂ) x‖ ^ 2) * Real.sqrt (∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2) := by
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs; exact hcs

-- ==========================================================================
-- Part 4: Plancherel for Laplacian & H^2 -> L^inf / L^10 Embedding
-- ==========================================================================
lemma fourier_schwartzD1 (j : Fin 3) (f : SchwartzMap R3 ℂ) (ξ : R3) :
  FourierTransform.fourier ((schwartzD1 j f : R3 → ℂ)) ξ = (2 * Real.pi * ξ j : ℂ) * Complex.I * FourierTransform.fourier (f : R3 → ℂ) ξ := by
 rw [Real.fourier_eq, Real.fourier_eq]
 let g : R3 → ℂ := fun x => Real.fourierChar (-(inner ℝ x ξ)) • (1 : ℂ)
 have hgd : ∀ x : R3, fderiv ℝ (fun z : R3 => (Real.fourierChar (-(inner ℝ z ξ)) : ℂ)) x (e3 j) =
   -((2 * Real.pi * ξ j : ℂ) * Complex.I) * (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) := fun x => by
  have hline : HasDerivAt (fun r : ℝ => x + r • e3 j) (e3 j) 0 := by
   simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e3 j) |>.const_add x
  have hfun : (fun r : ℝ => (Real.fourierChar (-(inner ℝ (x + r • e3 j) ξ)) : ℂ)) =
    fun r => Complex.exp (((-(2 * Real.pi * inner ℝ x ξ) + -(2 * Real.pi * ξ j) * r : ℝ) : ℂ) * Complex.I) := by
   ext r; rw [Real.fourierChar_apply]
   congr 1; dsimp only [e3]; rw [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]; simp; push_cast; ring
  have hd : HasDerivAt (fun r : ℝ => (Real.fourierChar (-(inner ℝ (x + r • e3 j) ξ)) : ℂ))
    (-((2 * Real.pi * ξ j : ℂ) * Complex.I) * (Real.fourierChar (-(inner ℝ x ξ)) : ℂ)) 0 := by
   rw [hfun]
   have harg : HasDerivAt (fun r : ℝ => (((-(2 * Real.pi * inner ℝ x ξ) + -(2 * Real.pi * ξ j) * r : ℝ) : ℂ) * Complex.I))
     (((-(2 * Real.pi * ξ j) : ℝ) : ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => -(2 * Real.pi * inner ℝ x ξ) + -(2 * Real.pi * ξ j) * r) (-(2 * Real.pi * ξ j)) 0 := by
     simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (-(2 * Real.pi * ξ j))).const_add (-(2 * Real.pi * inner ℝ x ξ))
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).mul_const Complex.I
   refine harg.cexp.congr_deriv ?_
   rw [Real.fourierChar_apply]; simp; ring
  have hcd : ContDiff ℝ 1 (fun z : R3 => (Real.fourierChar (-(inner ℝ z ξ)) : ℂ)) := by
   have h2 : (fun z : R3 => (Real.fourierChar (-(inner ℝ z ξ)) : ℂ)) =
     fun z => Complex.exp (((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ) * Complex.I) := by
    ext z; rw [Real.fourierChar_apply]; congr 1; push_cast; ring
   rw [h2]; exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).neg)).mul contDiff_const)
  have hfd_e : HasFDerivAt (fun z : R3 => (Real.fourierChar (-(inner ℝ z ξ)) : ℂ)) (fderiv ℝ (fun z : R3 => (Real.fourierChar (-(inner ℝ z ξ)) : ℂ)) x) (x + (0 : ℝ) • e3 j) := by simpa only [zero_smul, add_zero] using (hcd.differentiable one_ne_zero x).hasFDerivAt
  have hd2 := hfd_e.comp_hasDerivAt (0 : ℝ) hline
  exact hd2.unique hd
 have hcd_e : ContDiff ℝ 1 (fun z : R3 => (Real.fourierChar (-(inner ℝ z ξ)) : ℂ)) := by
  have h2 : (fun z : R3 => (Real.fourierChar (-(inner ℝ z ξ)) : ℂ)) =
    fun z => Complex.exp (((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ) * Complex.I) := by
   ext z; rw [Real.fourierChar_apply]; congr 1; push_cast; ring
  rw [h2]; exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).neg)).mul contDiff_const)
 have hibp := ibp_coord_once_3d hcd_e (f.smooth 1) j
  (((schwartzD1 j f).integrable.norm).mono' ((hcd_e.continuous.mul (schwartzD1 j f).continuous).aestronglyMeasurable)
   (Eventually.of_forall fun x => by rw [norm_mul, Circle.norm_coe, one_mul]; rfl))
  ((f.integrable.norm.const_mul ‖(2 * Real.pi * ξ j : ℂ) * Complex.I‖).mono'
   ((((hcd_e.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul f.continuous).aestronglyMeasurable)
   (Eventually.of_forall fun x => by rw [hgd x, norm_mul, norm_mul, norm_neg, Circle.norm_coe, mul_one]))
  ((f.integrable.norm).mono' ((hcd_e.continuous.mul f.continuous).aestronglyMeasurable)
   (Eventually.of_forall fun x => by rw [norm_mul, Circle.norm_coe, one_mul]))
 simp only [Circle.smul_def, smul_eq_mul]
 change ∫ x : R3, (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) * fderiv ℝ (f : R3 → ℂ) x (e3 j) = _
 rw [hibp]
 simp_rw [hgd, neg_mul, integral_neg, neg_neg, mul_assoc, integral_const_mul]

lemma fourier_schwartzLap (f : SchwartzMap R3 ℂ) (ξ : R3) :
  FourierTransform.fourier ((schwartzLap f : R3 → ℂ)) ξ = -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * FourierTransform.fourier (f : R3 → ℂ) ξ := by
 have hsum : (schwartzLap f : R3 → ℂ) = fun x => ∑ j : Fin 3, (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x := by
  ext x; exact schwartzLap_eval f x
 rw [Real.fourier_eq, hsum]
 have hfc_cont : Continuous (fun x : R3 => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ)) := by
  have h2 : (fun z : R3 => (Real.fourierChar (-(inner ℝ z ξ)) : ℂ)) = fun z => Complex.exp (((-(2 * Real.pi * inner ℝ z ξ) : ℝ) : ℂ) * Complex.I) := by
   ext z; rw [Real.fourierChar_apply]; congr 1; push_cast; ring
  rw [h2]; exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_id.inner continuous_const)).neg)).mul continuous_const)
 have hint : ∀ j : Fin 3, Integrable (fun x : R3 => Real.fourierChar (-(inner ℝ x ξ)) • (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x) volume := fun j => by
  have hcont_j : Continuous (fun x : R3 => Real.fourierChar (-(inner ℝ x ξ)) • (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x) := by
   have heq : (fun x : R3 => Real.fourierChar (-(inner ℝ x ξ)) • (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x) = fun x => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) * (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x := funext fun x => by rw [Circle.smul_def, smul_eq_mul]
   rw [heq]; exact hfc_cont.mul (schwartzD1 j (schwartzD1 j f)).continuous
  exact ((schwartzD1 j (schwartzD1 j f)).integrable.norm).mono' hcont_j.aestronglyMeasurable (Eventually.of_forall fun x => by rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul])
 simp_rw [Finset.smul_sum]
 rw [integral_finset_sum Finset.univ (fun j _ => hint j)]
 have hterm : ∀ j : Fin 3,
   ∫ x : R3, Real.fourierChar (-(inner ℝ x ξ)) • (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) x =
     -((4 * Real.pi ^ 2 * (ξ j) ^ 2 : ℝ) : ℂ) * FourierTransform.fourier (f : R3 → ℂ) ξ := fun j => by
  rw [← Real.fourier_eq, fourier_schwartzD1 j (schwartzD1 j f) ξ, fourier_schwartzD1 j f ξ]
  have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast; linear_combination ((2 * Real.pi * ξ j : ℂ) ^ 2 * FourierTransform.fourier (f : R3 → ℂ) ξ) * hi2
 simp_rw [hterm]; rw [← Finset.sum_mul, Finset.sum_neg_distrib]
 congr 1; rw [EuclideanSpace.norm_sq_eq]
 push_cast; rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
 rw [Real.norm_eq_abs]; congr 1; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]

lemma plancherel_laplacian_eq (f : SchwartzMap R3 ℂ) :
  ∫ x : R3, ‖Δ (f : R3 → ℂ) x‖ ^ 2 = ∫ ξ : R3, (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 := by
 have h1 : ∫ x : R3, ‖Δ (f : R3 → ℂ) x‖ ^ 2 = ∫ x : R3, ‖(schwartzLap f : R3 → ℂ) x‖ ^ 2 :=
  integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [schwartzLap_apply])
 rw [h1]
 have hiso : ‖Lp.fourierTransformₗᵢ R3 ℂ ((schwartzLap f).toLp 2 volume)‖ = ‖(schwartzLap f).toLp 2 volume‖ :=
  (Lp.fourierTransformₗᵢ R3 ℂ).norm_map _
 have hL2 : ∀ g : SchwartzMap R3 ℂ, ∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ 2 = ‖g.toLp 2 volume‖ ^ 2 := fun g => by
  have h2 : ENNReal.ofReal (∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ 2) = ENNReal.ofReal (‖g.toLp 2 volume‖ ^ 2) := by
   rw [ofReal_integral_eq_lintegral_ofReal ((g.memLp 2 volume).norm.integrable_sq) (Eventually.of_forall fun _ => sq_nonneg _),
    Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
   refine lintegral_congr_ae ?_
   filter_upwards [g.coeFn_toLp 2 volume] with x hx
   rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h2
 have hF_eq : Lp.fourierTransformₗᵢ R3 ℂ ((schwartzLap f).toLp 2 volume) = (FourierTransform.fourier (schwartzLap f)).toLp 2 volume := by
  exact toLp_fourier_eq_self (schwartzLap f)
 rw [hL2 (schwartzLap f), ← hiso, hF_eq, ← hL2 (FourierTransform.fourier (schwartzLap f))]
 refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
 dsimp only; rw [show ((FourierTransform.fourier (schwartzLap f) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = FourierTransform.fourier (schwartzLap f : R3 → ℂ) ξ from congrFun (SchwartzMap.fourier_coe _) ξ,
  fourier_schwartzLap f ξ, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]

lemma schwartz_L10_le_H2 :
  ∃ C_inf : ℝ, 0 < C_inf ∧ ∀ f : SchwartzMap R3 ℂ,
    let H2sq := ∫ y : R3, (‖(f : R3 → ℂ) y‖ ^ 2 + (∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) + ‖Δ (f : R3 → ℂ) y‖ ^ 2)
    (∀ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2 ≤ C_inf ^ 2 * H2sq) ∧
    ∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 10 ≤ C_inf ^ 8 * H2sq ^ 5 := by
 -- 1D integrable weight (1 + t^2)^(-2/3)
 have h1d : Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) volume := by
  have hc : Continuous (fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) :=
   (continuous_const.add (continuous_id.pow 2)).rpow_const fun t => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))
  have h1 : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) (Icc (-1) 1) volume := hc.continuousOn.integrableOn_Icc
  have h2 : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) (Ioi 1) volume := by
   refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4 / 3 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).mono'
    hc.aestronglyMeasurable.restrict ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have ht0 : 0 < t := lt_trans zero_lt_one ht
   rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
   calc (1 + t ^ 2) ^ (-(2 / 3 : ℝ)) ≤ (t ^ 2) ^ (-(2 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    _ = t ^ (-(4 / 3 : ℝ)) := by rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; norm_num
  have h3 : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) (Iio (-1)) volume := by
   have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (f := fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) (s := Ioi 1) (MeasurableEquiv.neg ℝ).measurableEmbedding
   have hpre : (fun t : ℝ => -t) ⁻¹' Ioi 1 = Iio (-1) := by ext t; simp [lt_neg]
   rw [← hpre]
   refine (hneg.mpr h2).congr_fun (fun t _ => by simp only [Function.comp_apply, neg_sq]) (by rw [hpre]; exact measurableSet_Iio)
  have hunion : (univ : Set ℝ) = (Iio (-1) ∪ Icc (-1) 1) ∪ Ioi 1 := by
   ext t; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
   rcases lt_or_ge t (-1) with h | h
   · exact Or.inl (Or.inl h)
   · rcases le_or_gt t 1 with h' | h'
     · exact Or.inl (Or.inr ⟨h, h'⟩)
     · exact Or.inr h'
  rw [← integrableOn_univ, hunion]
  exact (h3.union h1).union h2
 -- 3D integrable weight (1 + 4*pi^2*‖ξ‖^2)^(-2)
 have h3d_int : Integrable (fun ξ : R3 => (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-2 : ℝ)) volume := by
  let w3 : R3 → ℝ := fun ξ => (1 + (ξ 0) ^ 2) ^ (-(2 / 3 : ℝ)) * (1 + (ξ 1) ^ 2) ^ (-(2 / 3 : ℝ)) * (1 + (ξ 2) ^ 2) ^ (-(2 / 3 : ℝ))
  have hw3_int : Integrable w3 volume := by
   let e : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
     ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
       ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ)))))
   have he_mp : MeasurePreserving e (volume : Measure R3) ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
     ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod
       ((volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
        ((MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ)))))
   have hprod : Integrable (fun p : ℝ × (ℝ × ℝ) =>
     (1 + p.1 ^ 2) ^ (-(2 / 3 : ℝ)) * ((1 + p.2.1 ^ 2) ^ (-(2 / 3 : ℝ)) * (1 + p.2.2 ^ 2) ^ (-(2 / 3 : ℝ))))
     (volume.prod (volume.prod volume)) := h1d.mul_prod (h1d.mul_prod h1d)
   have hcomp := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hprod
   refine hcomp.congr (Eventually.of_forall fun ξ => ?_)
   dsimp only [w3, e, Function.comp_apply, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr, MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_apply, MeasurableEquiv.refl_apply, MeasurableEquiv.funUnique_apply]
   simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.tail, mul_assoc]
  have hc : Continuous (fun ξ : R3 => (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-2 : ℝ)) :=
   (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).rpow_const fun ξ => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
  refine hw3_int.mono' hc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hle_j : ∀ j : Fin 3, 1 + (ξ j) ^ 2 ≤ 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := fun j => by
   have hj : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hmem : j ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ j
    have hterm := Finset.single_le_sum (f := fun i : Fin 3 => ‖ξ i‖ ^ 2) (fun i _ => sq_nonneg _) hmem
    rwa [Real.norm_eq_abs, sq_abs] at hterm
   nlinarith [sq_nonneg ‖ξ‖]
  have hprod_le : (1 + (ξ 0) ^ 2) * (1 + (ξ 1) ^ 2) * (1 + (ξ 2) ^ 2) ≤ (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 3 := by
   have h0 := hle_j 0; have h1 := hle_j 1; have h2 := hle_j 2
   calc (1 + (ξ 0) ^ 2) * (1 + (ξ 1) ^ 2) * (1 + (ξ 2) ^ 2)
     ≤ (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) :=
       mul_le_mul (mul_le_mul h0 h1 (by positivity) (by positivity)) h2 (by positivity) (by positivity)
    _ = (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 3 := by ring
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hprod_le (by norm_num : -(2 / 3 : ℝ) ≤ 0)
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
   show ((3 : ℕ) : ℝ) * -(2 / 3 : ℝ) = -2 by norm_num,
   Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)] at hpow
  exact hpow
 set I_w : ℝ := ∫ ξ : R3, (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-2 : ℝ)
 have hIw_pos : 0 < I_w := by
  have hc : Continuous (fun ξ : R3 => (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-2 : ℝ)) :=
   (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).rpow_const fun ξ => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
  exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero hc h3d_int (fun _ => by positivity)
   (x := (0 : R3)) (by simp)
 set C_inf : ℝ := Real.sqrt (2 * I_w)
 have hCinf_pos : 0 < C_inf := Real.sqrt_pos.mpr (by positivity)
 refine ⟨C_inf, hCinf_pos, fun f => ?_⟩
 set H2sq : ℝ := ∫ y : R3, (‖(f : R3 → ℂ) y‖ ^ 2 + (∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) + ‖Δ (f : R3 → ℂ) y‖ ^ 2)
 have hH2_ge : (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 2) + (∫ y : R3, ‖Δ (f : R3 → ℂ) y‖ ^ 2) ≤ H2sq := by
  have hi0 : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 2) volume := (f.memLp 2 volume).norm.integrable_sq
  have hi1 : Integrable (fun y : R3 => ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) volume :=
   integrable_finset_sum Finset.univ fun j _ => ((schwartzD1 j f).memLp 2 volume).norm.integrable_sq
  have hi2 : Integrable (fun y : R3 => ‖Δ (f : R3 → ℂ) y‖ ^ 2) volume := by
   have heq : (fun y : R3 => ‖Δ (f : R3 → ℂ) y‖ ^ 2) = fun y => ‖(schwartzLap f : R3 → ℂ) y‖ ^ 2 := by ext y; rw [schwartzLap_apply]
   rw [heq]; exact ((schwartzLap f).memLp 2 volume).norm.integrable_sq
  have hi01 : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 2 + ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) volume := hi0.add hi1
  dsimp only [H2sq]
  rw [integral_add hi01 hi2, integral_add hi0 hi1]
  linarith [integral_nonneg (μ := volume) (f := fun y : R3 => ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
 have hL2_eq : ∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 2 = ∫ ξ : R3, ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 := by
  have hiso : ‖Lp.fourierTransformₗᵢ R3 ℂ (f.toLp 2 volume)‖ = ‖f.toLp 2 volume‖ := (Lp.fourierTransformₗᵢ R3 ℂ).norm_map _
  have hL2 : ∀ g : SchwartzMap R3 ℂ, ∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ 2 = ‖g.toLp 2 volume‖ ^ 2 := fun g => by
   have h2 : ENNReal.ofReal (∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ 2) = ENNReal.ofReal (‖g.toLp 2 volume‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal ((g.memLp 2 volume).norm.integrable_sq) (Eventually.of_forall fun _ => sq_nonneg _),
     Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
     eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    refine lintegral_congr_ae ?_
    filter_upwards [g.coeFn_toLp 2 volume] with x hx
    rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
   exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h2
  rw [hL2 f, ← hiso, toLp_fourier_eq_self f, ← hL2 (FourierTransform.fourier f)]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [show ((FourierTransform.fourier f : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = FourierTransform.fourier (f : R3 → ℂ) ξ from congrFun (SchwartzMap.fourier_coe f) ξ])
 have hinf : ∀ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2 ≤ C_inf ^ 2 * H2sq := fun x => by
  have hinv : (f : R3 → ℂ) x = FourierTransform.fourierInv (FourierTransform.fourier (f : R3 → ℂ)) x := by
   have h1 : (FourierTransform.fourierInv (FourierTransform.fourier f) : SchwartzMap R3 ℂ) x = f x := congrArg (fun g : SchwartzMap R3 ℂ => g x) (FourierPair.fourierInv_fourier_eq f)
   rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] at h1; exact h1.symm
  have hle_int : ‖(f : R3 → ℂ) x‖ ≤ ∫ ξ : R3, ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ := by
   rw [hinv, Real.fourierInv_eq]
   calc ‖∫ ξ : R3, Real.fourierChar (inner ℝ ξ x) • FourierTransform.fourier (f : R3 → ℂ) ξ‖
     ≤ ∫ ξ : R3, ‖Real.fourierChar (inner ℝ ξ x) • FourierTransform.fourier (f : R3 → ℂ) ξ‖ := norm_integral_le_integral_norm _
    _ = ∫ ξ : R3, ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ := integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul])
  let A : R3 → ℝ := fun ξ => (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-1 : ℝ)
  let B : R3 → ℝ := fun ξ => (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖
  have hA2 : MemLp A 2 volume := by
   have hcA : Continuous A := (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).rpow_const fun ξ => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
   refine memLp_two_iff_integrable_sq hcA.aestronglyMeasurable |>.mpr ?_
   refine h3d_int.congr (Eventually.of_forall fun ξ => ?_)
   dsimp only [A]; symm; rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; norm_num
  have hB2 : MemLp B 2 volume := by
   have hF_c : Continuous (fun ξ : R3 => ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖) := by
    have heq : (fun ξ : R3 => ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖) = fun ξ => ‖(FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ‖ := funext fun ξ => by rw [SchwartzMap.fourier_coe]
    rw [heq]; exact (FourierTransform.fourier f).continuous.norm
   have hcB : Continuous B := (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).mul hF_c
   refine memLp_two_iff_integrable_sq hcB.aestronglyMeasurable |>.mpr ?_
   have hi0 : Integrable (fun ξ : R3 => ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := by
    have heq : (fun ξ : R3 => ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) = fun ξ => ‖(FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ‖ ^ 2 := funext fun ξ => by rw [SchwartzMap.fourier_coe]
    rw [heq]; exact ((FourierTransform.fourier f).memLp 2 volume).norm.integrable_sq
   have hi2 : Integrable (fun ξ : R3 => (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := by
    have heq : (fun ξ : R3 => (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) = fun ξ => ‖(FourierTransform.fourier (schwartzLap f) : SchwartzMap R3 ℂ) ξ‖ ^ 2 := by
     ext ξ; rw [show ((FourierTransform.fourier (schwartzLap f) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = FourierTransform.fourier (schwartzLap f : R3 → ℂ) ξ from congrFun (SchwartzMap.fourier_coe _) ξ,
      fourier_schwartzLap f ξ, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]; ring
    rw [heq]; exact ((FourierTransform.fourier (schwartzLap f)).memLp 2 volume).norm.integrable_sq
   refine ((hi0.add hi2).const_mul 2).mono' (hcB.pow 2).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
   rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [B, Pi.add_apply]; rw [mul_pow]
   nlinarith [sq_nonneg (1 - 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2), sq_nonneg ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖]
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (f := A) (g := B) (p := 2) (q := 2) (by constructor <;> norm_num)
   (Eventually.of_forall fun ξ => by change 0 ≤ (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-1 : ℝ); positivity) (Eventually.of_forall fun ξ => by change 0 ≤ (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖; positivity) (by rw [ENNReal.ofReal_ofNat]; exact hA2) (by rw [ENNReal.ofReal_ofNat]; exact hB2)
  have hAB : ∀ ξ : R3, ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ = A ξ * B ξ := fun ξ => by
   dsimp only [A, B]; rw [Real.rpow_neg_one, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hA_int : ∫ ξ : R3, A ξ ^ 2 = I_w := by
   refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
   dsimp only [A]; rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; norm_num
  have hB_int : ∫ ξ : R3, B ξ ^ 2 ≤ 2 * H2sq := by
   have hi0 : Integrable (fun ξ : R3 => ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := by
    have heq : (fun ξ : R3 => ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) = fun ξ => ‖(FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ‖ ^ 2 := funext fun ξ => by rw [SchwartzMap.fourier_coe]
    rw [heq]; exact ((FourierTransform.fourier f).memLp 2 volume).norm.integrable_sq
   have hi2 : Integrable (fun ξ : R3 => (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := by
    have heq : (fun ξ : R3 => (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) = fun ξ => ‖(FourierTransform.fourier (schwartzLap f) : SchwartzMap R3 ℂ) ξ‖ ^ 2 := by
     ext ξ; rw [show ((FourierTransform.fourier (schwartzLap f) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = FourierTransform.fourier (schwartzLap f : R3 → ℂ) ξ from congrFun (SchwartzMap.fourier_coe _) ξ,
      fourier_schwartzLap f ξ, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]; ring
    rw [heq]; exact ((FourierTransform.fourier (schwartzLap f)).memLp 2 volume).norm.integrable_sq
   have hle_pt : ∫ ξ : R3, B ξ ^ 2 ≤ ∫ ξ : R3, 2 * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) := by
    refine integral_mono (hB2.integrable_sq) ((hi0.add hi2).const_mul 2) fun ξ => ?_
    dsimp only [B]; rw [mul_pow]; nlinarith [sq_nonneg (1 - 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2), sq_nonneg ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖]
   rw [integral_const_mul, integral_add hi0 hi2, ← hL2_eq, ← plancherel_laplacian_eq f] at hle_pt
   linarith
  have hle_prod : ‖(f : R3 → ℂ) x‖ ≤ Real.sqrt I_w * Real.sqrt (2 * H2sq) := by
   have h1 : ∫ ξ : R3, ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ = ∫ ξ : R3, A ξ * B ξ := integral_congr_ae (Eventually.of_forall hAB)
   rw [h1] at hle_int
   simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
   have h2 : Real.sqrt (∫ ξ : R3, A ξ ^ 2) * Real.sqrt (∫ ξ : R3, B ξ ^ 2) ≤ Real.sqrt I_w * Real.sqrt (2 * H2sq) := by
    rw [hA_int]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB_int) (Real.sqrt_nonneg _)
   exact hle_int.trans (hcs.trans h2)
  have hH2_nn : 0 ≤ H2sq := integral_nonneg fun _ => add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle_prod 2
  rw [mul_pow, Real.sq_sqrt hIw_pos.le, Real.sq_sqrt (by positivity)] at hsq
  have hCsq : C_inf ^ 2 = 2 * I_w := Real.sq_sqrt (by positivity)
  rw [hCsq]; linarith
 refine ⟨hinf, ?_⟩
 have h10_int : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 10) volume := (f.memLp 10 volume).integrable_norm_pow (by norm_num)
 have h2_int : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 2) volume := (f.memLp 2 volume).norm.integrable_sq
 have hL2_le_H2 : ∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 2 ≤ H2sq := by
  linarith [integral_nonneg (μ := volume) (f := fun y : R3 => ‖Δ (f : R3 → ℂ) y‖ ^ 2) (fun _ => sq_nonneg _)]
 have hmono : ∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 10 ≤ ∫ y : R3, (C_inf ^ 2 * H2sq) ^ 4 * ‖(f : R3 → ℂ) y‖ ^ 2 := by
  refine integral_mono h10_int (h2_int.const_mul _) fun y => ?_
  have hpow4 : (‖(f : R3 → ℂ) y‖ ^ 2) ^ 4 ≤ (C_inf ^ 2 * H2sq) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) (hinf y) 4
  calc ‖(f : R3 → ℂ) y‖ ^ 10 = (‖(f : R3 → ℂ) y‖ ^ 2) ^ 4 * ‖(f : R3 → ℂ) y‖ ^ 2 := by ring
   _ ≤ (C_inf ^ 2 * H2sq) ^ 4 * ‖(f : R3 → ℂ) y‖ ^ 2 := mul_le_mul_of_nonneg_right hpow4 (sq_nonneg _)
 calc ∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 10
   ≤ ∫ y : R3, (C_inf ^ 2 * H2sq) ^ 4 * ‖(f : R3 → ℂ) y‖ ^ 2 := hmono
  _ = (C_inf ^ 2 * H2sq) ^ 4 * ∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 2 := integral_const_mul _ _
  _ ≤ (C_inf ^ 2 * H2sq) ^ 4 * H2sq := mul_le_mul_of_nonneg_left hL2_le_H2 (by positivity)
  _ = C_inf ^ 8 * H2sq ^ 5 := by ring

-- ==========================================================================
-- Part 5: Initial Time Difference Quotient Bound as h -> 0
-- ==========================================================================

-- ==========================================================================
-- Continuity of Δ (s.u p.1) p.2 on Icc (-l) l ×ˢ univ
-- ==========================================================================
lemma continuousOn_laplacian_local {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l) :
  ContinuousOn (fun p : ℝ × R3 => Δ (s.u p.1) p.2) (Icc (-l) l ×ˢ univ) := by
 have hcd2 : ContDiffOn ℝ 2 (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) := s.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
 have hud : UniqueDiffOn ℝ (Icc (-l) l ×ˢ (univ : Set R3)) := uniqueDiffOn_Icc (by linarith) |>.prod uniqueDiffOn_univ
 have hifd := hcd2.continuousOn_iteratedFDerivWithin (m := 2) (by norm_num) hud
 have hsum_eq : ∀ p ∈ Icc (-l) l ×ˢ (univ : Set R3),
   Δ (s.u p.1) p.2 = ∑ j : Fin 3, iteratedFDerivWithin ℝ 2 (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) p ![((0 : ℝ), e3 j), ((0 : ℝ), e3 j)] := fun p hp => by
  obtain ⟨f, hf⟩ := s.schwartz p.1 hp.1
  rw [laplacian_eq_sum_pdc (by rw [hf]; exact f.smooth 2) p.2]
  refine Finset.sum_congr rfl fun j _ => ?_
  set vj : ℝ × R3 := (0, e3 j)
  have hline_r : ∀ y : R3, HasDerivAt (fun r : ℝ => y + r • e3 j) (e3 j) (0 : ℝ) := fun y => by
   simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 j)).const_add y
  have hline_s : ∀ s0 : ℝ, HasDerivAt (fun r : ℝ => (p.1, p.2 + (s0 + r) • e3 j)) vj (0 : ℝ) := fun s0 => by
   have h1 : (fun r : ℝ => (p.1, p.2 + (s0 + r) • e3 j)) = fun r => (p.1, (p.2 + s0 • e3 j) + r • e3 j) :=
    funext fun r => by congr 1; rw [add_smul, add_assoc]
   rw [h1]; exact (hasDerivAt_const (0 : ℝ) p.1).prodMk (hline_r (p.2 + s0 • e3 j))
  have hderiv1 : ∀ s0 : ℝ, pdc j (s.u p.1) (p.2 + s0 • e3 j) = fderivWithin ℝ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) (p.1, p.2 + s0 • e3 j) vj := fun s0 => by
   have hmem : (p.1, p.2 + s0 • e3 j) ∈ Icc (-l) l ×ˢ (univ : Set R3) := ⟨hp.1, trivial⟩
   have hwd : HasFDerivWithinAt (Function.uncurry s.u) (fderivWithin ℝ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) (p.1, p.2 + s0 • e3 j))
     (Icc (-l) l ×ˢ univ) (p.1, p.2 + (s0 + 0) • e3 j) := by
    simpa only [add_zero] using (hcd2.differentiableOn (by norm_num) _ hmem).hasFDerivWithinAt
   have hcomp := hwd.comp_hasDerivWithinAt (0 : ℝ) ((hline_s s0).hasDerivWithinAt (s := univ))
    (fun r _ => show (p.1, p.2 + (s0 + r) • e3 j) ∈ Icc (-l) l ×ˢ (univ : Set R3) from ⟨hp.1, trivial⟩)
   rw [hasDerivWithinAt_univ] at hcomp
   have hcomp' : HasDerivAt (fun r : ℝ => s.u p.1 (p.2 + (s0 + r) • e3 j))
     (fderivWithin ℝ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) (p.1, p.2 + s0 • e3 j) vj) (0 : ℝ) := hcomp
   have h2 : HasDerivAt (fun r : ℝ => s.u p.1 (p.2 + (s0 + r) • e3 j)) (pdc j (s.u p.1) (p.2 + s0 • e3 j)) (0 : ℝ) := by
    have hfd : HasFDerivAt (s.u p.1) (fderiv ℝ (s.u p.1) (p.2 + s0 • e3 j)) (p.2 + (s0 + 0) • e3 j) := by
     simpa only [add_zero] using ((by rw [hf]; exact (f.smooth 1).differentiable one_ne_zero _ : DifferentiableAt ℝ (s.u p.1) (p.2 + s0 • e3 j))).hasFDerivAt
    have hl1 : HasDerivAt (fun r : ℝ => p.2 + (s0 + r) • e3 j) (e3 j) (0 : ℝ) := by
     have h1 : (fun r : ℝ => p.2 + (s0 + r) • e3 j) = fun r => (p.2 + s0 • e3 j) + r • e3 j :=
      funext fun r => by rw [add_smul, add_assoc]
     rw [h1]; exact hline_r (p.2 + s0 • e3 j)
    exact hfd.comp_hasDerivAt (0 : ℝ) hl1
   exact h2.unique hcomp'
  have hfd_cd : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ)) (Icc (-l) l ×ˢ univ) :=
   hcd2.fderivWithin hud (by norm_num)
  have hwd2 : HasFDerivWithinAt ((ContinuousLinearMap.apply ℝ ℂ vj) ∘ fderivWithin ℝ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ))
    ((ContinuousLinearMap.apply ℝ ℂ vj).comp (fderivWithin ℝ (fderivWithin ℝ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ)) (Icc (-l) l ×ˢ univ) p))
    (Icc (-l) l ×ˢ univ) (p.1, p.2 + (0 : ℝ) • e3 j) := by
   simpa only [zero_smul, add_zero, Prod.mk.eta] using
    ((ContinuousLinearMap.apply ℝ ℂ vj).hasFDerivAt.comp_hasFDerivWithinAt p (hfd_cd.differentiableOn one_ne_zero p hp).hasFDerivWithinAt)
  have hcomp2 := hwd2.comp_hasDerivWithinAt (0 : ℝ) ((by simpa only [zero_add] using hline_s 0 : HasDerivAt (fun s0 : ℝ => (p.1, p.2 + s0 • e3 j)) vj (0 : ℝ)).hasDerivWithinAt (s := univ))
   (fun s0 _ => show (p.1, p.2 + s0 • e3 j) ∈ Icc (-l) l ×ˢ (univ : Set R3) from ⟨hp.1, trivial⟩)
  rw [hasDerivWithinAt_univ] at hcomp2
  have h2' : HasDerivAt (fun s0 : ℝ => pdc j (s.u p.1) (p.2 + s0 • e3 j)) (pdc j (pdc j (s.u p.1)) p.2) (0 : ℝ) := by
   have hfd : HasFDerivAt (pdc j (s.u p.1)) (fderiv ℝ (pdc j (s.u p.1)) p.2) (p.2 + (0 : ℝ) • e3 j) := by
    simpa only [zero_smul, add_zero] using ((by rw [hf]; exact ((schwartzD1 j f).smooth 1).differentiable one_ne_zero _ : DifferentiableAt ℝ (pdc j (s.u p.1)) p.2)).hasFDerivAt
   exact hfd.comp_hasDerivAt (0 : ℝ) (hline_r p.2)
  have heq_fn : (fun s0 : ℝ => pdc j (s.u p.1) (p.2 + s0 • e3 j)) = fun s0 => fderivWithin ℝ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) (p.1, p.2 + s0 • e3 j) vj := funext hderiv1
  rw [heq_fn] at h2'
  have hcomp2' : HasDerivAt (fun s0 : ℝ => fderivWithin ℝ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ) (p.1, p.2 + s0 • e3 j) vj)
    (((ContinuousLinearMap.apply ℝ ℂ vj).comp (fderivWithin ℝ (fderivWithin ℝ (Function.uncurry s.u) (Icc (-l) l ×ˢ univ)) (Icc (-l) l ×ˢ univ) p)) vj) (0 : ℝ) := hcomp2
  rw [h2'.unique hcomp2']; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [iteratedFDerivWithin_two_apply _ hud hp]; simp
 exact (continuousOn_finset_sum Finset.univ fun j _ =>
   (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × R3) ℂ ![((0 : ℝ), e3 j), ((0 : ℝ), e3 j)]).continuous.comp_continuousOn hifd).congr hsum_eq

-- ==========================================================================
-- Mass Conservation via (cutoffFun R)^2 + sqrt(g_R(t) + ε^2) (ZERO Strichartz/WeakDuhamel!)
-- ==========================================================================
lemma hasCompactSupport_of_cutoff_zero {R : ℝ} (hR : 0 < R) {E : Type*} [Zero E] {f : R3 → E}
  (h : ∀ x : R3, cutoffFun R x = 0 → f x = 0) : HasCompactSupport f :=
 HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R)) fun x hx => by
  by_contra hnot; rw [Metric.mem_closedBall, dist_zero_right] at hnot
  exact hx (h x (cutoffFun_eq_zero_of_le_norm hR (by linarith)))

lemma mass_cutoff_ibp_coord {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
  {R τ : ℝ} (hR : 0 < R) (hτ : τ ∈ Icc (-l) l) (j : Fin 3) :
  ∫ x : R3, ((((cutoffFun R x) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (pdc j (s.u τ)) x)).re =
  - ∫ x : R3, ((((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (s.u τ) x)).re := by
 obtain ⟨f, hf⟩ := s.schwartz τ hτ
 have hf2 : ContDiff ℝ 2 (s.u τ) := by rw [hf]; exact f.smooth 2
 have hχ2 : ContDiff ℝ ∞ (cutoffFun R) := contDiff_cutoffFun R
 let g_c : R3 → ℂ := fun x => Complex.I * ((((cutoffFun R x) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (s.u τ x))
 let h_c : R3 → ℂ := pdc j (s.u τ)
 have hgc_cd : ContDiff ℝ 1 g_c :=
  contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp ((hχ2.pow 2).of_le (by norm_num))).mul (Complex.conjCLE.contDiff.comp (hf2.of_le (by norm_num))))
 have hgc_supp : HasCompactSupport g_c := hasCompactSupport_of_cutoff_zero hR fun x hx => by dsimp only [g_c]; rw [hx]; simp
 have hhc_cd : ContDiff ℝ 1 h_c := by rw [show h_c = (schwartzD1 j f : R3 → ℂ) by ext x; dsimp only [h_c]; rw [hf]; rfl]; exact (schwartzD1 j f).smooth 1
 have hibp := ibp_coord_complex_re hgc_cd hgc_supp hhc_cd j
 have hL_eq : (fun x : R3 => ((((cutoffFun R x) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (pdc j (s.u τ)) x)).re) =
   fun x => (g_c x * pdc j h_c x).re := by ext x; dsimp only [g_c, h_c]; congr 1; ring
 have hdg_eq : ∀ x : R3, pdc j g_c x =
   Complex.I * ((((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) +
     (((cutoffFun R x) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (h_c x)) := fun x => by
  have hdχ2 : HasFDerivAt (fun z => (cutoffFun R z) ^ 2) ((2 * cutoffFun R x) • fderiv ℝ (cutoffFun R) x) x := by
   have h1 := ((hχ2.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
   have h2 := h1.pow 2
   simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, nsmul_eq_mul] using h2
  have hdχc : HasFDerivAt (fun z => (((cutoffFun R z) ^ 2 : ℝ) : ℂ)) (Complex.ofRealCLM.comp ((2 * cutoffFun R x) • fderiv ℝ (cutoffFun R) x)) x :=
   Complex.ofRealCLM.hasFDerivAt.comp x hdχ2
  have hdu : HasFDerivAt (fun z => starRingEnd ℂ (s.u τ z)) (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u τ) x)) x :=
   Complex.conjCLE.hasFDerivAt.comp x ((hf2.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hprod : HasFDerivAt g_c
    (Complex.I • ((((cutoffFun R x) ^ 2 : ℝ) : ℂ) • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u τ) x)) +
      starRingEnd ℂ (s.u τ x) • (Complex.ofRealCLM.comp ((2 * cutoffFun R x) • fderiv ℝ (cutoffFun R) x)))) x :=
   (hdχc.mul hdu).const_mul Complex.I
  change fderiv ℝ g_c x (e3 j) = _; rw [hprod.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
   Complex.ofRealCLM_apply, Complex.conjCLE_apply, smul_eq_mul]
  change Complex.I * ((((cutoffFun R x) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (h_c x) +
    starRingEnd ℂ (s.u τ x) * (((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ))) = _
  ring
 rw [hL_eq, hibp]; congr 1
 refine integral_congr_ae (Eventually.of_forall fun x => ?_)
 dsimp only; rw [hdg_eq x]
 have hmul : starRingEnd ℂ (h_c x) * h_c x = ((‖h_c x‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; rfl
 have hsplit : Complex.I * ((((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) +
     (((cutoffFun R x) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (h_c x)) * h_c x =
   (((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * h_c x) +
     Complex.I * ((((cutoffFun R x) ^ 2 * ‖h_c x‖ ^ 2 : ℝ) : ℂ)) := by
  calc _ = (((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * h_c x) +
       Complex.I * ((((cutoffFun R x) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (h_c x) * h_c x)) := by ring
   _ = _ := by rw [hmul]; push_cast; ring
 have hzero : (Complex.I * ((((cutoffFun R x) ^ 2 * ‖h_c x‖ ^ 2 : ℝ) : ℂ))).re = 0 := by
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
 rw [hsplit, Complex.add_re, hzero, add_zero]

set_option maxHeartbeats 800000 in
lemma mass_cutoff_deriv_bound {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
  {M_pd Mg' R : ℝ} (hMpd_pos : 0 < M_pd) (hR : 0 < R) (hMg'_nn : 0 ≤ Mg')
  (hD1_bd : ∀ R > (0 : ℝ), ∀ j : Fin 3, ∀ x : R3, |pd j (cutoffFun R) x| ≤ M_pd / R)
  (hgrad_bd : ∀ τ ∈ Icc (-l) l, ∀ j : Fin 3, ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2 ≤ Mg' ^ 2)
  {τ : ℝ} (hτ : τ ∈ Icc (-l) l) :
  |∫ x : R3, (cutoffFun R x) ^ 2 * (2 * (starRingEnd ℂ (s.u τ x) * deriv (fun r => s.u r x) τ).re)| ≤
    12 * (M_pd / R) * Mg' * Real.sqrt (∫ x : R3, (cutoffFun R x) ^ 2 * ‖s.u τ x‖ ^ 2) := by
 set gτ : ℝ := ∫ x : R3, (cutoffFun R x) ^ 2 * ‖s.u τ x‖ ^ 2
 obtain ⟨f, hf⟩ := s.schwartz τ hτ
 have hf2 : ContDiff ℝ 2 (s.u τ) := by rw [hf]; exact f.smooth 2
 have hχ2 : ContDiff ℝ ∞ (cutoffFun R) := contDiff_cutoffFun R
 have hχ_supp : HasCompactSupport (cutoffFun R) := hasCompactSupport_cutoffFun hR
 have hre_eq : ∀ x : R3, (cutoffFun R x) ^ 2 * (2 * (starRingEnd ℂ (s.u τ x) * deriv (fun r => s.u r x) τ).re) =
   2 * ((((cutoffFun R x) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (s.u τ x) * (Complex.I * Δ (s.u τ) x)).re := fun x => by
  have hsol := s.solution τ hτ x
  have hdt : deriv (fun r => s.u r x) τ = Complex.I * Δ (s.u τ) x - Complex.I * ((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x := by
   have hmul := congrArg (fun z => (-Complex.I) * z) hsol
   have hi : (-Complex.I) * Complex.I = 1 := by simp
   push_cast; linear_combination hmul - deriv (fun r => s.u r x) τ * hi
  rw [hdt]
  have hreal : (starRingEnd ℂ (s.u τ x) * (Complex.I * ((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)).re = 0 := by
   have hmul : starRingEnd ℂ (s.u τ x) * s.u τ x = ((‖s.u τ x‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; rfl
   have heq : starRingEnd ℂ (s.u τ x) * (Complex.I * ((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x) = Complex.I * ((‖s.u τ x‖ ^ 6 : ℝ) : ℂ) := by
    calc starRingEnd ℂ (s.u τ x) * (Complex.I * ((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * s.u τ x)
      = Complex.I * ((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ (s.u τ x) * s.u τ x) := by ring
     _ = Complex.I * ((‖s.u τ x‖ ^ 4 : ℝ) : ℂ) * ((‖s.u τ x‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
     _ = Complex.I * ((‖s.u τ x‖ ^ 6 : ℝ) : ℂ) := by push_cast; ring
   rw [heq, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [mul_sub, Complex.sub_re, hreal, sub_zero, mul_assoc, Complex.re_ofReal_mul]; ring
 have hcoord : ∀ j : Fin 3,
   ∫ x : R3, ((((cutoffFun R x) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (pdc j (s.u τ)) x)).re =
   - ∫ x : R3, ((((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (s.u τ) x)).re := fun j =>
  mass_cutoff_ibp_coord s hR hτ j
 have hsum_int : ∀ j : Fin 3, Integrable (fun x : R3 => ((((cutoffFun R x) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (pdc j (s.u τ)) x)).re) volume := fun j => by
  have hcdj : Continuous (pdc j (pdc j (s.u τ))) := by
   rw [show pdc j (pdc j (s.u τ)) = (schwartzD1 j (schwartzD1 j f) : R3 → ℂ) by ext x; rw [hf]; rfl]
   exact (schwartzD1 j (schwartzD1 j f)).continuous
  exact (Complex.continuous_re.comp (((Complex.continuous_ofReal.comp (hχ2.continuous.pow 2)).mul
    (Complex.conjCLE.continuous.comp hf2.continuous)).mul (continuous_const.mul hcdj))).integrable_of_hasCompactSupport
     (hasCompactSupport_of_cutoff_zero hR fun x hx => by simp [hx])
 have hexp : ∀ x : R3, ((((cutoffFun R x) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (s.u τ x) * (Complex.I * Δ (s.u τ) x)).re =
   ∑ j : Fin 3, ((((cutoffFun R x) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (pdc j (s.u τ)) x)).re := fun x => by
  rw [laplacian_eq_sum_pdc hf2 x, Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
 simp_rw [hre_eq, hexp]
 rw [integral_const_mul, integral_finset_sum Finset.univ (fun j _ => hsum_int j)]
 simp_rw [hcoord]
 rw [Finset.sum_neg_distrib, mul_neg, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
 have hterm : ∀ j : Fin 3,
   |∫ x : R3, ((((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (s.u τ) x)).re| ≤
    2 * (M_pd / R) * Mg' * Real.sqrt gτ := fun j => by
  have hm1 : MemLp (fun x : R3 => cutoffFun R x * ‖s.u τ x‖) 2 volume := by
   have hc : Continuous (fun x : R3 => cutoffFun R x * ‖s.u τ x‖) := hχ2.continuous.mul hf2.continuous.norm
   refine memLp_two_iff_integrable_sq hc.aestronglyMeasurable |>.mpr ?_
   exact (hc.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_of_cutoff_zero hR fun x hx => by simp [hx])
  have hm2 : MemLp (fun x : R3 => ‖pdc j (s.u τ) x‖) 2 volume := by
   rw [show (fun x : R3 => ‖pdc j (s.u τ) x‖) = fun x => ‖(schwartzD1 j f : R3 → ℂ) x‖ by ext x; rw [hf]; rfl]
   exact ((schwartzD1 j f).memLp 2 volume).norm
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (by constructor <;> norm_num)
   (Eventually.of_forall fun x => mul_nonneg (cutoffFun_nonneg R x) (norm_nonneg _)) (Eventually.of_forall fun _ => norm_nonneg _)
   (by rw [ENNReal.ofReal_ofNat]; exact hm1) (by rw [ENNReal.ofReal_ofNat]; exact hm2)
  have h1_sq : ∫ x : R3, (cutoffFun R x * ‖s.u τ x‖) ^ 2 = gτ := integral_congr_ae (Eventually.of_forall fun x => mul_pow _ _ 2)
  have hrt_grad : Real.sqrt (∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2) ≤ Mg' := by
   rw [← Real.sqrt_sq hMg'_nn]; exact Real.sqrt_le_sqrt (hgrad_bd τ hτ j)
  have hint_l : Integrable (fun x : R3 => |((((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (s.u τ) x)).re|) volume := by
   have hcd_pd : Continuous (pd j (cutoffFun R)) := (contDiff_infty_fderiv_apply hχ2 (e3 j)).continuous
   have hcd_du : Continuous (pdc j (s.u τ)) := by
    rw [show pdc j (s.u τ) = (schwartzD1 j f : R3 → ℂ) by ext x; rw [hf]; rfl]; exact (schwartzD1 j f).continuous
   exact ((Complex.continuous_re.comp (((Complex.continuous_ofReal.comp ((continuous_const.mul hχ2.continuous).mul hcd_pd)).mul
     (Complex.conjCLE.continuous.comp hf2.continuous)).mul (continuous_const.mul hcd_du))).abs).integrable_of_hasCompactSupport
      (hasCompactSupport_of_cutoff_zero hR fun x hx => by simp [hx])
  calc |∫ x : R3, ((((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (s.u τ) x)).re|
    ≤ ∫ x : R3, |((((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (s.u τ) x)).re| := abs_integral_le_integral_abs
   _ ≤ ∫ x : R3, (2 * (M_pd / R)) * ((cutoffFun R x * ‖s.u τ x‖) * ‖pdc j (s.u τ) x‖) := by
     refine integral_mono hint_l ((hm1.integrable_mul hm2).const_mul _) fun x => ?_
     calc |((((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (s.u τ) x)).re|
       ≤ ‖(((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (s.u τ) x)‖ := Complex.abs_re_le_norm _
      _ = 2 * cutoffFun R x * |pd j (cutoffFun R) x| * ‖s.u τ x‖ * ‖pdc j (s.u τ) x‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj, Complex.norm_I, one_mul,
         Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (cutoffFun_nonneg R x)]
      _ ≤ 2 * cutoffFun R x * (M_pd / R) * ‖s.u τ x‖ * ‖pdc j (s.u τ) x‖ := by
        have hle := hD1_bd R hR j x
        exact mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) (cutoffFun_nonneg R x)))
          (norm_nonneg _))
         (norm_nonneg _)
      _ = (2 * (M_pd / R)) * ((cutoffFun R x * ‖s.u τ x‖) * ‖pdc j (s.u τ) x‖) := by ring
   _ = (2 * (M_pd / R)) * ∫ x : R3, (cutoffFun R x * ‖s.u τ x‖) * ‖pdc j (s.u τ) x‖ := integral_const_mul _ _
   _ ≤ (2 * (M_pd / R)) * (Real.sqrt gτ * Mg') := by
     refine mul_le_mul_of_nonneg_left ?_ (by positivity)
     simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
     rw [h1_sq] at hcs
     exact hcs.trans (mul_le_mul_of_nonneg_left hrt_grad (Real.sqrt_nonneg _))
   _ = 2 * (M_pd / R) * Mg' * Real.sqrt gτ := by ring
 calc 2 * |∑ j : Fin 3, ∫ x : R3, ((((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (s.u τ) x)).re|
   ≤ 2 * ∑ j : Fin 3, |∫ x : R3, ((((2 * cutoffFun R x * pd j (cutoffFun R) x : ℝ) : ℂ)) * starRingEnd ℂ (s.u τ x) * (Complex.I * pdc j (s.u τ) x)).re| :=
     mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  _ ≤ 2 * ∑ _j : Fin 3, (2 * (M_pd / R) * Mg' * Real.sqrt gτ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) (by norm_num)
  _ = 12 * (M_pd / R) * Mg' * Real.sqrt gτ := by simp; ring

lemma mass_cutoff_sqrt_diff {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
  {M_pd Mg' R : ℝ} (hMpd_pos : 0 < M_pd) (hR : 0 < R) (hMg'_nn : 0 ≤ Mg')
  (hD1_bd : ∀ R > (0 : ℝ), ∀ j : Fin 3, ∀ x : R3, |pd j (cutoffFun R) x| ≤ M_pd / R)
  (hgrad_bd : ∀ τ ∈ Icc (-l) l, ∀ j : Fin 3, ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2 ≤ Mg' ^ 2)
  (hdt_cont : ContinuousOn (fun p : ℝ × R3 => deriv (fun r => s.u r p.2) p.1) (Icc (-l) l ×ˢ univ))
  {t : ℝ} (ht : t ∈ Icc (-l) l) :
  |Real.sqrt (∫ x : R3, (cutoffFun R x) ^ 2 * ‖s.u t x‖ ^ 2) - Real.sqrt (∫ x : R3, (cutoffFun R x) ^ 2 * ‖s.u 0 x‖ ^ 2)| ≤
    l * (6 * (M_pd / R) * Mg') := by
 let g : ℝ → ℝ := fun τ => ∫ x : R3, (cutoffFun R x) ^ 2 * ‖s.u τ x‖ ^ 2
 let g' : ℝ → ℝ := fun τ => ∫ x : R3, (cutoffFun R x) ^ 2 * (2 * (starRingEnd ℂ (s.u τ x) * deriv (fun r => s.u r x) τ).re)
 have hg_nn : ∀ τ, 0 ≤ g τ := fun τ => integral_nonneg fun x => by positivity
 have hg'_bound : ∀ τ ∈ Icc (-l) l, |g' τ| ≤ 12 * (M_pd / R) * Mg' * Real.sqrt (g τ) := fun τ hτ =>
  mass_cutoff_deriv_bound hl s hMpd_pos hR hMg'_nn hD1_bd hgrad_bd hτ
 have hg_cont : ContinuousOn g (Icc (-l) l) := by
  have hH_cont : ContinuousOn (fun p : ℝ × R3 => (cutoffFun R p.2) ^ 2 * ‖s.u p.1 p.2‖ ^ 2) (Icc (-l) l ×ˢ univ) :=
   (((contDiff_cutoffFun R).continuous.comp_continuousOn continuousOn_snd).pow 2).mul (s.smooth.continuousOn.norm.pow 2)
  have hK : IsCompact (Icc (-l) l ×ˢ Metric.closedBall (0 : R3) (2 * R)) := isCompact_Icc.prod (isCompact_closedBall (0 : R3) (2 * R))
  obtain ⟨B_c, hB_c⟩ := hK.exists_bound_of_continuousOn (hH_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  let bd : R3 → ℝ := (Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => max B_c 0)
  have hbd_int : Integrable bd volume := (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  refine continuousOn_of_dominated (bound := bd) (fun τ hτ => ?_) (fun τ hτ => ?_) hbd_int ?_
  · have hmap : ContinuousOn (fun x : R3 => (τ, x)) univ := continuousOn_const.prodMk continuousOn_id
    exact (continuousOn_univ.mp ((hH_cont.comp hmap (fun _ _ => ⟨hτ, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
    · dsimp only [bd]; rw [Set.indicator_of_mem hx]; exact (hB_c (τ, x) ⟨hτ, hx⟩).trans (le_max_left _ _)
    · dsimp only [bd]; rw [Set.indicator_of_notMem hx]
      have hgt : 2 * R ≤ ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
      rw [cutoffFun_eq_zero_of_le_norm hR hgt]; simp
  · refine Eventually.of_forall fun x => ?_
    have hmap : ContinuousOn (fun τ : ℝ => (τ, x)) (Icc (-l) l) := continuousOn_id.prodMk continuousOn_const
    exact (hH_cont.comp hmap (fun τ hτ => ⟨hτ, trivial⟩)).congr fun _ _ => rfl
 have hg_deriv : ∀ τ ∈ Ioo (-l) l, HasDerivAt g (g' τ) τ := fun τ hτ => by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo τ hτ
  have hK : IsCompact (Icc (-l) l ×ˢ Metric.closedBall (0 : R3) (2 * R)) := isCompact_Icc.prod (isCompact_closedBall (0 : R3) (2 * R))
  have hderiv_cont : ContinuousOn (fun p : ℝ × R3 => (cutoffFun R p.2) ^ 2 * (2 * (starRingEnd ℂ (s.u p.1 p.2) * deriv (fun r => s.u r p.2) p.1).re)) (Icc (-l) l ×ˢ univ) :=
   (((contDiff_cutoffFun R).continuous.comp_continuousOn continuousOn_snd).pow 2).mul
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ((Complex.conjCLE.continuous.comp_continuousOn s.smooth.continuousOn).mul hdt_cont)))
  obtain ⟨B_d, hB_d⟩ := hK.exists_bound_of_continuousOn (hderiv_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  let bound : R3 → ℝ := (Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => max B_d 0)
  have hbound_int : Integrable bound volume := (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  dsimp only [g, g']
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => (cutoffFun R x) ^ 2 * ‖s.u r x‖ ^ 2)
    (F' := fun r x => (cutoffFun R x) ^ 2 * (2 * (starRingEnd ℂ (s.u r x) * deriv (fun s0 => s.u s0 x) r).re))
    (Metric.ball_mem_nhds τ hε_pos) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hτ] with r hr
    have hmap : ContinuousOn (fun x : R3 => (r, x)) univ := continuousOn_const.prodMk continuousOn_id
    have hu_rc : ContinuousOn (fun x : R3 => s.u r x) univ :=
     (s.smooth.continuousOn.comp hmap (fun _ _ => ⟨⟨hr.1.le, hr.2.le⟩, trivial⟩)).congr fun _ _ => rfl
    have hrc : Continuous (fun x : R3 => (cutoffFun R x) ^ 2 * ‖s.u r x‖ ^ 2) := by
     rw [← continuousOn_univ]
     exact (((contDiff_cutoffFun R).continuous.pow 2).continuousOn).mul (hu_rc.norm.pow 2)
    exact hrc.aestronglyMeasurable
  · have hmap : ContinuousOn (fun x : R3 => (τ, x)) univ := continuousOn_const.prodMk continuousOn_id
    have hu_τc : ContinuousOn (fun x : R3 => s.u τ x) univ :=
     (s.smooth.continuousOn.comp hmap (fun _ _ => ⟨⟨hτ.1.le, hτ.2.le⟩, trivial⟩)).congr fun _ _ => rfl
    have hτc : Continuous (fun x : R3 => (cutoffFun R x) ^ 2 * ‖s.u τ x‖ ^ 2) := by
     rw [← continuousOn_univ]
     exact (((contDiff_cutoffFun R).continuous.pow 2).continuousOn).mul (hu_τc.norm.pow 2)
    exact hτc.integrable_of_hasCompactSupport (hasCompactSupport_of_cutoff_zero hR fun x hx => by simp [hx])
  · have hmap : ContinuousOn (fun x : R3 => (τ, x)) univ := continuousOn_const.prodMk continuousOn_id
    exact (continuousOn_univ.mp ((hderiv_cont.comp hmap (fun _ _ => ⟨⟨hτ.1.le, hτ.2.le⟩, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable
  · refine Eventually.of_forall fun x r hr => ?_
    have hr_icc : r ∈ Icc (-l) l := ⟨(hball hr).1.le, (hball hr).2.le⟩
    by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
    · dsimp only [bound]; rw [Set.indicator_of_mem hx]; exact (hB_d (r, x) ⟨hr_icc, hx⟩).trans (le_max_left _ _)
    · dsimp only [bound]; rw [Set.indicator_of_notMem hx]
      have hgt : 2 * R ≤ ‖x‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
      rw [cutoffFun_eq_zero_of_le_norm hR hgt]; simp
  · refine Eventually.of_forall fun x r hr => ?_
    have hr_oo := hball hr
    have hopen : IsOpen (Ioo (-l) l ×ˢ (univ : Set R3)) := isOpen_Ioo.prod isOpen_univ
    have hpair : DifferentiableAt ℝ (fun s0 : ℝ => (s0, x)) r := (differentiableAt_id (x := r)).prodMk (differentiableAt_const x)
    have hd_u : DifferentiableAt ℝ (Function.uncurry s.u) (r, x) :=
     ((s.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).differentiableOn one_ne_zero (r, x) ⟨⟨hr_oo.1.le, hr_oo.2.le⟩, trivial⟩).differentiableAt
      (Filter.mem_of_superset (hopen.mem_nhds ⟨hr_oo, trivial⟩) fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, trivial⟩)
    have hda : DifferentiableAt ℝ (fun s0 : ℝ => s.u s0 x) r := by
     change DifferentiableAt ℝ (Function.uncurry s.u ∘ fun s0 : ℝ => (s0, x)) r
     exact hd_u.comp r hpair
    have hnsq : HasDerivAt (fun s0 : ℝ => ‖s.u s0 x‖ ^ 2) (2 * (starRingEnd ℂ (s.u r x) * deriv (fun s0 => s.u s0 x) r).re) r := by
     have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hda.hasDerivAt).pow 2
     have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hda.hasDerivAt).pow 2
     have hfun : (fun s0 : ℝ => ‖s.u s0 x‖ ^ 2) = fun s0 => (s.u s0 x).re ^ 2 + (s.u s0 x).im ^ 2 := by
      ext s0; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
     rw [hfun]; refine (hre.add him).congr_deriv ?_
     simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    exact hnsq.const_mul ((cutoffFun R x) ^ 2)
 have heps : ∀ ε : ℝ, 0 < ε → |Real.sqrt (g t + ε ^ 2) - Real.sqrt (g 0 + ε ^ 2)| ≤ l * (6 * (M_pd / R) * Mg') := fun ε hε => by
  let φ : ℝ → ℝ := fun τ => Real.sqrt (g τ + ε ^ 2)
  let φ' : ℝ → ℝ := fun τ => g' τ / (2 * Real.sqrt (g τ + ε ^ 2))
  have hφ_cont : ContinuousOn φ (Icc (-l) l) := (hg_cont.add continuousOn_const).sqrt
  have hφ_der : ∀ τ ∈ Ioo (-l) l, HasDerivAt φ (φ' τ) τ := fun τ hτ => by
   have hpos : 0 < g τ + ε ^ 2 := by linarith [hg_nn τ, sq_pos_of_pos hε]
   exact ((hg_deriv τ hτ).add_const (ε ^ 2)).sqrt hpos.ne'
  have hφ'_bd : ∀ τ ∈ Ioo (-l) l, |φ' τ| ≤ 6 * (M_pd / R) * Mg' := fun τ hτ => by
   dsimp only [φ']
   have hrt_pos : 0 < Real.sqrt (g τ + ε ^ 2) := Real.sqrt_pos.mpr (by linarith [hg_nn τ, sq_pos_of_pos hε])
   rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (g τ + ε ^ 2))]
   have h1 := hg'_bound τ ⟨hτ.1.le, hτ.2.le⟩
   have hle_rt : Real.sqrt (g τ) ≤ Real.sqrt (g τ + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
   rw [div_le_iff₀ (by positivity)]
   calc |g' τ| ≤ 12 * (M_pd / R) * Mg' * Real.sqrt (g τ) := h1
    _ ≤ 12 * (M_pd / R) * Mg' * Real.sqrt (g τ + ε ^ 2) := mul_le_mul_of_nonneg_left hle_rt (by positivity)
    _ = 6 * (M_pd / R) * Mg' * (2 * Real.sqrt (g τ + ε ^ 2)) := by ring
  have hMVT : ∀ a b : ℝ, -l ≤ a → a ≤ b → b ≤ l → |φ b - φ a| ≤ (b - a) * (6 * (M_pd / R) * Mg') := fun a b ha hab hb => by
   rcases eq_or_lt_of_le hab with rfl | hlt
   · simp
   · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt (hφ_cont.mono (Icc_subset_Icc ha hb))
      (fun τ hτ => hφ_der τ ⟨lt_of_le_of_lt ha hτ.1, lt_of_lt_of_le hτ.2 hb⟩)
     have hgb : φ b - φ a = φ' c * (b - a) := by have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'; field_simp [hne] at hslope; linarith
     rw [hgb, abs_mul, abs_of_pos (sub_pos.mpr hlt), mul_comm]
     exact mul_le_mul_of_nonneg_left (hφ'_bd c ⟨lt_of_le_of_lt ha hc.1, lt_of_lt_of_le hc.2 hb⟩) (sub_pos.mpr hlt).le
  rcases le_total 0 t with hle | hle
  · exact (hMVT 0 t (by linarith) hle ht.2).trans (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity))
  · rw [abs_sub_comm]; exact (hMVT t 0 ht.1 hle hl.le).trans (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (by positivity))
 have htend_e : Tendsto (fun k : ℕ => |Real.sqrt (g t + (1 / ((k : ℝ) + 1)) ^ 2) - Real.sqrt (g 0 + (1 / ((k : ℝ) + 1)) ^ 2)|) atTop
   (𝓝 |Real.sqrt (g t) - Real.sqrt (g 0)|) := by
  have h0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
   rw [show (0 : ℝ) = (0 : ℝ) ^ 2 by norm_num]
   exact tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
  have h1 := (((tendsto_const_nhds (x := g t)).add h0).sqrt.sub ((tendsto_const_nhds (x := g 0)).add h0).sqrt).abs
  simpa only [add_zero] using h1
 exact le_of_tendsto htend_e (Eventually.of_forall fun k => heps (1 / ((k : ℝ) + 1)) (by positivity))

lemma mass_conservation_local {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l) :
  ∀ t ∈ Icc (-l) l, ∫ x : R3, ‖s.u t x‖ ^ 2 = ∫ x : R3, ‖s.u 0 x‖ ^ 2 := by
 obtain ⟨wC, hwC⟩ := s.C0H1
 obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (wC.continuous.continuousOn (s := Icc (-l) l))
 obtain ⟨M_pd, hMpd_pos, hD1_bd⟩ := cutoffFun_pd_bound
 set Mg' : ℝ := max Mg 0
 have hMg'_nn : 0 ≤ Mg' := le_max_right _ _
 have hgrad_bd : ∀ τ ∈ Icc (-l) l, ∀ j : Fin 3, ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2 ≤ Mg' ^ 2 := fun τ hτ j => by
  obtain ⟨f, hf⟩ := s.schwartz τ hτ
  have hdj_int : Integrable (fun x : R3 => ‖pdc j (s.u τ) x‖ ^ 2) volume := by
   rw [hf]; exact ((schwartzD1 j f).memLp 2 volume).norm.integrable_sq
  have hle_w : ∫ x : R3, ‖pdc j (s.u τ) x‖ ^ 2 ≤ ∫ x : R3, ‖wC τ x‖ ^ 2 := by
   refine integral_mono_ae hdj_int (Lp.memLp (wC τ)).norm.integrable_sq ?_
   filter_upwards [hwC τ hτ] with x hx
   change ‖fderiv ℝ (s.u τ) x (e3 j)‖ ^ 2 ≤ _
   rw [hx]
   have h1 : ‖(wC τ x) (e3 j)‖ ≤ ‖wC τ x‖ * ‖e3 j‖ := ContinuousLinearMap.le_opNorm _ _
   rw [norm_e3, mul_one] at h1
   exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hw_eq : ∫ x : R3, ‖wC τ x‖ ^ 2 = ‖wC τ‖ ^ 2 := by
   have h2 : ENNReal.ofReal (∫ x : R3, ‖wC τ x‖ ^ 2) = ENNReal.ofReal (‖wC τ‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (Lp.memLp (wC τ)).norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
     Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
     eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
   exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h2
  rw [hw_eq] at hle_w
  exact hle_w.trans (pow_le_pow_left₀ (norm_nonneg _) ((hMg τ hτ).trans (le_max_left _ _)) 2)
 have hdt_cont : ContinuousOn (fun p : ℝ × R3 => deriv (fun r => s.u r p.2) p.1) (Icc (-l) l ×ˢ univ) := by
  have hlap_cont := continuousOn_laplacian_local hl s
  have hpde : ∀ p ∈ Icc (-l) l ×ˢ (univ : Set R3),
    deriv (fun r => s.u r p.2) p.1 = Complex.I * Δ (s.u p.1) p.2 - Complex.I * ((‖s.u p.1 p.2‖ ^ 4 : ℝ) : ℂ) * s.u p.1 p.2 := fun p hp => by
   have hsol := s.solution p.1 hp.1 p.2
   have hmul := congrArg (fun z => (-Complex.I) * z) hsol
   have hi : (-Complex.I) * Complex.I = 1 := by simp
   push_cast; linear_combination hmul - deriv (fun r => s.u r p.2) p.1 * hi
  exact ((continuousOn_const.mul hlap_cont).sub
   ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (s.smooth.continuousOn.norm.pow 4))).mul s.smooth.continuousOn)).congr hpde
 intro t ht
 have htend : ∀ τ ∈ Icc (-l) l,
   Tendsto (fun n : ℕ => Real.sqrt (∫ x : R3, (cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖s.u τ x‖ ^ 2)) atTop (𝓝 (Real.sqrt (∫ x : R3, ‖s.u τ x‖ ^ 2))) := fun τ hτ => by
  obtain ⟨f, hf⟩ := s.schwartz τ hτ
  have h2_int : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 2) volume := by rw [hf]; exact (f.memLp 2 volume).integrable_norm_pow (by norm_num)
  refine (tendsto_integral_of_dominated_convergence (fun x => ‖s.u τ x‖ ^ 2) (fun n => ?_) h2_int (fun n => ?_) ?_).sqrt
  · exact (((contDiff_cutoffFun _).continuous.pow 2).mul (by rw [hf]; exact f.continuous.norm.pow 2)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq1 : (cutoffFun ((n : ℝ) + 1) x) ^ 2 ≤ 1 := by nlinarith [cutoffFun_nonneg ((n : ℝ) + 1) x, cutoffFun_le_one ((n : ℝ) + 1) x]
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  · refine Eventually.of_forall fun x => ?_
    have hev : ∀ᶠ n : ℕ in atTop, (cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖s.u τ x‖ ^ 2 = ‖s.u τ x‖ ^ 2 := by
     filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
     have hle : ‖x‖ ≤ (n : ℝ) + 1 := (Nat.le_ceil ‖x‖).trans (by exact_mod_cast Nat.le_succ_of_le hn)
     rw [cutoffFun_eq_one_of_norm_le (by positivity) hle]; ring
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
 have hdiff_0 : Tendsto (fun n : ℕ => Real.sqrt (∫ x : R3, (cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖s.u t x‖ ^ 2) -
     Real.sqrt (∫ x : R3, (cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖s.u 0 x‖ ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => l * (6 * (M_pd / ((n : ℝ) + 1)) * Mg')) atTop (𝓝 0) := by
   have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l * 6 * M_pd * Mg')
   rw [mul_zero] at h1; exact h1.congr fun n => by ring
  refine squeeze_zero_norm (fun n => ?_) h0
  rw [Real.norm_eq_abs]; exact mass_cutoff_sqrt_diff hl s hMpd_pos (by positivity) hMg'_nn hD1_bd hgrad_bd hdt_cont ht
 have hrt_eq : Real.sqrt (∫ x : R3, ‖s.u t x‖ ^ 2) = Real.sqrt (∫ x : R3, ‖s.u 0 x‖ ^ 2) :=
  sub_eq_zero.mp (tendsto_nhds_unique ((htend t ht).sub (htend 0 ⟨by linarith, hl.le⟩)) hdiff_0)
 have hsq := congrArg (· ^ 2) hrt_eq
 rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq

-- ==========================================================================
-- Elliptic Bound + Boundary Extension to Icc (-l) l
-- ==========================================================================
lemma elliptic_boundary_extension {l : ℝ} (hl : 0 < l) (s : NLSCritical.LocalSchwartzSolution l)
  {D : ℝ} (hD : 0 ≤ D)
  (hdt : ∀ τ ∈ Ioo (-l) l, ∫⁻ x : R3, ENNReal.ofReal (‖deriv (fun r => s.u r x) τ‖ ^ 2) ≤ ENNReal.ofReal (D ^ 2)) :
  ∀ t ∈ Icc (-l) l, ∫ x : R3, ‖Δ (s.u t) x‖ ^ 2 ≤ D ^ 2 := by
 have hLap_oo : ∀ τ ∈ Ioo (-l) l, ∫ y : R3, ‖Δ (s.u τ) y‖ ^ 2 ≤ D ^ 2 := fun τ hτ =>
  (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp ((elliptic_laplacian_le_dt s ⟨hτ.1.le, hτ.2.le⟩).trans (hdt τ hτ))
 intro t ht
 by_cases hoo : t ∈ Ioo (-l) l
 · exact hLap_oo t hoo
 · obtain ⟨ft, hft⟩ := s.schwartz t ht
   let tn : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) * t
   have htn_oo : ∀ n : ℕ, tn n ∈ Ioo (-l) l := fun n => by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt1 : (1 / ((n : ℝ) + 2) : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [tn]; constructor <;> nlinarith [ht.1, ht.2]
   have htn_tend : Tendsto tn atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
     have hsub : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
     refine hsub.congr fun n => ?_
     push_cast; ring
    have h1 : Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * t) atTop (𝓝 (((1 : ℝ) - 0) * t)) :=
     (tendsto_const_nhds.sub h0).mul_const t
    simpa only [sub_zero, one_mul] using h1
   have hlap_cont_t : ∀ x : R3, ContinuousOn (fun τ : ℝ => Δ (s.u τ) x) (Icc (-l) l) := fun x => by
    have hmap : ContinuousOn (fun τ : ℝ => (τ, x)) (Icc (-l) l) := continuousOn_id.prodMk continuousOn_const
    exact ((continuousOn_laplacian_local hl s).comp hmap (fun τ hτ => ⟨hτ, trivial⟩)).congr fun _ _ => rfl
   have hpt_lap : ∀ x : R3, Tendsto (fun n : ℕ => ENNReal.ofReal (‖Δ (s.u (tn n)) x‖ ^ 2)) atTop (𝓝 (ENNReal.ofReal (‖Δ (s.u t) x‖ ^ 2))) := fun x => by
    have h1 : Tendsto (fun n : ℕ => Δ (s.u (tn n)) x) atTop (𝓝 (Δ (s.u t) x)) :=
     (hlap_cont_t x t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htn_tend
      (Eventually.of_forall fun n => ⟨(htn_oo n).1.le, (htn_oo n).2.le⟩))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((h1.norm).pow 2)
   have hmeas_n : ∀ n : ℕ, Measurable (fun x : R3 => ENNReal.ofReal (‖Δ (s.u (tn n)) x‖ ^ 2)) := fun n => by
    obtain ⟨fn, hfn⟩ := s.schwartz (tn n) ⟨(htn_oo n).1.le, (htn_oo n).2.le⟩
    have heq : (fun x : R3 => ENNReal.ofReal (‖Δ (s.u (tn n)) x‖ ^ 2)) = fun x => ENNReal.ofReal (‖(schwartzLap fn : R3 → ℂ) x‖ ^ 2) := by
     ext x; rw [hfn, schwartzLap_apply]
    rw [heq]; exact (ENNReal.continuous_ofReal.comp ((schwartzLap fn).continuous.norm.pow 2)).measurable
   have hlint_n : ∀ n : ℕ, ∫⁻ x : R3, ENNReal.ofReal (‖Δ (s.u (tn n)) x‖ ^ 2) ≤ ENNReal.ofReal (D ^ 2) := fun n => by
    obtain ⟨fn, hfn⟩ := s.schwartz (tn n) ⟨(htn_oo n).1.le, (htn_oo n).2.le⟩
    have hint : Integrable (fun x : R3 => ‖Δ (s.u (tn n)) x‖ ^ 2) volume := by
     have heq : (fun x : R3 => ‖Δ (s.u (tn n)) x‖ ^ 2) = fun x => ‖(schwartzLap fn : R3 → ℂ) x‖ ^ 2 := by ext x; rw [hfn, schwartzLap_apply]
     rw [heq]; exact ((schwartzLap fn).memLp 2 volume).norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hLap_oo (tn n) (htn_oo n))
   have hfat : ∫⁻ x : R3, ENNReal.ofReal (‖Δ (s.u t) x‖ ^ 2) ≤ ENNReal.ofReal (D ^ 2) := by
    calc ∫⁻ x : R3, ENNReal.ofReal (‖Δ (s.u t) x‖ ^ 2)
      = ∫⁻ x : R3, liminf (fun n => ENNReal.ofReal (‖Δ (s.u (tn n)) x‖ ^ 2)) atTop := lintegral_congr fun x => (hpt_lap x).liminf_eq.symm
     _ ≤ liminf (fun n => ∫⁻ x : R3, ENNReal.ofReal (‖Δ (s.u (tn n)) x‖ ^ 2)) atTop := lintegral_liminf_le hmeas_n
     _ ≤ ENNReal.ofReal (D ^ 2) := liminf_le_of_frequently_le' (Eventually.of_forall hlint_n).frequently
   have hint_t : Integrable (fun x : R3 => ‖Δ (s.u t) x‖ ^ 2) volume := by
    have heq : (fun x : R3 => ‖Δ (s.u t) x‖ ^ 2) = fun x => ‖(schwartzLap ft : R3 → ℂ) x‖ ^ 2 := by ext x; rw [hft, schwartzLap_apply]
    rw [heq]; exact ((schwartzLap ft).memLp 2 volume).norm.integrable_sq
   rw [← ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall fun _ => sq_nonneg _)] at hfat
   exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hfat

lemma h4_bundle_main :
  let S := SchwartzMap R3 ℂ
  let H2sq (f : R3 → ℂ) := ∫ y : R3, (‖f y‖ ^ 2 + (∑ j : Fin 3, ‖fderiv ℝ f y (e3 j)‖ ^ 2) + ‖Δ f y‖ ^ 2)
  (∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, NLSCritical.energy (s.u t) = NLSCritical.energy (s.u 0)) ∧
  (∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∫ x : R3, ‖s.u t x‖ ^ 2 = ∫ x : R3, ‖s.u 0 x‖ ^ 2) ∧
  (∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l, ∀ D : ℝ, 0 ≤ D →
    (∀ τ ∈ Ioo (-l) l, ∫⁻ x : R3, ENNReal.ofReal (‖deriv (fun r => s.u r x) τ‖ ^ 2) ≤ ENNReal.ofReal (D ^ 2)) →
    ∀ t ∈ Icc (-l) l, ∫ x : R3, ‖Δ (s.u t) x‖ ^ 2 ≤ D ^ 2) ∧
  (∃ C_inf > (0 : ℝ), ∀ f : S,
    (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2 ≤
      Real.sqrt (∫ y : R3, ‖Δ (f : R3 → ℂ) y‖ ^ 2) * Real.sqrt (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 2)) ∧
    ∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 10 ≤ C_inf ^ 8 * (H2sq f) ^ 5 ∧
    H2sq f = (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 2) + (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) +
      (∫ y : R3, ‖Δ (f : R3 → ℂ) y‖ ^ 2)) ∧
  (∀ f : S, ∀ ξ : R3, FourierTransform.fourier (fun x : R3 => Δ (f : R3 → ℂ) x) ξ =
    -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * FourierTransform.fourier (f : R3 → ℂ) ξ) ∧
  (∀ f : S, ∫ x : R3, ‖Δ (f : R3 → ℂ) x‖ ^ 2 =
    ∫ ξ : R3, (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) := by
 obtain ⟨C_inf, hCinf, hEmb⟩ := schwartz_L10_le_H2
 refine ⟨fun l hl s t ht => energy_conservation hl s ht,
   fun l hl s t ht => mass_conservation_local hl s t ht,
   fun l hl s D hD hdt t ht => elliptic_boundary_extension hl s hD hdt t ht,
   ⟨C_inf, hCinf, fun f => ⟨grad_sq_le_lap_mul_L2 f, (hEmb f).2, ?_⟩⟩,
   fun f ξ => by
    have heq : Δ (f : R3 → ℂ) = (schwartzLap f : R3 → ℂ) := funext fun x => (schwartzLap_apply f x).symm
    rw [heq]; exact fourier_schwartzLap f ξ,
   fun f => plancherel_laplacian_eq f⟩
 have hi0 : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 2) volume := (f.memLp 2 volume).norm.integrable_sq
 have hi1 : ∀ j : Fin 3, Integrable (fun y : R3 => ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) volume := fun j =>
  ((schwartzD1 j f).memLp 2 volume).norm.integrable_sq
 have hi1s : Integrable (fun y : R3 => ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) volume :=
  integrable_finset_sum Finset.univ fun j _ => hi1 j
 have hi01 : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 2 + ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) volume :=
  hi0.add hi1s
 have hi2 : Integrable (fun y : R3 => ‖Δ (f : R3 → ℂ) y‖ ^ 2) volume := by
  have heq : (fun y : R3 => ‖Δ (f : R3 → ℂ) y‖ ^ 2) = fun y => ‖(schwartzLap f : R3 → ℂ) y‖ ^ 2 := by ext y; rw [schwartzLap_apply]
  rw [heq]; exact ((schwartzLap f).memLp 2 volume).norm.integrable_sq
 dsimp only
 rw [integral_add hi01 hi2, integral_add hi0 hi1s, integral_finset_sum Finset.univ fun j _ => hi1 j]

end NLSCriticalSubcritR4H1H1H4

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H1_R1_H1_R1.H4 :=
  NLSCriticalSubcritR4H1H1H4.h4_bundle_main
