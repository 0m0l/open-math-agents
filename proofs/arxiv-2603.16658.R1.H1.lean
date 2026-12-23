import OMAReductions.R_arxiv_2603_16658_R1
import Mathlib

namespace OMA.Proof_arxiv_2603_16658_R1_H1

open OMA.S_arxiv_2603_16658 MeasureTheory Filter Topology
open scoped BigOperators ContDiff ENNReal

/-! ### Section 1: Elementary smooth test triple `(psi, F, Psi)` -/

noncomputable def w (s : ℝ) : ℝ := Real.sqrt (1 + s ^ 2)

noncomputable def psi (s : ℝ) : ℝ := s ^ 3 / (w s) ^ 3

noncomputable def psiDeriv (s : ℝ) : ℝ := 3 * s ^ 2 / (w s) ^ 5

noncomputable def F (s : ℝ) : ℝ := 2 - (2 + 3 * s ^ 2) / (w s) ^ 3

noncomputable def FDeriv (s : ℝ) : ℝ := 3 * s ^ 3 / (w s) ^ 5

noncomputable def Psi (s : ℝ) : ℝ := w s + (w s)⁻¹ - 2

lemma w_pos (s : ℝ) : 0 < w s := Real.sqrt_pos.mpr (by positivity)

lemma w_ne_zero (s : ℝ) : w s ≠ 0 := (w_pos s).ne'

lemma w_sq (s : ℝ) : (w s) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)

lemma one_le_w (s : ℝ) : 1 ≤ w s := by
  rw [w, Real.le_sqrt (by positivity) (by positivity)]
  nlinarith

lemma abs_le_w (s : ℝ) : |s| ≤ w s := by
  rw [w, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

lemma contDiff_w : ContDiff ℝ ∞ w := by
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => (1 : ℝ) + s ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  exact h1.sqrt (fun s => by positivity)

lemma hasDerivAt_w (s : ℝ) : HasDerivAt w (s / w s) s := by
  have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x ^ 2) (2 * s) s := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    have hadd := (hasDerivAt_const s (1 : ℝ)).add hp
    simpa [Pi.add_def] using hadd
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) ((2 * s) / (2 * Real.sqrt (1 + s ^ 2))) s :=
    h1.sqrt (by positivity : (1 : ℝ) + s ^ 2 ≠ 0)
  have h3 : (2 * s) / (2 * Real.sqrt (1 + s ^ 2)) = s / w s := by
    unfold w
    field_simp [w_ne_zero s]
  rw [h3] at h2
  exact h2

lemma contDiff_psi : ContDiff ℝ ∞ psi :=
  (contDiff_id.pow 3).div (contDiff_w.pow 3) (fun s => pow_ne_zero 3 (w_ne_zero s))

lemma hasDerivAt_psi (s : ℝ) : HasDerivAt psi (psiDeriv s) s := by
  have hnum : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s := by
    simpa using (hasDerivAt_pow 3 s)
  have hden : HasDerivAt (fun x : ℝ => (w x) ^ 3) (3 * (w s) ^ 2 * (s / w s)) s := by
    have h := (hasDerivAt_pow 3 (w s)).comp s (hasDerivAt_w s)
    simpa [Function.comp_def] using h
  have hq := hnum.div hden (pow_ne_zero 3 (w_ne_zero s))
  have heq : (3 * s ^ 2 * w s ^ 3 - s ^ 3 * (3 * w s ^ 2 * (s / w s))) / (w s ^ 3) ^ 2 =
      psiDeriv s := by
    unfold psiDeriv
    have hw := w_sq s
    have hw0 := w_ne_zero s
    field_simp [hw0]
    nlinarith [hw]
  rw [heq] at hq
  exact hq

lemma contDiff_F : ContDiff ℝ ∞ F :=
  contDiff_const.sub
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).div
      (contDiff_w.pow 3) (fun s => pow_ne_zero 3 (w_ne_zero s)))

lemma hasDerivAt_F (s : ℝ) : HasDerivAt F (FDeriv s) s := by
  have hnum : HasDerivAt (fun x : ℝ => (2 : ℝ) + 3 * x ^ 2) (6 * s) s := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    have h := (hasDerivAt_const s (2 : ℝ)).add ((hasDerivAt_const s (3 : ℝ)).mul hp)
    have heq : 0 + (0 * s ^ 2 + 3 * (2 * s)) = 6 * s := by ring
    rw [heq] at h
    exact h
  have hden : HasDerivAt (fun x : ℝ => (w x) ^ 3) (3 * (w s) ^ 2 * (s / w s)) s := by
    have h := (hasDerivAt_pow 3 (w s)).comp s (hasDerivAt_w s)
    simpa [Function.comp_def] using h
  have hq := (hasDerivAt_const s (2 : ℝ)).sub (hnum.div hden (pow_ne_zero 3 (w_ne_zero s)))
  have heq : 0 - (6 * s * w s ^ 3 - (2 + 3 * s ^ 2) * (3 * w s ^ 2 * (s / w s))) / (w s ^ 3) ^ 2 =
      FDeriv s := by
    unfold FDeriv
    have hw := w_sq s
    have hw0 := w_ne_zero s
    field_simp [hw0]
    calc 0 * w s ^ 5 - s * (6 * w s ^ 2 - 3 * (2 + s ^ 2 * 3))
        = 3 * s * (2 + 3 * s ^ 2 - 2 * w s ^ 2) := by ring
      _ = 3 * s * (2 + 3 * s ^ 2 - 2 * (1 + s ^ 2)) := by rw [hw]
      _ = s ^ 3 * 3 := by ring
  rw [heq] at hq
  exact hq

lemma FDeriv_eq (s : ℝ) : FDeriv s = s * psiDeriv s := by
  unfold FDeriv psiDeriv
  ring

lemma Psi_eq (s : ℝ) : Psi s = s * psi s - F s := by
  unfold Psi psi F
  have hw := w_sq s
  have hw0 := w_ne_zero s
  field_simp [hw0]
  nlinarith [hw]

lemma continuous_psi : Continuous psi := contDiff_psi.continuous

lemma continuous_psiDeriv : Continuous psiDeriv := by
  unfold psiDeriv
  exact (continuous_const.mul (continuous_id.pow 2)).div
    (contDiff_w.continuous.pow 5) (fun s => pow_ne_zero 5 (w_ne_zero s))

lemma continuous_F : Continuous F := contDiff_F.continuous

lemma continuous_FDeriv : Continuous FDeriv := by
  unfold FDeriv
  exact (continuous_const.mul (continuous_id.pow 3)).div
    (contDiff_w.continuous.pow 5) (fun s => pow_ne_zero 5 (w_ne_zero s))

lemma continuous_Psi : Continuous Psi := by
  unfold Psi
  exact (contDiff_w.continuous.add (contDiff_w.continuous.inv₀ w_ne_zero)).sub continuous_const

lemma abs_psi_le_one (s : ℝ) : |psi s| ≤ 1 := by
  unfold psi
  rw [abs_div, abs_pow, abs_pow, abs_of_pos (w_pos s)]
  rw [div_le_one (pow_pos (w_pos s) 3)]
  exact pow_le_pow_left₀ (abs_nonneg s) (abs_le_w s) 3

lemma abs_psi_le_abs (s : ℝ) : |psi s| ≤ |s| := by
  unfold psi
  rw [abs_div, abs_pow, abs_pow, abs_of_pos (w_pos s)]
  rw [div_le_iff₀ (pow_pos (w_pos s) 3)]
  have h1 : |s| ^ 2 ≤ (w s) ^ 2 := by
    rw [sq_abs, w_sq]
    linarith
  have h2 : |s| ^ 2 ≤ (w s) ^ 3 := by
    calc |s| ^ 2 ≤ (w s) ^ 2 := h1
      _ = (w s) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (w s) ^ 2 * w s := mul_le_mul_of_nonneg_left (one_le_w s) (sq_nonneg _)
      _ = (w s) ^ 3 := by ring
  calc |s| ^ 3 = |s| * |s| ^ 2 := by ring
    _ ≤ |s| * (w s) ^ 3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg s)

lemma abs_psi_le_sq (s : ℝ) : |psi s| ≤ s ^ 2 := by
  unfold psi
  rw [abs_div, abs_pow, abs_pow, abs_of_pos (w_pos s)]
  rw [div_le_iff₀ (pow_pos (w_pos s) 3)]
  have h1 : |s| ≤ (w s) ^ 3 := by
    calc |s| ≤ w s := abs_le_w s
      _ = w s * 1 ^ 2 := by ring
      _ ≤ w s * (w s) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ zero_le_one (one_le_w s) 2) (w_pos s).le
      _ = (w s) ^ 3 := by ring
  calc |s| ^ 3 = s ^ 2 * |s| := by rw [← sq_abs]; ring
    _ ≤ s ^ 2 * (w s) ^ 3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)

lemma psiDeriv_nonneg (s : ℝ) : 0 ≤ psiDeriv s := by
  unfold psiDeriv
  exact div_nonneg (by positivity) (pow_pos (w_pos s) 5).le

lemma psiDeriv_le_three (s : ℝ) : psiDeriv s ≤ 3 := by
  unfold psiDeriv
  rw [div_le_iff₀ (pow_pos (w_pos s) 5)]
  have h1 : s ^ 2 ≤ (w s) ^ 2 := by rw [w_sq]; linarith
  have h2 : (w s) ^ 2 ≤ (w s) ^ 5 := pow_le_pow_right₀ (one_le_w s) (by norm_num : 2 ≤ 5)
  nlinarith

lemma abs_psiDeriv_le_three (s : ℝ) : |psiDeriv s| ≤ 3 := by
  rw [abs_of_nonneg (psiDeriv_nonneg s)]
  exact psiDeriv_le_three s

lemma psiDeriv_eq_zero_iff (s : ℝ) : psiDeriv s = 0 ↔ s = 0 := by
  unfold psiDeriv
  simp [pow_ne_zero 5 (w_ne_zero s)]

lemma psi_eq_zero_iff (s : ℝ) : psi s = 0 ↔ s = 0 := by
  unfold psi
  simp [pow_ne_zero 3 (w_ne_zero s)]

lemma abs_F_le_two (s : ℝ) : |F s| ≤ 2 := by
  unfold F
  have hw := w_pos s
  have hwsq := w_sq s
  have hpos : 0 ≤ (2 + 3 * s ^ 2) / (w s) ^ 3 := div_nonneg (by positivity) (pow_pos hw 3).le
  have hle : (2 + 3 * s ^ 2) / (w s) ^ 3 ≤ 2 := by
    rw [div_le_iff₀ (pow_pos hw 3)]
    have hsq : (2 + 3 * s ^ 2) ^ 2 ≤ (2 * (w s) ^ 3) ^ 2 := by
      have : (2 * (w s) ^ 3) ^ 2 = 4 * ((w s) ^ 2) ^ 3 := by ring
      rw [this, hwsq]
      nlinarith [sq_nonneg (s ^ 2), sq_nonneg (s ^ 3)]
    nlinarith [pow_pos hw 3]
  rw [abs_le]
  constructor <;> linarith

lemma abs_FDeriv_le_three (s : ℝ) : |FDeriv s| ≤ 3 := by
  unfold FDeriv
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_pow,
    abs_of_pos (w_pos s), div_le_iff₀ (pow_pos (w_pos s) 5)]
  have h1 : |s| ^ 3 ≤ (w s) ^ 3 := pow_le_pow_left₀ (abs_nonneg s) (abs_le_w s) 3
  have h2 : (w s) ^ 3 ≤ (w s) ^ 5 := pow_le_pow_right₀ (one_le_w s) (by norm_num : 3 ≤ 5)
  nlinarith

lemma Psi_nonneg (s : ℝ) : 0 ≤ Psi s := by
  unfold Psi
  have hw := w_pos s
  have h : 0 ≤ (w s - 1) ^ 2 / w s := div_nonneg (sq_nonneg _) hw.le
  have heq : (w s - 1) ^ 2 / w s = w s + (w s)⁻¹ - 2 := by
    field_simp [hw.ne']
    ring
  linarith

lemma Psi_le_cube (s : ℝ) : Psi s ≤ |s| ^ 3 := by
  by_cases hs : s = 0
  · simp [hs, Psi, w]
    norm_num
  have hw := w_pos s
  have hw1 := one_le_w s
  have hwsq := w_sq s
  have hdiff : w s - 1 = s ^ 2 / (w s + 1) := by
    have hne : w s + 1 ≠ 0 := by linarith
    field_simp [hne]
    nlinarith [hwsq]
  have heq : Psi s = (w s - 1) ^ 2 / w s := by
    unfold Psi
    field_simp [hw.ne']
    ring
  rw [heq, hdiff]
  have hden : 4 * |s| ≤ w s * (w s + 1) ^ 2 := by
    have h4 : 4 ≤ (w s + 1) ^ 2 := by nlinarith
    have habs : |s| ≤ w s := abs_le_w s
    nlinarith [abs_nonneg s]
  have hnum : (s ^ 2 / (w s + 1)) ^ 2 / w s = s ^ 4 / (w s * (w s + 1) ^ 2) := by
    field_simp [hw.ne', (by linarith : w s + 1 ≠ 0)]
  rw [hnum]
  have hpos_den : 0 < w s * (w s + 1) ^ 2 := by positivity
  rw [div_le_iff₀ hpos_den]
  have hs4 : s ^ 4 = |s| ^ 3 * |s| := by
    have : |s| ^ 4 = s ^ 4 := by
      calc |s| ^ 4 = (|s| ^ 2) ^ 2 := by ring
        _ = (s ^ 2) ^ 2 := by rw [sq_abs]
        _ = s ^ 4 := by ring
    linarith [show |s| ^ 4 = |s| ^ 3 * |s| by ring]
  rw [hs4]
  have habs_pos : 0 < |s| := abs_pos.mpr hs
  nlinarith [pow_nonneg (abs_nonneg s) 3]

/-! ### Section 2: Test functions, `coordDeriv`, and integration by parts -/

lemma isTest_continuous {φ : Space → ℝ} (hφ : IsTest φ) : Continuous φ :=
  hφ.1.continuous

lemma isTest_exists_bound {φ : Space → ℝ} (hφ : IsTest φ) : ∃ C : ℝ, ∀ x, |φ x| ≤ C := by
  obtain ⟨C, hC⟩ := (isTest_continuous hφ).bounded_above_of_compact_support hφ.2
  exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩

lemma isTest_memLp {φ : Space → ℝ} (hφ : IsTest φ) (p : ℝ≥0∞) : MemLp φ p volume := by
  obtain ⟨C, hC⟩ := isTest_exists_bound hφ
  exact hφ.2.memLp_of_bound (isTest_continuous hφ).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

lemma hasCompactSupport_coordDeriv {h : Space → ℝ} (hsupp : HasCompactSupport h) (i : Fin 3) :
    HasCompactSupport (coordDeriv i h) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
  intro x hx
  have hsub : x ∈ tsupport (fderiv ℝ h) := by
    by_contra hx'
    rw [notMem_tsupport_iff_eventuallyEq] at hx'
    have h0 : fderiv ℝ h x = 0 := hx'.eq_of_nhds
    apply hx
    simp [OMA.S_arxiv_2603_16658.coordDeriv, h0]
  exact tsupport_fderiv_subset ℝ hsub

lemma isTest_coordDeriv {φ : Space → ℝ} (hφ : IsTest φ) (i : Fin 3) :
    IsTest (coordDeriv i φ) := by
  constructor
  · have hfd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp hfd
  · exact hasCompactSupport_coordDeriv hφ.2 i

lemma isTest_mul_left {f φ : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hφ : IsTest φ) :
    IsTest (fun x => f x * φ x) :=
  ⟨hf.mul hφ.1, hφ.2.mul_left⟩

lemma isTest_comp_sub_left {φ : Space → ℝ} (hφ : IsTest φ) (x : Space) :
    IsTest (fun y => φ (x - y)) := by
  constructor
  · exact hφ.1.comp (contDiff_const.sub contDiff_id)
  · exact hφ.2.comp_homeomorph (Homeomorph.subLeft x)

lemma coordDeriv_mul {f g : Space → ℝ} {x : Space} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv i (fun y => f y * g y) x = coordDeriv i f x * g x + f x * coordDeriv i g x := by
  unfold coordDeriv
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [h.fderiv]
  simp [mul_comm, add_comm]

lemma coordDeriv_comp_real {α : ℝ → ℝ} {f : Space → ℝ} {α' : ℝ} {x : Space} (i : Fin 3)
    (hα : HasDerivAt α α' (f x)) (hf : DifferentiableAt ℝ f x) :
    coordDeriv i (fun y => α (f y)) x = α' * coordDeriv i f x := by
  unfold coordDeriv
  have h : HasFDerivAt (fun y => α (f y))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) α' ∘L fderiv ℝ f x) x :=
    hα.hasFDerivAt.comp x hf.hasFDerivAt
  rw [h.fderiv]
  simp [mul_comm]

lemma coordDeriv_sub_left {φ : Space → ℝ} (i : Fin 3) {x y : Space}
    (hφ : DifferentiableAt ℝ φ (x - y)) :
    coordDeriv i (fun z => φ (x - z)) y = -coordDeriv i φ (x - y) := by
  unfold coordDeriv
  have hsub : HasFDerivAt (fun z : Space => x - z) (-(ContinuousLinearMap.id ℝ Space)) y := by
    simpa using (hasFDerivAt_const x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
  have h : HasFDerivAt (fun z => φ (x - z))
      (fderiv ℝ φ (x - y) ∘L (-(ContinuousLinearMap.id ℝ Space))) y :=
    hφ.hasFDerivAt.comp y hsub
  rw [h.fderiv]
  simp

lemma continuous_coordDeriv {h : Space → ℝ} (hh : ContDiff ℝ 1 h) (i : Fin 3) :
    Continuous (coordDeriv i h) := by
  have h1 : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous).comp h1

lemma integral_coordDeriv_eq_zero {h : Space → ℝ} (hh : ContDiff ℝ 1 h)
    (hsupp : HasCompactSupport h) (i : Fin 3) :
    ∫ x, coordDeriv i h x = 0 := by
  have hcd_cont : Continuous (coordDeriv i h) := continuous_coordDeriv hh i
  have hcd_supp : HasCompactSupport (coordDeriv i h) := hasCompactSupport_coordDeriv hsupp i
  have hcd_int : Integrable (coordDeriv i h) volume :=
    hcd_cont.integrable_of_hasCompactSupport hcd_supp
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have h1 : ∫ x, coordDeriv i h x = ∫ p : ℝ × (Fin 2 → ℝ), coordDeriv i h (e.symm p) := by
    rw [← hmp.symm.integral_comp']
  rw [h1]
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => coordDeriv i h (e.symm p))
      (volume.prod volume) := by
    have hcomp : Integrable (coordDeriv i h ∘ e.symm) volume :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hcd_int
    exact hcomp
  change ∫ p : ℝ × (Fin 2 → ℝ), coordDeriv i h (e.symm p) ∂(volume.prod volume) = 0
  rw [integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  let g : ℝ → ℝ := fun s => h (e.symm (s, y))
  let g' : ℝ → ℝ := fun s => coordDeriv i h (e.symm (s, y))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ => e.symm (t, y)) (Pi.single i (1 : ℝ)) s := by
      have hfun : (fun t : ℝ => e.symm (t, y)) = fun t => e.symm (0, y) + t • Pi.single i (1 : ℝ) := by
        ext t j
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        by_cases hj : j = i
        · subst hj
          simp [Fin.insertNth_apply_same]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [Fin.insertNth_apply_succAbove]
      rw [hfun]
      have hadd := (hasDerivAt_const s (e.symm (0, y))).add
        ((hasDerivAt_id s).smul_const (Pi.single i (1 : ℝ)))
      simpa [Pi.add_def] using hadd
    have hdiff := (hh.differentiable (by simp) (e.symm (s, y))).hasFDerivAt
    exact hdiff.comp_hasDerivAt s hlin
  have hg_supp : HasCompactSupport g := by
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : Space)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro s hs
    have hmem : e.symm (s, y) ∈ tsupport h := subset_tsupport h hs
    have hball : ‖e.symm (s, y)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have hs_le : |s| ≤ R := by
      have hcoord : ‖e.symm (s, y) i‖ ≤ ‖e.symm (s, y)‖ := norm_le_pi_norm (e.symm (s, y)) i
      have heval : e.symm (s, y) i = s := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [heval, Real.norm_eq_abs] at hcoord
      exact hcoord.trans hball
    exact Set.mem_Icc.mpr (abs_le.mp hs_le)
  have hg'_int : Integrable g' volume := by
    have hcont : Continuous g' := by
      refine hcd_cont.comp ?_
      refine continuous_pi fun j => ?_
      change Continuous (fun s : ℝ => i.insertNth (α := fun _ : Fin 3 => ℝ) s y j)
      by_cases hj : j = i
      · subst hj
        simp only [Fin.insertNth_apply_same]
        exact continuous_id
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simpa [Fin.insertNth_apply_succAbove] using continuous_const
    have hsupp' : HasCompactSupport g' := by
      obtain ⟨R, hR⟩ := hcd_supp.isBounded.subset_closedBall (0 : Space)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro s hs
      have hmem : e.symm (s, y) ∈ tsupport (coordDeriv i h) := subset_tsupport _ hs
      have hball : ‖e.symm (s, y)‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have hs_le : |s| ≤ R := by
        have hcoord : ‖e.symm (s, y) i‖ ≤ ‖e.symm (s, y)‖ := norm_le_pi_norm (e.symm (s, y)) i
        have heval : e.symm (s, y) i = s := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [heval, Real.norm_eq_abs] at hcoord
        exact hcoord.trans hball
      exact Set.mem_Icc.mpr (abs_le.mp hs_le)
    exact hcont.integrable_of_hasCompactSupport hsupp'
  have htend_top : Tendsto g atTop (nhds 0) :=
    tendsto_nhds_of_eventually_eq (by
      obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : ℝ)
      filter_upwards [eventually_gt_atTop R] with s hs
      by_contra hne
      have hmem : s ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g hne)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      linarith [le_abs_self s])
  have htend_bot : Tendsto g atBot (nhds 0) :=
    tendsto_nhds_of_eventually_eq (by
      obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : ℝ)
      filter_upwards [eventually_lt_atBot (-R)] with s hs
      by_contra hne
      have hmem : s ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g hne)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      linarith [neg_le_abs s])
  have hres := integral_of_hasDerivAt_of_tendsto hg_deriv hg'_int htend_bot htend_top
  simpa using hres

lemma integral_mul_coordDeriv_eq_neg {f φ : Space → ℝ} (hf : ContDiff ℝ 1 f) (hφ : IsTest φ)
    (i : Fin 3) :
    ∫ x, f x * coordDeriv i φ x = -(∫ x, coordDeriv i f x * φ x) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have h0 : ∫ x, coordDeriv i (fun y => f y * φ y) x = 0 :=
    integral_coordDeriv_eq_zero (hf.mul hφ1) hφ.2.mul_left i
  have h1 : (fun x => coordDeriv i (fun y => f y * φ y) x) =
      fun x => coordDeriv i f x * φ x + f x * coordDeriv i φ x := by
    ext x
    exact coordDeriv_mul i (hf.differentiable (by simp) x) (hφ1.differentiable (by simp) x)
  rw [h1] at h0
  have hint1 : Integrable (fun x => coordDeriv i f x * φ x) volume :=
    ((continuous_coordDeriv hf i).mul (isTest_continuous hφ)).integrable_of_hasCompactSupport
      hφ.2.mul_left
  have hint2 : Integrable (fun x => f x * coordDeriv i φ x) volume :=
    (hf.continuous.mul (isTest_continuous (isTest_coordDeriv hφ i))).integrable_of_hasCompactSupport
      (isTest_coordDeriv hφ i).2.mul_left
  rw [integral_add hint1 hint2] at h0
  linarith

/-! ### Section 3: Mollification -/

noncomputable def mollBump (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (n : ℝ) + 1 < 2 * ((n : ℝ) + 1) := by linarith
    exact one_div_lt_one_div_of_lt hpos h1

noncomputable def rho (n : ℕ) : Space → ℝ := (mollBump n).normed volume

lemma isTest_rho (n : ℕ) : IsTest (rho n) :=
  ⟨(mollBump n).contDiff_normed, (mollBump n).hasCompactSupport_normed⟩

lemma rho_nonneg (n : ℕ) (x : Space) : 0 ≤ rho n x :=
  (mollBump n).nonneg_normed x

lemma integral_rho (n : ℕ) : ∫ x, rho n x = 1 :=
  (mollBump n).integral_normed

lemma rho_eq_zero_of_norm_ge (n : ℕ) {x : Space} (hx : 1 / ((n : ℝ) + 1) ≤ ‖x‖) :
    rho n x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (rho n) := hne
  rw [rho, ContDiffBump.support_normed_eq] at hmem
  simp only [mollBump, Metric.mem_ball, dist_zero_right] at hmem
  linarith

noncomputable def mollify (n : ℕ) (f : Space → ℝ) : Space → ℝ :=
  convolution f (rho n) (ContinuousLinearMap.mul ℝ ℝ) volume

lemma mollify_eq_integral (n : ℕ) (f : Space → ℝ) (x : Space) :
    mollify n f x = ∫ y, f y * rho n (x - y) := by
  simp [mollify, convolution_def]

lemma mollify_eq_integral_swap (n : ℕ) (f : Space → ℝ) (x : Space) :
    mollify n f x = ∫ z, f (x - z) * rho n z := by
  simp [mollify, convolution_eq_swap]

lemma contDiff_mollify (n : ℕ) {f : Space → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mollify n f) :=
  (isTest_rho n).2.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf (isTest_rho n).1

lemma coordDeriv_mollify (n : ℕ) {f : Space → ℝ} (hf : LocallyIntegrable f volume)
    (i : Fin 3) (x : Space) :
    coordDeriv i (mollify n f) x = ∫ y, f y * coordDeriv i (rho n) (x - y) := by
  have hrho1 : ContDiff ℝ 1 (rho n) := (isTest_rho n).1.of_le (by simp)
  have hfd := (isTest_rho n).2.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
    hrho1 x
  unfold coordDeriv mollify
  rw [hfd.fderiv]
  simp only [convolution_def, ContinuousLinearMap.precompR_apply]
  have hint : Integrable (fun y => (ContinuousLinearMap.precompR Space
      (ContinuousLinearMap.mul ℝ ℝ) (f y)) (fderiv ℝ (rho n) (x - y))) volume := by
    have hcont : Continuous (fderiv ℝ (rho n)) := hrho1.continuous_fderiv (by simp)
    have hsupp : HasCompactSupport (fderiv ℝ (rho n)) :=
      HasCompactSupport.of_support_subset_isCompact (isTest_rho n).2
        (subset_trans (subset_tsupport _) (tsupport_fderiv_subset ℝ))
    exact (hsupp.convolutionExists_right
      (ContinuousLinearMap.precompR Space (ContinuousLinearMap.mul ℝ ℝ)) hf hcont) x
  have heval := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).integral_comp_comm hint
  simpa [ContinuousLinearMap.apply_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.mul_apply'] using heval.symm

lemma coordDeriv_mollify_of_weakDeriv (n : ℕ) {f g : Space → ℝ}
    (hf : LocallyIntegrable f volume) (i : Fin 3)
    (hweak : ∀ φ : Space → ℝ, IsTest φ →
      (∫ x, f x * coordDeriv i φ x) = -(∫ x, g x * φ x))
    (x : Space) :
    coordDeriv i (mollify n f) x = mollify n g x := by
  rw [coordDeriv_mollify n hf i x, mollify_eq_integral n g x]
  let φ : Space → ℝ := fun y => rho n (x - y)
  have hφ : IsTest φ := isTest_comp_sub_left (isTest_rho n) x
  have hrho1 : ContDiff ℝ 1 (rho n) := (isTest_rho n).1.of_le (by simp)
  have hcd : ∀ y, coordDeriv i φ y = -coordDeriv i (rho n) (x - y) := fun y =>
    coordDeriv_sub_left i (hrho1.differentiable (by simp) (x - y))
  have hw := hweak φ hφ
  have h1 : (fun y => f y * coordDeriv i φ y) = fun y => -(f y * coordDeriv i (rho n) (x - y)) := by
    ext y
    rw [hcd y]
    ring
  rw [h1, integral_neg] at hw
  linarith

lemma mollify_sub (n : ℕ) {f h : Space → ℝ}
    (hf : LocallyIntegrable f volume) (hh : LocallyIntegrable h volume) (x : Space) :
    mollify n (f - h) x = mollify n f x - mollify n h x := by
  have hintf : Integrable (fun y => f y * rho n (x - y)) volume := by
    have hex := (isTest_rho n).2.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf
      (isTest_continuous (isTest_rho n)) x
    simpa [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using hex
  have hinth : Integrable (fun y => h y * rho n (x - y)) volume := by
    have hex := (isTest_rho n).2.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hh
      (isTest_continuous (isTest_rho n)) x
    simpa [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using hex
  simp only [mollify_eq_integral, Pi.sub_apply, sub_mul]
  exact integral_sub hintf hinth

lemma eLpNorm_mollify_le (n : ℕ) {p : ℝ} (hp : 1 < p) {f : Space → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (mollify n f) (ENNReal.ofReal p) volume ≤ eLpNorm f (ENNReal.ofReal p) volume := by
  let f' : Space → ℝ := hf.aestronglyMeasurable.mk f
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_meas : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmoll_eq : mollify n f = mollify n f' := by
    ext x
    simp only [mollify_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hff'] with y hy
    rw [hy]
  rw [hmoll_eq, eLpNorm_congr_ae hff']
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    have hpm : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    dsimp [q]
    field_simp [hp0.ne', hpm]
    ring
  have hrho_meas : Measurable (fun z => ENNReal.ofReal (rho n z)) :=
    ENNReal.measurable_ofReal.comp (isTest_continuous (isTest_rho n)).measurable
  have hrho_lint : ∫⁻ z, ENNReal.ofReal (rho n z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((isTest_continuous (isTest_rho n)).integrable_of_hasCompactSupport (isTest_rho n).2)
      (Filter.Eventually.of_forall (rho_nonneg n)), integral_rho n, ENNReal.ofReal_one]
  let ν : Measure Space := volume.withDensity (fun z => ENNReal.ofReal (rho n z))
  have hν_univ : ν Set.univ = 1 := by
    simp [ν, withDensity_apply, hrho_lint]
  have hpoint : ∀ x : Space,
      ‖mollify n f' x‖ₑ ^ p ≤ ∫⁻ z, ‖f' (x - z)‖ₑ ^ p * ENNReal.ofReal (rho n z) := by
    intro x
    rw [mollify_eq_integral_swap]
    have hsub_meas : Measurable (fun z => ‖f' (x - z)‖ₑ) :=
      (hf'_meas.comp (measurable_const.sub measurable_id)).enorm
    have h1 : ‖∫ z, f' (x - z) * rho n z‖ₑ ≤ ∫⁻ z, ‖f' (x - z) * rho n z‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    have h2 : ∫⁻ z, ‖f' (x - z) * rho n z‖ₑ = ∫⁻ z, ‖f' (x - z)‖ₑ ∂ν := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hrho_meas hsub_meas]
      refine lintegral_congr fun z => ?_
      simp only [Pi.mul_apply, enorm_mul, Real.enorm_eq_ofReal (rho_nonneg n z), mul_comm]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hsub_meas.aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    have h3 : ∫⁻ z, ‖f' (x - z)‖ₑ ∂ν ≤ (∫⁻ z, ‖f' (x - z)‖ₑ ^ p ∂ν) ^ (1 / p) := by
      simpa [hν_univ] using hholder
    have h4 : ‖∫ z, f' (x - z) * rho n z‖ₑ ≤ (∫⁻ z, ‖f' (x - z)‖ₑ ^ p ∂ν) ^ (1 / p) :=
      h1.trans (h2.le.trans h3)
    have h5 : ‖∫ z, f' (x - z) * rho n z‖ₑ ^ p ≤
        ((∫⁻ z, ‖f' (x - z)‖ₑ ^ p ∂ν) ^ (1 / p)) ^ p :=
      ENNReal.rpow_le_rpow h4 hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h5
    refine h5.trans_eq ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ hrho_meas (hsub_meas.pow_const p)]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply, mul_comm]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top, hp_toReal]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ x, ‖mollify n f' x‖ₑ ^ p
      ≤ ∫⁻ x, ∫⁻ z, ‖f' (x - z)‖ₑ ^ p * ENNReal.ofReal (rho n z) :=
        lintegral_mono hpoint
    _ = ∫⁻ z, ∫⁻ x, ‖f' (x - z)‖ₑ ^ p * ENNReal.ofReal (rho n z) := by
        refine lintegral_lintegral_swap ?_
        have hsub : Measurable (fun q : Space × Space => ‖f' (q.1 - q.2)‖ₑ ^ p) :=
          ((hf'_meas.comp measurable_sub).enorm).pow_const p
        have hrho2 : Measurable (fun q : Space × Space => ENNReal.ofReal (rho n q.2)) :=
          hrho_meas.comp measurable_snd
        exact (hsub.mul hrho2).aemeasurable
    _ = ∫⁻ z, (∫⁻ x, ‖f' (x - z)‖ₑ ^ p) * ENNReal.ofReal (rho n z) := by
        refine lintegral_congr fun z => ?_
        exact lintegral_mul_const _
          (((hf'_meas.comp (measurable_id.sub measurable_const)).enorm).pow_const p)
    _ = ∫⁻ z, (∫⁻ x, ‖f' x‖ₑ ^ p) * ENNReal.ofReal (rho n z) := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_sub_right_eq_self (fun x => ‖f' x‖ₑ ^ p) z]
    _ = (∫⁻ x, ‖f' x‖ₑ ^ p) * ∫⁻ z, ENNReal.ofReal (rho n z) := by
        rw [lintegral_const_mul _ hrho_meas]
    _ = ∫⁻ x, ‖f' x‖ₑ ^ p := by rw [hrho_lint, mul_one]

lemma memLp_mollify (n : ℕ) {p : ℝ} (hp : 1 < p) {f : Space → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (mollify n f) (ENNReal.ofReal p) volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hcont : Continuous (mollify n f) :=
    (contDiff_mollify n (hf.locallyIntegrable hp1)).continuous
  refine ⟨hcont.aestronglyMeasurable, lt_of_le_of_lt (eLpNorm_mollify_le n hp hf) hf.2⟩

lemma tendsto_eLpNorm_mollify {p : ℝ} (hp : 1 < p) {f : Space → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto (fun n => eLpNorm (mollify n f - f) (ENNReal.ofReal p) volume) atTop (nhds 0) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := by
    intro h0
    have := ENNReal.div_eq_zero_iff.mp h0
    rcases this with h | h
    · exact hε.ne' h
    · exact absurd h (by norm_num)
  obtain ⟨h, hh_supp, hh_close, hh_cont, hh_lp⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hp_ne_top hε3
  obtain ⟨R, hR⟩ := hh_supp.isBounded.subset_closedBall (0 : Space)
  have hR_nonneg : 0 ≤ max R 0 := le_max_right R 0
  let B : Set Space := Metric.closedBall (0 : Space) (max R 0 + 1)
  have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
  have huc : UniformContinuous h := hh_supp.uniformContinuous_of_continuous hh_cont
  have hvol_pos : (0 : ℝ) < (volume B).toReal + 1 := by positivity
  have hε3_pos : (0 : ℝ≥0∞) < ε / 3 := pos_iff_ne_zero.mpr hε3
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧
      ENNReal.ofReal δ * (volume B) ^ (1 / p) ≤ ε / 3 := by
    by_cases hε_top : ε / 3 = ⊤
    · refine ⟨1, zero_lt_one, by rw [hε_top]; exact le_top⟩
    · have hfin : 0 < (ε / 3).toReal := ENNReal.toReal_pos hε3 hε_top
      let M : ℝ := ((volume B) ^ (1 / p)).toReal + 1
      have hM_pos : 0 < M := by positivity
      refine ⟨(ε / 3).toReal / M, div_pos hfin hM_pos, ?_⟩
      have hB_pow_ne_top : (volume B) ^ (1 / p) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hB_fin.ne
      rw [← ENNReal.ofReal_toReal hB_pow_ne_top, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_toReal hε_top]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : ((volume B) ^ (1 / p)).toReal ≤ M := by dsimp [M]; linarith
      have hcalc : (ε / 3).toReal / M * ((volume B) ^ (1 / p)).toReal ≤ (ε / 3).toReal :=
        calc (ε / 3).toReal / M * ((volume B) ^ (1 / p)).toReal
            ≤ (ε / 3).toReal / M * M := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (ε / 3).toReal := div_mul_cancel₀ _ hM_pos.ne'
      rw [ENNReal.toReal_ofReal hfin.le]
      exact hcalc
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc δ hδ_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  refine ⟨N, fun n hn => ?_⟩
  have hn_lt : 1 / ((n : ℝ) + 1) < η := by
    have h1 : 1 / η < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h2 : 1 < η * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ hη_pos).mp h1
      linarith
    linarith
  have hpoint_h : ∀ x : Space, |mollify n h x - h x| ≤ δ := by
    intro x
    rw [mollify_eq_integral_swap]
    have hsub_eq : (∫ z, h (x - z) * rho n z) - h x =
        ∫ z, (h (x - z) - h x) * rho n z := by
      have hint1 : Integrable (fun z => h (x - z) * rho n z) volume := by
        have hcont : Continuous (fun z => h (x - z) * rho n z) :=
          (hh_cont.comp (continuous_const.sub continuous_id)).mul (isTest_continuous (isTest_rho n))
        exact hcont.integrable_of_hasCompactSupport (isTest_rho n).2.mul_left
      have hint2 : Integrable (fun z => h x * rho n z) volume :=
        ((isTest_continuous (isTest_rho n)).integrable_of_hasCompactSupport (isTest_rho n).2).const_mul (h x)
      have h2 : ∫ z, (h (x - z) - h x) * rho n z =
          (∫ z, h (x - z) * rho n z) - ∫ z, h x * rho n z := by
        simp_rw [sub_mul]
        exact integral_sub hint1 hint2
      rw [h2, integral_const_mul, integral_rho n, mul_one]
    rw [hsub_eq]
    calc |∫ z, (h (x - z) - h x) * rho n z|
        ≤ ∫ z, |(h (x - z) - h x) * rho n z| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun z => (h (x - z) - h x) * rho n z)
      _ ≤ ∫ z, δ * rho n z := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
            (((isTest_continuous (isTest_rho n)).integrable_of_hasCompactSupport (isTest_rho n).2).const_mul δ)
            (Filter.Eventually.of_forall fun z => ?_)
          change |(h (x - z) - h x) * rho n z| ≤ δ * rho n z
          by_cases hz : 1 / ((n : ℝ) + 1) ≤ ‖z‖
          · rw [rho_eq_zero_of_norm_ge n hz]
            simp
          · push Not at hz
            rw [abs_mul, abs_of_nonneg (rho_nonneg n z)]
            refine mul_le_mul_of_nonneg_right ?_ (rho_nonneg n z)
            have hdist : dist (x - z) x < η := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hz.trans hn_lt
            have hlt : |h (x - z) - h x| < δ := by
              simpa [Real.dist_eq] using hη hdist
            exact hlt.le
      _ = δ := by rw [integral_const_mul, integral_rho n, mul_one]
  have hzero_outside : ∀ x : Space, x ∉ B → mollify n h x - h x = 0 := by
    intro x hx
    have hx_gt : max R 0 + 1 < ‖x‖ := by
      simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
    have hhx : h x = 0 := by
      by_contra hne
      have hmem := hR (subset_tsupport h hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      linarith [le_max_left R 0]
    have hmollx : mollify n h x = 0 := by
      rw [mollify_eq_integral_swap]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
      change h (x - z) * rho n z = 0
      by_cases hz : 1 / ((n : ℝ) + 1) ≤ ‖z‖
      · rw [rho_eq_zero_of_norm_ge n hz, mul_zero]
      · push Not at hz
        have hxz : R < ‖x - z‖ := by
          have hz1 : ‖z‖ ≤ 1 := by
            have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            linarith
          have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
            simpa [sub_add_cancel] using norm_add_le (x - z) z
          linarith [le_max_left R 0]
        have hhxz : h (x - z) = 0 := by
          by_contra hne
          have hmem := hR (subset_tsupport h hne)
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          linarith
        rw [hhxz, zero_mul]
    rw [hmollx, hhx, sub_zero]
  have heLp_h : eLpNorm (mollify n h - h) (ENNReal.ofReal p) volume ≤ ε / 3 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top, ENNReal.toReal_ofReal hp0.le]
    have hmono : ∫⁻ x, ‖(mollify n h - h) x‖ₑ ^ p ≤
        ∫⁻ x, B.indicator (fun _ => ENNReal.ofReal δ ^ p) x := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx, Pi.sub_apply]
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hpoint_h x)
      · simp only [Set.indicator_of_notMem hx, Pi.sub_apply, hzero_outside x hx, enorm_zero,
          ENNReal.zero_rpow_of_pos hp0, le_rfl]
    calc (∫⁻ x, ‖(mollify n h - h) x‖ₑ ^ p) ^ (1 / p)
        ≤ (∫⁻ x, B.indicator (fun _ => ENNReal.ofReal δ ^ p) x) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hmono (by positivity)
      _ = (ENNReal.ofReal δ ^ p * volume B) ^ (1 / p) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ = ENNReal.ofReal δ * (volume B) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ ε / 3 := hδ_le
  have hsplit : mollify n f - f = mollify n (f - h) + (mollify n h - h) + (h - f) := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [mollify_sub n (hf.locallyIntegrable hp1) (hh_lp.locallyIntegrable hp1) x]
    ring
  rw [hsplit]
  have hm1 : AEStronglyMeasurable (mollify n (f - h)) volume :=
    (memLp_mollify n hp (hf.sub hh_lp)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (mollify n h - h) volume :=
    ((memLp_mollify n hp hh_lp).sub hh_lp).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (h - f) volume := (hh_lp.sub hf).aestronglyMeasurable
  have htri1 := eLpNorm_add_le (hm1.add hm2) hm3 hp1
  have htri2 := eLpNorm_add_le hm1 hm2 hp1
  have hfh : eLpNorm (mollify n (f - h)) (ENNReal.ofReal p) volume ≤ ε / 3 :=
    (eLpNorm_mollify_le n hp (hf.sub hh_lp)).trans hh_close
  have hhf : eLpNorm (h - f) (ENNReal.ofReal p) volume ≤ ε / 3 := by
    have : h - f = -(f - h) := by ext x; simp
    rw [this, eLpNorm_neg]
    exact hh_close
  calc eLpNorm (mollify n (f - h) + (mollify n h - h) + (h - f)) (ENNReal.ofReal p) volume
      ≤ eLpNorm (mollify n (f - h) + (mollify n h - h)) (ENNReal.ofReal p) volume +
          eLpNorm (h - f) (ENNReal.ofReal p) volume := htri1
    _ ≤ (eLpNorm (mollify n (f - h)) (ENNReal.ofReal p) volume +
          eLpNorm (mollify n h - h) (ENNReal.ofReal p) volume) +
          eLpNorm (h - f) (ENNReal.ofReal p) volume := add_le_add_left htri2 _
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add (add_le_add hfh heLp_h) hhf
    _ = ε := by
        rw [add_assoc, ← ENNReal.add_div, ← ENNReal.add_div]
        have h3 : ε + (ε + ε) = 3 * ε := by ring
        rw [h3, ENNReal.mul_div_right_comm, ENNReal.div_self (by norm_num) (by norm_num), one_mul]

/-! ### Section 4: Smooth cutoff `chi R` and ball volume -/

noncomputable def chiBump : ContDiffBump (0 : Space) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def chi (R : ℝ) (x : Space) : ℝ := chiBump (R⁻¹ • x)

lemma isTest_chi {R : ℝ} (hR : 0 < R) : IsTest (chi R) := by
  constructor
  · have hlin : ContDiff ℝ ∞ (fun x : Space => R⁻¹ • x) :=
      (R⁻¹ • ContinuousLinearMap.id ℝ Space).contDiff
    exact chiBump.contDiff.comp hlin
  · exact chiBump.hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero (R⁻¹) (inv_ne_zero hR.ne'))

lemma chi_nonneg (R : ℝ) (x : Space) : 0 ≤ chi R x := chiBump.nonneg

lemma chi_le_one (R : ℝ) (x : Space) : chi R x ≤ 1 := chiBump.le_one

lemma chi_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : Space} (hx : ‖x‖ ≤ R) :
    chi R x = 1 := by
  refine chiBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  change R⁻¹ * ‖x‖ ≤ 1
  rwa [inv_mul_le_iff₀ hR, mul_one]

lemma chi_eq_zero_of_norm_ge {R : ℝ} (hR : 0 < R) {x : Space} (hx : 2 * R ≤ ‖x‖) :
    chi R x = 0 := by
  refine chiBump.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  change 2 ≤ R⁻¹ * ‖x‖
  rwa [le_inv_mul_iff₀ hR, mul_comm]

lemma coordDeriv_chi_eq (R : ℝ) (i : Fin 3) (x : Space) :
    coordDeriv i (chi R) x = R⁻¹ * coordDeriv i chiBump (R⁻¹ • x) := by
  unfold coordDeriv chi
  have hlin : HasFDerivAt (fun y : Space => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ Space) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹
  have hb1 : ContDiff ℝ 1 (chiBump : Space → ℝ) := chiBump.contDiff
  have hb : DifferentiableAt ℝ (chiBump : Space → ℝ) (R⁻¹ • x) :=
    hb1.differentiable (by simp) (R⁻¹ • x)
  have h : HasFDerivAt (fun y : Space => (chiBump : Space → ℝ) (R⁻¹ • y))
      (fderiv ℝ (chiBump : Space → ℝ) (R⁻¹ • x) ∘L (R⁻¹ • ContinuousLinearMap.id ℝ Space)) x :=
    hb.hasFDerivAt.comp x hlin
  rw [h.fderiv]
  simp [smul_eq_mul]

lemma coordDeriv_chi_eq_zero_of_norm_lt {R : ℝ} (hR : 0 < R) (i : Fin 3) {x : Space}
    (hx : ‖x‖ < R) : coordDeriv i (chi R) x = 0 := by
  have hx' : x ∈ Metric.ball (0 : Space) R := by
    simpa [Metric.mem_ball, dist_zero_right] using hx
  have hev : chi R =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    exact chi_eq_one_of_norm_le hR (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy))
  unfold coordDeriv
  rw [hev.fderiv_eq]
  simp

lemma coordDeriv_chi_eq_zero_of_norm_gt {R : ℝ} (hR : 0 < R) (i : Fin 3) {x : Space}
    (hx : 2 * R < ‖x‖) : coordDeriv i (chi R) x = 0 := by
  have hopen : IsOpen {y : Space | 2 * R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : chi R =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact chi_eq_zero_of_norm_ge hR (le_of_lt hy)
  unfold coordDeriv
  rw [hev.fderiv_eq]
  simp

lemma exists_coordDeriv_chi_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ (i : Fin 3) (x : Space),
      |coordDeriv i (chi R) x| ≤ C / R := by
  have hbd : ∀ i : Fin 3, ∃ C : ℝ, ∀ y : Space, |coordDeriv i chiBump y| ≤ C := fun i =>
    isTest_exists_bound (isTest_coordDeriv ⟨chiBump.contDiff, chiBump.hasCompactSupport⟩ i)
  choose C hC using hbd
  refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty C), le_max_left _ _, ?_⟩
  intro R hR i x
  rw [coordDeriv_chi_eq R i x, abs_mul, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hR.le
  exact (hC i (R⁻¹ • x)).trans ((Finset.le_sup' C (Finset.mem_univ i)).trans (le_max_right _ _))

lemma volume_closedBall_space (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : Space) r) = ENNReal.ofReal ((2 * r) ^ 3) := by
  have hset : Metric.closedBall (0 : Space) r = Set.univ.pi (fun _ : Fin 3 => Set.Icc (-r) r) := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr,
      Real.norm_eq_abs, abs_le, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  rw [hset, volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

lemma volume_univ_space : volume (Set.univ : Set Space) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc => ?_
  have hne : c ≠ ⊤ := hc.ne
  obtain ⟨r, hr⟩ := exists_nat_gt (max c.toReal 1)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := le_of_lt ((le_max_right c.toReal 1).trans_lt hr)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hle : c.toReal < (2 * (r : ℝ)) ^ 3 := by
    have hc_lt : c.toReal < (r : ℝ) := (le_max_left c.toReal 1).trans_lt hr
    have hpow : (r : ℝ) ≤ (2 * (r : ℝ)) ^ 3 := by
      have hsq : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hlt : c < ENNReal.ofReal ((2 * (r : ℝ)) ^ 3) := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hle
  rw [← volume_closedBall_space (r : ℝ) hr_pos.le] at hlt
  exact hlt.trans_le (measure_mono (Set.subset_univ _))

/-! ### Section 5: Limit helpers and main proof -/

lemma holderTriple_ofReal {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : p⁻¹ + q⁻¹ = r⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_add (by positivity) (by positivity), h]

lemma holderTriple_two_two_one : ENNReal.HolderTriple 2 2 1 := by
  simpa using holderTriple_ofReal (p := 2) (q := 2) (r := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma holderTriple_six_six_three : ENNReal.HolderTriple 6 6 3 := by
  simpa using holderTriple_ofReal (p := 6) (q := 6) (r := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma holderTriple_three_six_two : ENNReal.HolderTriple 3 6 2 := by
  simpa using holderTriple_ofReal (p := 3) (q := 6) (r := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma holderTriple_six_three_two : ENNReal.HolderTriple 6 3 2 := by
  simpa using holderTriple_ofReal (p := 6) (q := 3) (r := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma holderTriple_six_sixfifths_one : ENNReal.HolderTriple 6 (6 / 5) 1 := by
  have h := holderTriple_ofReal (p := 6) (q := 6 / 5) (r := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hq : ENNReal.ofReal (6 / 5 : ℝ) = (6 : ℝ≥0∞) / 5 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  simpa [hq] using h

lemma holderTriple_three_threehalves_one : ENNReal.HolderTriple 3 (3 / 2) 1 := by
  have h := holderTriple_ofReal (p := 3) (q := 3 / 2) (r := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hq : ENNReal.ofReal (3 / 2 : ℝ) = (3 : ℝ≥0∞) / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  simpa [hq] using h

lemma integrable_memLp_six_mul_isTest {f φ : Space → ℝ} (hf : MemLp f 6 volume) (hφ : IsTest φ) :
    Integrable (fun x => f x * φ x) volume := by
  have : ENNReal.HolderTriple 6 (6 / 5) 1 := holderTriple_six_sixfifths_one
  exact hf.integrable_mul (isTest_memLp hφ (6 / 5))

lemma integrable_memLp_two_mul_isTest {f φ : Space → ℝ} (hf : MemLp f 2 volume) (hφ : IsTest φ) :
    Integrable (fun x => f x * φ x) volume := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  exact hf.integrable_mul (isTest_memLp hφ 2)

lemma memLp_two_of_memLp_six_mul_isTest {f φ : Space → ℝ} (hf : MemLp f 6 volume) (hφ : IsTest φ) :
    MemLp (fun x => f x * φ x) 2 volume := by
  have : ENNReal.HolderTriple 3 6 2 := holderTriple_three_six_two
  have h : MemLp (φ * f) 2 volume := hf.mul (r := 2) (isTest_memLp hφ 3)
  convert h using 1
  ext x
  simp [Pi.mul_apply, mul_comm]

lemma memLp_three_of_memLp_six_mul {f g : Space → ℝ} (hf : MemLp f 6 volume) (hg : MemLp g 6 volume) :
    MemLp (fun x => f x * g x) 3 volume := by
  have : ENNReal.HolderTriple 6 6 3 := holderTriple_six_six_three
  exact hg.mul (r := 3) hf

lemma memLp_two_of_memLp_three_mul_isTest {f φ : Space → ℝ} (hf : MemLp f 3 volume) (hφ : IsTest φ) :
    MemLp (fun x => f x * φ x) 2 volume := by
  have : ENNReal.HolderTriple 6 3 2 := holderTriple_six_three_two
  have h : MemLp (φ * f) 2 volume := hf.mul (r := 2) (isTest_memLp hφ 6)
  convert h using 1
  ext x
  simp [Pi.mul_apply, mul_comm]

lemma integrable_memLp_three_mul_isTest {f φ : Space → ℝ} (hf : MemLp f 3 volume) (hφ : IsTest φ) :
    Integrable (fun x => f x * φ x) volume := by
  have : ENNReal.HolderTriple 3 (3 / 2) 1 := holderTriple_three_threehalves_one
  exact hf.integrable_mul (isTest_memLp hφ (3 / 2))

lemma tendsto_integral_mul_comp_ae {a f : Space → ℝ} {f_seq : ℕ → Space → ℝ} {α : ℝ → ℝ} {M : ℝ}
    (ha : Integrable a volume) (hα_cont : Continuous α) (hα_bd : ∀ s, |α s| ≤ M)
    (hf_meas : ∀ k, AEStronglyMeasurable (f_seq k) volume)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun k => f_seq k x) atTop (nhds (f x))) :
    Tendsto (fun k => ∫ x, a x * α (f_seq k x)) atTop (nhds (∫ x, a x * α (f x))) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖a x‖ * M) ?_ (ha.norm.mul_const M) ?_ ?_
  · intro k
    exact ha.aestronglyMeasurable.mul (hα_cont.comp_aestronglyMeasurable (hf_meas k))
  · intro k
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_eq_abs (α (f_seq k x))]
    exact mul_le_mul_of_nonneg_left (hα_bd (f_seq k x)) (norm_nonneg _)
  · filter_upwards [hae] with x hx
    exact tendsto_const_nhds.mul ((hα_cont.tendsto (f x)).comp hx)

lemma abs_integral_mul_le_eLpNorm {f g : Space → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ x, f x * g x| ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  have h1 : |∫ x, f x * g x| ≤ ∫ x, ‖f x * g x‖ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x * g x)
  have hint : Integrable (fun x => f x * g x) volume := hf.integrable_mul hg
  have h2 : ∫ x, ‖f x * g x‖ = (∫⁻ x, ‖f x * g x‖ₑ).toReal := by
    rw [integral_norm_eq_lintegral_enorm hint.aestronglyMeasurable]
  have h3 : ∫⁻ x, ‖f x * g x‖ₑ ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
    have hpq : (2 : ℝ).HolderConjugate 2 := by
      rw [Real.holderConjugate_iff]
      norm_num
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
      hf.aestronglyMeasurable.enorm hg.aestronglyMeasurable.enorm
    have hrew : ∫⁻ x, ‖f x * g x‖ₑ = ∫⁻ x, ((fun y => ‖f y‖ₑ) * (fun y => ‖g y‖ₑ)) x := by
      refine lintegral_congr fun x => ?_
      simp [Pi.mul_apply, enorm_mul]
    rw [hrew]
    refine hmul.trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp
  have hfin : eLpNorm f 2 volume * eLpNorm g 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top hf.2.ne hg.2.ne
  calc |∫ x, f x * g x|
      ≤ (∫⁻ x, ‖f x * g x‖ₑ).toReal := h1.trans_eq h2
    _ ≤ (eLpNorm f 2 volume * eLpNorm g 2 volume).toReal := ENNReal.toReal_mono hfin h3
    _ = (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := ENNReal.toReal_mul

lemma tendsto_integral_mul_comp_L2 {a b f : Space → ℝ} {b_seq f_seq : ℕ → Space → ℝ}
    {α : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) (hb_seq : ∀ k, MemLp (b_seq k) 2 volume)
    (hb_tend : Tendsto (fun k => eLpNorm (b_seq k - b) 2 volume) atTop (nhds 0))
    (hα_cont : Continuous α) (hα_bd : ∀ s, |α s| ≤ M)
    (hf_meas : ∀ k, AEStronglyMeasurable (f_seq k) volume)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun k => f_seq k x) atTop (nhds (f x))) :
    Tendsto (fun k => ∫ x, a x * α (f_seq k x) * b_seq k x) atTop
      (nhds (∫ x, a x * α (f x) * b x)) := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  have hab_int : Integrable (fun x => a x * b x) volume := ha.integrable_mul hb
  have hmain : Tendsto (fun k => ∫ x, (a x * b x) * α (f_seq k x)) atTop
      (nhds (∫ x, (a x * b x) * α (f x))) :=
    tendsto_integral_mul_comp_ae hab_int hα_cont hα_bd hf_meas hae
  have herr : Tendsto (fun k => ∫ x, (a x * α (f_seq k x)) * (b_seq k x - b x)) atTop (nhds 0) := by
    have hreal : Tendsto (fun k => (eLpNorm (b_seq k - b) 2 volume).toReal) atTop (nhds 0) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hb_tend
      simpa [Function.comp_def] using h
    have hbd_tend : Tendsto (fun k => M * (eLpNorm a 2 volume).toReal *
        (eLpNorm (b_seq k - b) 2 volume).toReal) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hreal)
    refine squeeze_zero_norm (fun k => ?_) hbd_tend
    rw [Real.norm_eq_abs]
    have haα : MemLp (fun x => a x * α (f_seq k x)) 2 volume := by
      refine MemLp.of_le_mul ha (c := M)
        (ha.aestronglyMeasurable.mul (hα_cont.comp_aestronglyMeasurable (hf_meas k)))
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs (α (f_seq k x)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hα_bd _) (norm_nonneg _)
    have heLp_le : (eLpNorm (fun x => a x * α (f_seq k x)) 2 volume).toReal ≤
        M * (eLpNorm a 2 volume).toReal := by
      have h1 : eLpNorm (fun x => a x * α (f_seq k x)) 2 volume ≤
          ENNReal.ofReal M * eLpNorm a 2 volume := by
        have hsmul : eLpNorm (fun x => M * ‖a x‖) 2 volume = ENNReal.ofReal M * eLpNorm a 2 volume := by
          have : (fun x => M * ‖a x‖) = M • (fun x => ‖a x‖) := rfl
          rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal hM, eLpNorm_norm]
        rw [← hsmul]
        refine eLpNorm_mono fun x => ?_
        rw [norm_mul, Real.norm_eq_abs (α (f_seq k x)), Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _)),
          mul_comm]
        exact mul_le_mul_of_nonneg_right (hα_bd _) (norm_nonneg _)
      have hfin : ENNReal.ofReal M * eLpNorm a 2 volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha.2.ne
      calc (eLpNorm (fun x => a x * α (f_seq k x)) 2 volume).toReal
          ≤ (ENNReal.ofReal M * eLpNorm a 2 volume).toReal := ENNReal.toReal_mono hfin h1
        _ = M * (eLpNorm a 2 volume).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]
    calc |∫ x, (a x * α (f_seq k x)) * (b_seq k x - b x)|
        ≤ (eLpNorm (fun x => a x * α (f_seq k x)) 2 volume).toReal *
            (eLpNorm (b_seq k - b) 2 volume).toReal :=
          abs_integral_mul_le_eLpNorm haα ((hb_seq k).sub hb)
      _ ≤ M * (eLpNorm a 2 volume).toReal * (eLpNorm (b_seq k - b) 2 volume).toReal :=
          mul_le_mul_of_nonneg_right heLp_le ENNReal.toReal_nonneg
  have hsum := herr.add hmain
  rw [zero_add] at hsum
  have heq_seq : ∀ k, (∫ x, (a x * α (f_seq k x)) * (b_seq k x - b x)) +
      (∫ x, (a x * b x) * α (f_seq k x)) = ∫ x, a x * α (f_seq k x) * b_seq k x := by
    intro k
    have haα : MemLp (fun x => a x * α (f_seq k x)) 2 volume := by
      refine MemLp.of_le_mul ha (c := M)
        (ha.aestronglyMeasurable.mul (hα_cont.comp_aestronglyMeasurable (hf_meas k)))
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs (α (f_seq k x)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hα_bd _) (norm_nonneg _)
    have hint1 : Integrable (fun x => (a x * α (f_seq k x)) * (b_seq k x - b x)) volume :=
      haα.integrable_mul ((hb_seq k).sub hb)
    have hint2 : Integrable (fun x => (a x * b x) * α (f_seq k x)) volume := by
      refine Integrable.mono' (hab_int.norm.mul_const M)
        (hab_int.aestronglyMeasurable.mul (hα_cont.comp_aestronglyMeasurable (hf_meas k)))
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs (α (f_seq k x))]
      exact mul_le_mul_of_nonneg_left (hα_bd _) (norm_nonneg _)
    rw [← integral_add hint1 hint2]
    congr 1
    ext x
    ring
  have heq_lim : (∫ x, (a x * b x) * α (f x)) = ∫ x, a x * α (f x) * b x := by
    congr 1
    ext x
    ring
  simpa [heq_seq, heq_lim] using hsum

lemma tendsto_tail_integral_zero {F : Space → ℝ} (hF : Integrable F volume)
    (hF_nonneg : ∀ x, 0 ≤ F x) :
    Tendsto (fun R : ℝ => ∫ x, {y : Space | R ≤ ‖y‖}.indicator F x) atTop (nhds 0) := by
  have hlim : Tendsto (fun R : ℝ => ∫ x, {y : Space | R ≤ ‖y‖}.indicator F x)
      atTop (nhds (∫ _ : Space, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => F x) ?_ ?_ hF ?_
    · exact Filter.Eventually.of_forall fun R =>
        hF.aestronglyMeasurable.indicator (isClosed_le continuous_const continuous_norm).measurableSet
    · refine Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun x => ?_
      change ‖{y : Space | R ≤ ‖y‖}.indicator F x‖ ≤ F x
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ {y : Space | R ≤ ‖y‖}
      · rw [Set.indicator_of_mem hx, abs_of_nonneg (hF_nonneg x)]
      · rw [Set.indicator_of_notMem hx, abs_zero]
        exact hF_nonneg x
    · refine Filter.Eventually.of_forall fun x => ?_
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_gt_atTop ‖x‖] with R hR
      have hnot : x ∉ {y : Space | R ≤ ‖y‖} := not_le.mpr hR
      exact Set.indicator_of_notMem hnot F
  simpa using hlim

lemma integrable_pow_six_of_memLp {f : Space → ℝ} (hf : MemLp f 6 volume) :
    Integrable (fun x => |f x| ^ 6) volume := by
  have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa [Real.norm_eq_abs] using h

lemma integrable_sq_of_memLp {f : Space → ℝ} (hf : MemLp f 2 volume) :
    Integrable (fun x => (f x) ^ 2) volume := by
  have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma poly_elliptic_bound {a b R : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hR : 0 < R) :
    a * b ^ 2 / R ≤ (1 / 2) * a ^ 2 + (1 / 3) * b ^ 6 + 1 / (6 * R ^ 6) := by
  have h1 : a * (b ^ 2 / R) ≤ (1 / 2) * a ^ 2 + (1 / 2) * (b ^ 2 / R) ^ 2 := by
    nlinarith [sq_nonneg (a - b ^ 2 / R)]
  have h2 : (b ^ 2 / R) ^ 2 ≤ (2 / 3) * b ^ 6 + 1 / (3 * R ^ 6) := by
    have hkey : 3 * (b ^ 2 * R ^ 2) ^ 2 ≤ 2 * (b ^ 2 * R ^ 2) ^ 3 + 1 := by
      have hx : 0 ≤ b ^ 2 * R ^ 2 := by positivity
      nlinarith [sq_nonneg (b ^ 2 * R ^ 2 - 1), mul_nonneg (sq_nonneg (b ^ 2 * R ^ 2 - 1)) hx]
    have hdiff : (2 / 3) * b ^ 6 + 1 / (3 * R ^ 6) - (b ^ 2 / R) ^ 2 =
        (2 * (b ^ 2 * R ^ 2) ^ 3 + 1 - 3 * (b ^ 2 * R ^ 2) ^ 2) / (3 * R ^ 6) := by
      field_simp [hR.ne']
    have hnonneg : 0 ≤ (2 / 3) * b ^ 6 + 1 / (3 * R ^ 6) - (b ^ 2 / R) ^ 2 := by
      rw [hdiff]
      exact div_nonneg (by linarith) (by positivity)
    linarith
  have heq : a * b ^ 2 / R = a * (b ^ 2 / R) := by ring
  have hscale : (1 / 2) * ((2 / 3) * b ^ 6 + 1 / (3 * R ^ 6)) = (1 / 3) * b ^ 6 + 1 / (6 * R ^ 6) := by
    ring
  linarith

lemma poly_drift_bound {a b R δ : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hR : 0 < R) (hδ : 0 < δ) :
    a * b ^ 3 / R ≤ (1 / 2) * b ^ 6 + (1 / (6 * δ ^ 2)) * a ^ 6 + δ / (3 * R ^ 3) := by
  have h1 : (a / R) * b ^ 3 ≤ (1 / 2) * b ^ 6 + (1 / 2) * (a / R) ^ 2 := by
    nlinarith [sq_nonneg (b ^ 3 - a / R)]
  have h2 : (a / R) ^ 2 ≤ (1 / (3 * δ ^ 2)) * a ^ 6 + (2 * δ) / (3 * R ^ 3) := by
    have hkey : 3 * (R * a ^ 2) * δ ^ 2 ≤ (R * a ^ 2) ^ 3 + 2 * δ ^ 3 := by
      have hx : 0 ≤ R * a ^ 2 := by positivity
      nlinarith [sq_nonneg (R * a ^ 2 - δ),
        mul_nonneg (sq_nonneg (R * a ^ 2 - δ)) (by linarith : 0 ≤ R * a ^ 2 + 2 * δ)]
    have hdiff : (1 / (3 * δ ^ 2)) * a ^ 6 + (2 * δ) / (3 * R ^ 3) - (a / R) ^ 2 =
        ((R * a ^ 2) ^ 3 + 2 * δ ^ 3 - 3 * (R * a ^ 2) * δ ^ 2) / (3 * δ ^ 2 * R ^ 3) := by
      field_simp [hR.ne', hδ.ne']
    have hnonneg : 0 ≤ (1 / (3 * δ ^ 2)) * a ^ 6 + (2 * δ) / (3 * R ^ 3) - (a / R) ^ 2 := by
      rw [hdiff]
      exact div_nonneg (by linarith) (by positivity)
    linarith
  have heq : a * b ^ 3 / R = (a / R) * b ^ 3 := by ring
  have hscale : (1 / 2) * ((1 / (3 * δ ^ 2)) * a ^ 6 + (2 * δ) / (3 * R ^ 3)) =
      (1 / (6 * δ ^ 2)) * a ^ 6 + δ / (3 * R ^ 3) := by
    ring
  linarith

lemma H1_proof : OMA.R_arxiv_2603_16658_R1.H1 := by
  intro u t hu ht hweak
  obtain ⟨ht6, ht_grad⟩ := ht
  choose g hg2 hg_weak using ht_grad
  -- Step 1: Weak energy equation
  have hstar : ∀ φ : Space → ℝ, IsTest φ →
      (∑ i : Fin 3, ∫ x, g i x * coordDeriv i φ x) =
      ∑ j : Fin 3, ∫ x, t x * u x j * coordDeriv j φ x := by
    intro φ hφ
    have hweq := (hweak φ hφ).2
    have hint_lap : Integrable (fun x => -t x * laplace φ x) volume := by
      have hlap_test : IsTest (laplace φ) := by
        constructor
        · unfold laplace
          exact ContDiff.sum fun i _ => (isTest_coordDeriv (isTest_coordDeriv hφ i) i).1
        · unfold laplace
          have hfin : ∀ s : Finset (Fin 3),
              HasCompactSupport (fun x => ∑ i ∈ s, coordDeriv i (coordDeriv i φ) x) := by
            intro s
            induction s using Finset.induction with
            | empty =>
              simp only [Finset.sum_empty]
              exact HasCompactSupport.zero
            | @insert a s' _ ih =>
              simp_rw [Finset.sum_insert ‹a ∉ s'›]
              exact (isTest_coordDeriv (isTest_coordDeriv hφ a) a).2.add ih
          exact hfin Finset.univ
      simpa [neg_mul] using (integrable_memLp_six_mul_isTest ht6 hlap_test).neg
    have hint_drift_j : ∀ j : Fin 3, Integrable (fun x => t x * u x j * coordDeriv j φ x) volume :=
      fun j => integrable_memLp_three_mul_isTest (memLp_three_of_memLp_six_mul ht6 (hu j))
        (isTest_coordDeriv hφ j)
    have hint_drift : Integrable (fun x => ∑ j : Fin 3, t x * u x j * coordDeriv j φ x) volume :=
      integrable_finsetSum _ fun j _ => hint_drift_j j
    rw [integral_sub hint_lap hint_drift] at hweq
    have hdrift_eq : (∫ x, ∑ j : Fin 3, t x * u x j * coordDeriv j φ x) =
        ∑ j : Fin 3, ∫ x, t x * u x j * coordDeriv j φ x :=
      integral_finsetSum _ fun j _ => hint_drift_j j
    have hlap_eq : (∫ x, -t x * laplace φ x) = ∑ i : Fin 3, ∫ x, g i x * coordDeriv i φ x := by
      have hfun : (fun x => -t x * laplace φ x) =
          fun x => ∑ i : Fin 3, -(t x * coordDeriv i (coordDeriv i φ) x) := by
        ext x
        unfold laplace
        rw [Finset.mul_sum]
        congr 1
        ext i
        ring
      rw [hfun, integral_finsetSum (f := fun i x => -(t x * coordDeriv i (coordDeriv i φ) x)) _
        fun i _ => (integrable_memLp_six_mul_isTest ht6 (isTest_coordDeriv (isTest_coordDeriv hφ i) i)).neg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_neg, hg_weak i (coordDeriv i φ) (isTest_coordDeriv hφ i), neg_neg]
    linarith
  -- Step 2: Subsequence of mollifiers converging a.e. for t and in L^2 for g i
  have ht6' : MemLp t (ENNReal.ofReal 6) volume := by simpa using ht6
  have ht_moll_tend : Tendsto (fun n => eLpNorm (mollify n t - t) (ENNReal.ofReal 6) volume)
      atTop (nhds 0) := tendsto_eLpNorm_mollify (by norm_num) ht6'
  have ht_in_meas : TendstoInMeasure volume (fun n => mollify n t) atTop t := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal 6) (by norm_num)
      (fun n => (memLp_mollify n (by norm_num : (1 : ℝ) < 6) ht6').aestronglyMeasurable)
      ht6.aestronglyMeasurable ht_moll_tend
  obtain ⟨ns, hns_mono, hns_ae⟩ := ht_in_meas.exists_seq_tendsto_ae
  have hg_moll_tend : ∀ i : Fin 3,
      Tendsto (fun k => eLpNorm (mollify (ns k) (g i) - g i) 2 volume) atTop (nhds 0) := by
    intro i
    have hgi' : MemLp (g i) (ENNReal.ofReal 2) volume := by simpa using hg2 i
    have h := (tendsto_eLpNorm_mollify (by norm_num) hgi').comp hns_mono.tendsto_atTop
    simpa [Function.comp_def] using h
  have ht_loc : LocallyIntegrable t volume := ht6.locallyIntegrable (by norm_num)
  have htn_smooth : ∀ k, ContDiff ℝ ∞ (mollify (ns k) t) := fun k => contDiff_mollify (ns k) ht_loc
  have htn_meas : ∀ k, AEStronglyMeasurable (mollify (ns k) t) volume :=
    fun k => (htn_smooth k).continuous.aestronglyMeasurable
  have htn_cd : ∀ k (i : Fin 3) (x : Space),
      coordDeriv i (mollify (ns k) t) x = mollify (ns k) (g i) x :=
    fun k i x => coordDeriv_mollify_of_weakDeriv (ns k) ht_loc i (hg_weak i) x
  have hgn_lp2 : ∀ k (i : Fin 3), MemLp (mollify (ns k) (g i)) 2 volume := by
    intro k i
    have hgi' : MemLp (g i) (ENNReal.ofReal 2) volume := by simpa using hg2 i
    simpa using memLp_mollify (ns k) (by norm_num : (1 : ℝ) < 2) hgi'
  -- Step 3: Energy identity with cutoff chi R for every R > 0
  have henergy : ∀ R : ℝ, 0 < R →
      (∑ i : Fin 3, ∫ x, chi R x * psiDeriv (t x) * (g i x) ^ 2) =
      -(∑ i : Fin 3, ∫ x, g i x * coordDeriv i (chi R) x * psi (t x)) +
      ∑ j : Fin 3, ∫ x, u x j * coordDeriv j (chi R) x * Psi (t x) := by
    intro R hR
    have hchi : IsTest (chi R) := isTest_chi hR
    -- Identity A: test weak energy equation with cutoff product for psi
    have hA_eq : ∀ k : ℕ,
        (∑ i : Fin 3, ∫ x, g i x * chi R x * psiDeriv (mollify (ns k) t x) * mollify (ns k) (g i) x) +
        (∑ i : Fin 3, ∫ x, g i x * coordDeriv i (chi R) x * psi (mollify (ns k) t x)) =
        (∑ j : Fin 3, ∫ x, t x * u x j * chi R x * psiDeriv (mollify (ns k) t x) * mollify (ns k) (g j) x) +
        (∑ j : Fin 3, ∫ x, t x * u x j * coordDeriv j (chi R) x * psi (mollify (ns k) t x)) := by
      intro k
      let φk : Space → ℝ := fun x => psi (mollify (ns k) t x) * chi R x
      have hφk : IsTest φk := isTest_mul_left (contDiff_psi.comp (htn_smooth k)) hchi
      have hcd_φk : ∀ (i : Fin 3) (x : Space),
          coordDeriv i φk x =
          psiDeriv (mollify (ns k) t x) * mollify (ns k) (g i) x * chi R x +
          psi (mollify (ns k) t x) * coordDeriv i (chi R) x := by
        intro i x
        have hpsi_t1 : ContDiff ℝ 1 (fun y => psi (mollify (ns k) t y)) :=
          (contDiff_psi.comp (htn_smooth k)).of_le (by simp)
        have hchi1 : ContDiff ℝ 1 (chi R) := hchi.1.of_le (by simp)
        have htn1 : ContDiff ℝ 1 (mollify (ns k) t) := (htn_smooth k).of_le (by simp)
        have hd1 : DifferentiableAt ℝ (fun y => psi (mollify (ns k) t y)) x :=
          hpsi_t1.differentiable (by simp) x
        have hd2 : DifferentiableAt ℝ (chi R) x :=
          hchi1.differentiable (by simp) x
        rw [coordDeriv_mul i hd1 hd2]
        have hd3 : DifferentiableAt ℝ (mollify (ns k) t) x :=
          htn1.differentiable (by simp) x
        rw [coordDeriv_comp_real i (hasDerivAt_psi (mollify (ns k) t x)) hd3, htn_cd k i x]
      have hst := hstar φk hφk
      have hlhs : (∑ i : Fin 3, ∫ x, g i x * coordDeriv i φk x) =
          (∑ i : Fin 3, ∫ x, g i x * chi R x * psiDeriv (mollify (ns k) t x) * mollify (ns k) (g i) x) +
          (∑ i : Fin 3, ∫ x, g i x * coordDeriv i (chi R) x * psi (mollify (ns k) t x)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : IsTest (fun x => psiDeriv (mollify (ns k) t x) * mollify (ns k) (g i) x * chi R x) := by
          have hg_loc : LocallyIntegrable (g i) volume := (hg2 i).locallyIntegrable (by norm_num)
          have hpd : ContDiff ℝ ∞ (fun x => psiDeriv (mollify (ns k) t x)) := by
            have hpw : ContDiff ℝ ∞ psiDeriv := by
              unfold psiDeriv
              exact (contDiff_const.mul (contDiff_id.pow 2)).div
                (contDiff_w.pow 5) (fun s => pow_ne_zero 5 (w_ne_zero s))
            exact hpw.comp (htn_smooth k)
          exact isTest_mul_left (hpd.mul (contDiff_mollify (ns k) hg_loc)) hchi
        have h2 : IsTest (fun x => psi (mollify (ns k) t x) * coordDeriv i (chi R) x) :=
          isTest_mul_left (contDiff_psi.comp (htn_smooth k)) (isTest_coordDeriv hchi i)
        have hint1 := integrable_memLp_two_mul_isTest (hg2 i) h1
        have hint2 := integrable_memLp_two_mul_isTest (hg2 i) h2
        have hrew : (fun x => g i x * coordDeriv i φk x) =
            fun x => g i x * (psiDeriv (mollify (ns k) t x) * mollify (ns k) (g i) x * chi R x) +
              g i x * (psi (mollify (ns k) t x) * coordDeriv i (chi R) x) := by
          ext x; rw [hcd_φk i x]; ring
        rw [hrew, integral_add hint1 hint2]
        congr 1 <;> (congr 1; ext x; ring)
      have hrhs : (∑ j : Fin 3, ∫ x, t x * u x j * coordDeriv j φk x) =
          (∑ j : Fin 3, ∫ x, t x * u x j * chi R x * psiDeriv (mollify (ns k) t x) * mollify (ns k) (g j) x) +
          (∑ j : Fin 3, ∫ x, t x * u x j * coordDeriv j (chi R) x * psi (mollify (ns k) t x)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : IsTest (fun x => psiDeriv (mollify (ns k) t x) * mollify (ns k) (g j) x * chi R x) := by
          have hg_loc : LocallyIntegrable (g j) volume := (hg2 j).locallyIntegrable (by norm_num)
          have hpd : ContDiff ℝ ∞ (fun x => psiDeriv (mollify (ns k) t x)) := by
            have hpw : ContDiff ℝ ∞ psiDeriv := by
              unfold psiDeriv
              exact (contDiff_const.mul (contDiff_id.pow 2)).div
                (contDiff_w.pow 5) (fun s => pow_ne_zero 5 (w_ne_zero s))
            exact hpw.comp (htn_smooth k)
          exact isTest_mul_left (hpd.mul (contDiff_mollify (ns k) hg_loc)) hchi
        have h2 : IsTest (fun x => psi (mollify (ns k) t x) * coordDeriv j (chi R) x) :=
          isTest_mul_left (contDiff_psi.comp (htn_smooth k)) (isTest_coordDeriv hchi j)
        have htu3 := memLp_three_of_memLp_six_mul ht6 (hu j)
        have hint1 := integrable_memLp_three_mul_isTest htu3 h1
        have hint2 := integrable_memLp_three_mul_isTest htu3 h2
        have hrew : (fun x => t x * u x j * coordDeriv j φk x) =
            fun x => (t x * u x j) * (psiDeriv (mollify (ns k) t x) * mollify (ns k) (g j) x * chi R x) +
              (t x * u x j) * (psi (mollify (ns k) t x) * coordDeriv j (chi R) x) := by
          ext x; rw [hcd_φk j x]; ring
        rw [hrew, integral_add hint1 hint2]
        congr 1 <;> (congr 1; ext x; ring)
      linarith
    have hA_lhs_tend : Tendsto (fun k =>
        (∑ i : Fin 3, ∫ x, g i x * chi R x * psiDeriv (mollify (ns k) t x) * mollify (ns k) (g i) x) +
        (∑ i : Fin 3, ∫ x, g i x * coordDeriv i (chi R) x * psi (mollify (ns k) t x))) atTop
        (nhds ((∑ i : Fin 3, ∫ x, g i x * chi R x * psiDeriv (t x) * g i x) +
          (∑ i : Fin 3, ∫ x, g i x * coordDeriv i (chi R) x * psi (t x)))) := by
      refine (tendsto_finsetSum _ fun i _ => ?_).add (tendsto_finsetSum _ fun i _ => ?_)
      · have hga : MemLp (fun x => g i x * chi R x) 2 volume := by
          obtain ⟨C, hC⟩ := isTest_exists_bound hchi
          refine MemLp.of_le_mul (hg2 i) (c := max C 0)
            ((hg2 i).aestronglyMeasurable.mul (isTest_continuous hchi).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun x => ?_)
          rw [norm_mul, Real.norm_eq_abs (chi R x), mul_comm]
          exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0)) (norm_nonneg _)
        simpa [mul_assoc] using tendsto_integral_mul_comp_L2 (by norm_num : (0 : ℝ) ≤ 3)
          hga (hg2 i) (fun k => hgn_lp2 k i) (hg_moll_tend i)
          continuous_psiDeriv abs_psiDeriv_le_three htn_meas hns_ae
      · exact tendsto_integral_mul_comp_ae
          (integrable_memLp_two_mul_isTest (hg2 i) (isTest_coordDeriv hchi i))
          continuous_psi abs_psi_le_one htn_meas hns_ae
    have hA_rhs_tend : Tendsto (fun k =>
        (∑ j : Fin 3, ∫ x, t x * u x j * chi R x * psiDeriv (mollify (ns k) t x) * mollify (ns k) (g j) x) +
        (∑ j : Fin 3, ∫ x, t x * u x j * coordDeriv j (chi R) x * psi (mollify (ns k) t x))) atTop
        (nhds ((∑ j : Fin 3, ∫ x, t x * u x j * chi R x * psiDeriv (t x) * g j x) +
          (∑ j : Fin 3, ∫ x, t x * u x j * coordDeriv j (chi R) x * psi (t x)))) := by
      refine (tendsto_finsetSum _ fun j _ => ?_).add (tendsto_finsetSum _ fun j _ => ?_)
      · have htua : MemLp (fun x => (t x * u x j) * chi R x) 2 volume :=
          memLp_two_of_memLp_three_mul_isTest (memLp_three_of_memLp_six_mul ht6 (hu j)) hchi
        simpa [mul_assoc] using tendsto_integral_mul_comp_L2 (by norm_num : (0 : ℝ) ≤ 3)
          htua (hg2 j) (fun k => hgn_lp2 k j) (hg_moll_tend j)
          continuous_psiDeriv abs_psiDeriv_le_three htn_meas hns_ae
      · exact tendsto_integral_mul_comp_ae
          (integrable_memLp_three_mul_isTest (memLp_three_of_memLp_six_mul ht6 (hu j))
            (isTest_coordDeriv hchi j))
          continuous_psi abs_psi_le_one htn_meas hns_ae
    have hA_lim :
        (∑ i : Fin 3, ∫ x, g i x * chi R x * psiDeriv (t x) * g i x) +
        (∑ i : Fin 3, ∫ x, g i x * coordDeriv i (chi R) x * psi (t x)) =
        (∑ j : Fin 3, ∫ x, t x * u x j * chi R x * psiDeriv (t x) * g j x) +
        (∑ j : Fin 3, ∫ x, t x * u x j * coordDeriv j (chi R) x * psi (t x)) := by
      have hA_rhs_tend' : Tendsto (fun k =>
          (∑ i : Fin 3, ∫ x, g i x * chi R x * psiDeriv (mollify (ns k) t x) * mollify (ns k) (g i) x) +
          (∑ i : Fin 3, ∫ x, g i x * coordDeriv i (chi R) x * psi (mollify (ns k) t x))) atTop
          (nhds ((∑ j : Fin 3, ∫ x, t x * u x j * chi R x * psiDeriv (t x) * g j x) +
            (∑ j : Fin 3, ∫ x, t x * u x j * coordDeriv j (chi R) x * psi (t x)))) := by
        simpa only [← hA_eq] using hA_rhs_tend
      exact tendsto_nhds_unique hA_lhs_tend hA_rhs_tend'
    -- Identity B: test divergence-free condition with cutoff product for F
    have hB_eq : ∀ k : ℕ,
        (∑ j : Fin 3, ∫ x, u x j * chi R x * FDeriv (mollify (ns k) t x) * mollify (ns k) (g j) x) +
        (∑ j : Fin 3, ∫ x, u x j * coordDeriv j (chi R) x * F (mollify (ns k) t x)) = 0 := by
      intro k
      let φk : Space → ℝ := fun x => F (mollify (ns k) t x) * chi R x
      have hφk : IsTest φk := isTest_mul_left (contDiff_F.comp (htn_smooth k)) hchi
      have hcd_φk : ∀ (j : Fin 3) (x : Space),
          coordDeriv j φk x =
          FDeriv (mollify (ns k) t x) * mollify (ns k) (g j) x * chi R x +
          F (mollify (ns k) t x) * coordDeriv j (chi R) x := by
        intro j x
        have hF_t1 : ContDiff ℝ 1 (fun y => F (mollify (ns k) t y)) :=
          (contDiff_F.comp (htn_smooth k)).of_le (by simp)
        have hchi1 : ContDiff ℝ 1 (chi R) := hchi.1.of_le (by simp)
        have htn1 : ContDiff ℝ 1 (mollify (ns k) t) := (htn_smooth k).of_le (by simp)
        have hd1 : DifferentiableAt ℝ (fun y => F (mollify (ns k) t y)) x :=
          hF_t1.differentiable (by simp) x
        have hd2 : DifferentiableAt ℝ (chi R) x :=
          hchi1.differentiable (by simp) x
        rw [coordDeriv_mul j hd1 hd2]
        have hd3 : DifferentiableAt ℝ (mollify (ns k) t) x :=
          htn1.differentiable (by simp) x
        rw [coordDeriv_comp_real j (hasDerivAt_F (mollify (ns k) t x)) hd3, htn_cd k j x]
      have hdiv := (hweak φk hφk).1
      rw [integral_finsetSum _ fun j _ => integrable_memLp_six_mul_isTest (hu j) (isTest_coordDeriv hφk j)]
        at hdiv
      rw [← hdiv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : IsTest (fun x => FDeriv (mollify (ns k) t x) * mollify (ns k) (g j) x * chi R x) := by
        have hg_loc : LocallyIntegrable (g j) volume := (hg2 j).locallyIntegrable (by norm_num)
        have hfd : ContDiff ℝ ∞ (fun x => FDeriv (mollify (ns k) t x)) := by
          have hfw : ContDiff ℝ ∞ FDeriv := by
            unfold FDeriv
            exact (contDiff_const.mul (contDiff_id.pow 3)).div
              (contDiff_w.pow 5) (fun s => pow_ne_zero 5 (w_ne_zero s))
          exact hfw.comp (htn_smooth k)
        exact isTest_mul_left (hfd.mul (contDiff_mollify (ns k) hg_loc)) hchi
      have h2 : IsTest (fun x => F (mollify (ns k) t x) * coordDeriv j (chi R) x) :=
        isTest_mul_left (contDiff_F.comp (htn_smooth k)) (isTest_coordDeriv hchi j)
      have hint1 := integrable_memLp_six_mul_isTest (hu j) h1
      have hint2 := integrable_memLp_six_mul_isTest (hu j) h2
      have hrew : (fun x => u x j * coordDeriv j φk x) =
          fun x => u x j * (FDeriv (mollify (ns k) t x) * mollify (ns k) (g j) x * chi R x) +
            u x j * (F (mollify (ns k) t x) * coordDeriv j (chi R) x) := by
        ext x; rw [hcd_φk j x]; ring
      rw [hrew, integral_add hint1 hint2]
      congr 1 <;> (congr 1; ext x; ring)
    have hB_tend : Tendsto (fun k =>
        (∑ j : Fin 3, ∫ x, u x j * chi R x * FDeriv (mollify (ns k) t x) * mollify (ns k) (g j) x) +
        (∑ j : Fin 3, ∫ x, u x j * coordDeriv j (chi R) x * F (mollify (ns k) t x))) atTop
        (nhds ((∑ j : Fin 3, ∫ x, u x j * chi R x * FDeriv (t x) * g j x) +
          (∑ j : Fin 3, ∫ x, u x j * coordDeriv j (chi R) x * F (t x)))) := by
      refine (tendsto_finsetSum _ fun j _ => ?_).add (tendsto_finsetSum _ fun j _ => ?_)
      · have hua : MemLp (fun x => u x j * chi R x) 2 volume :=
          memLp_two_of_memLp_six_mul_isTest (hu j) hchi
        simpa [mul_assoc] using tendsto_integral_mul_comp_L2 (by norm_num : (0 : ℝ) ≤ 3)
          hua (hg2 j) (fun k => hgn_lp2 k j) (hg_moll_tend j)
          continuous_FDeriv abs_FDeriv_le_three htn_meas hns_ae
      · exact tendsto_integral_mul_comp_ae
          (integrable_memLp_six_mul_isTest (hu j) (isTest_coordDeriv hchi j))
          continuous_F abs_F_le_two htn_meas hns_ae
    have hB_lim :
        (∑ j : Fin 3, ∫ x, u x j * chi R x * FDeriv (t x) * g j x) +
        (∑ j : Fin 3, ∫ x, u x j * coordDeriv j (chi R) x * F (t x)) = 0 := by
      have h0 : Tendsto (fun k =>
          (∑ j : Fin 3, ∫ x, u x j * chi R x * FDeriv (mollify (ns k) t x) * mollify (ns k) (g j) x) +
          (∑ j : Fin 3, ∫ x, u x j * coordDeriv j (chi R) x * F (mollify (ns k) t x))) atTop (nhds 0) := by
        simp [hB_eq]
      exact tendsto_nhds_unique hB_tend h0
    -- Combine both limits into the cutoff energy identity
    have hcancel : (∑ j : Fin 3, ∫ x, t x * u x j * chi R x * psiDeriv (t x) * g j x) =
        ∑ j : Fin 3, ∫ x, u x j * chi R x * FDeriv (t x) * g j x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; ext x; rw [FDeriv_eq]; ring
    have hmain_eq : (∑ i : Fin 3, ∫ x, g i x * chi R x * psiDeriv (t x) * g i x) =
        ∑ i : Fin 3, ∫ x, chi R x * psiDeriv (t x) * (g i x) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ext x; ring
    have hPsi_combine :
        (∑ j : Fin 3, ∫ x, t x * u x j * coordDeriv j (chi R) x * psi (t x)) -
        (∑ j : Fin 3, ∫ x, u x j * coordDeriv j (chi R) x * F (t x)) =
        ∑ j : Fin 3, ∫ x, u x j * coordDeriv j (chi R) x * Psi (t x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hint1 : Integrable (fun x => t x * u x j * coordDeriv j (chi R) x * psi (t x)) volume := by
        have hbase := integrable_memLp_three_mul_isTest (memLp_three_of_memLp_six_mul ht6 (hu j))
          (isTest_coordDeriv hchi j)
        refine Integrable.mono' hbase.norm
          (hbase.aestronglyMeasurable.mul (continuous_psi.comp_aestronglyMeasurable ht6.aestronglyMeasurable))
          (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul, Real.norm_eq_abs (psi (t x))]
        calc ‖t x * u x j * coordDeriv j (chi R) x‖ * |psi (t x)|
            ≤ ‖t x * u x j * coordDeriv j (chi R) x‖ * 1 :=
              mul_le_mul_of_nonneg_left (abs_psi_le_one _) (norm_nonneg _)
          _ = ‖t x * u x j * coordDeriv j (chi R) x‖ := mul_one _
      have hint2 : Integrable (fun x => u x j * coordDeriv j (chi R) x * F (t x)) volume := by
        have hbase := integrable_memLp_six_mul_isTest (hu j) (isTest_coordDeriv hchi j)
        refine Integrable.mono' (hbase.norm.mul_const 2)
          (hbase.aestronglyMeasurable.mul (continuous_F.comp_aestronglyMeasurable ht6.aestronglyMeasurable))
          (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul, Real.norm_eq_abs (F (t x))]
        exact mul_le_mul_of_nonneg_left (abs_F_le_two _) (norm_nonneg _)
      rw [← integral_sub hint1 hint2]
      congr 1; ext x; rw [Psi_eq]; ring
    linarith
  -- Step 4: Pass R to infinity to prove the product of psiDeriv(t) and g vanishes a.e.
  obtain ⟨Cχ, hCχ_nonneg, hCχ⟩ := exists_coordDeriv_chi_bound
  have ht6_int : Integrable (fun x => |t x| ^ 6) volume := integrable_pow_six_of_memLp ht6
  have hu6_int : ∀ j : Fin 3, Integrable (fun x => |u x j| ^ 6) volume :=
    fun j => integrable_pow_six_of_memLp (hu j)
  have hg2_int : ∀ i : Fin 3, Integrable (fun x => (g i x) ^ 2) volume :=
    fun i => integrable_sq_of_memLp (hg2 i)
  have hell_tend : ∀ i : Fin 3,
      Tendsto (fun R : ℝ => ∫ x, g i x * coordDeriv i (chi R) x * psi (t x)) atTop (nhds 0) := by
    intro i
    have htail_g := tendsto_tail_integral_zero (hg2_int i) (fun x => sq_nonneg _)
    have htail_t := tendsto_tail_integral_zero ht6_int (fun x => pow_nonneg (abs_nonneg _) 6)
    have hpow_tend : Tendsto (fun R : ℝ => 32 / (3 * R ^ 3)) atTop (nhds 0) := by
      have h1 : Tendsto (fun R : ℝ => (3 : ℝ) * R ^ 3) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num))
      exact tendsto_const_nhds.div_atTop h1
    have hbd_tend : Tendsto (fun R : ℝ => Cχ * ((1 / 2) * (∫ x, {y : Space | R ≤ ‖y‖}.indicator (fun y => (g i y) ^ 2) x) +
        (1 / 3) * (∫ x, {y : Space | R ≤ ‖y‖}.indicator (fun y => |t y| ^ 6) x) +
        32 / (3 * R ^ 3))) atTop (nhds 0) := by
      have h := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul htail_g).add
        ((tendsto_const_nhds (x := (1 / 3 : ℝ))).mul htail_t) |>.add hpow_tend
      simpa using (tendsto_const_nhds (x := Cχ)).mul h
    refine squeeze_zero_norm' ?_ hbd_tend
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR : 0 < R := by linarith
    rw [Real.norm_eq_abs]
    let B2 : Set Space := Metric.closedBall (0 : Space) (2 * R)
    let tailR : Set Space := {y : Space | R ≤ ‖y‖}
    have htailR_meas : MeasurableSet tailR :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    have hvol_B2 : (volume B2).toReal = 64 * R ^ 3 := by
      rw [volume_closedBall_space (2 * R) (by positivity), ENNReal.toReal_ofReal (by positivity)]
      ring
    have hint_const : Integrable (B2.indicator (fun _ : Space => (1 : ℝ) / (6 * R ^ 6))) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    have hint_g_tail : Integrable (tailR.indicator (fun y => (g i y) ^ 2)) volume :=
      (hg2_int i).indicator htailR_meas
    have hint_t_tail : Integrable (tailR.indicator (fun y => |t y| ^ 6)) volume :=
      ht6_int.indicator htailR_meas
    have hint_rhs : Integrable (fun x => Cχ * ((1 / 2) * tailR.indicator (fun y => (g i y) ^ 2) x +
        (1 / 3) * tailR.indicator (fun y => |t y| ^ 6) x +
        B2.indicator (fun _ => 1 / (6 * R ^ 6)) x)) volume :=
      ((hint_g_tail.const_mul (1 / 2)).add (hint_t_tail.const_mul (1 / 3)) |>.add hint_const).const_mul Cχ
    calc |∫ x, g i x * coordDeriv i (chi R) x * psi (t x)|
        ≤ ∫ x, |g i x * coordDeriv i (chi R) x * psi (t x)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x => g i x * coordDeriv i (chi R) x * psi (t x))
      _ ≤ ∫ x, Cχ * ((1 / 2) * tailR.indicator (fun y => (g i y) ^ 2) x +
            (1 / 3) * tailR.indicator (fun y => |t y| ^ 6) x +
            B2.indicator (fun _ => 1 / (6 * R ^ 6)) x) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
            hint_rhs (Filter.Eventually.of_forall fun x => ?_)
          change |g i x * coordDeriv i (chi R) x * psi (t x)| ≤ _
          by_cases hlt : ‖x‖ < R
          · rw [coordDeriv_chi_eq_zero_of_norm_lt hR i hlt]
            simp only [mul_zero, zero_mul, abs_zero]
            have h1 : 0 ≤ tailR.indicator (fun y => (g i y) ^ 2) x :=
              Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
            have h2 : 0 ≤ tailR.indicator (fun y => |t y| ^ 6) x :=
              Set.indicator_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) 6) x
            have h3 : 0 ≤ B2.indicator (fun _ : Space => 1 / (6 * R ^ 6)) x :=
              Set.indicator_nonneg (fun _ _ => by positivity) x
            positivity
          · by_cases hgt : 2 * R < ‖x‖
            · rw [coordDeriv_chi_eq_zero_of_norm_gt hR i hgt]
              simp only [mul_zero, zero_mul, abs_zero]
              have h1 : 0 ≤ tailR.indicator (fun y => (g i y) ^ 2) x :=
                Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
              have h2 : 0 ≤ tailR.indicator (fun y => |t y| ^ 6) x :=
                Set.indicator_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) 6) x
              have h3 : 0 ≤ B2.indicator (fun _ : Space => 1 / (6 * R ^ 6)) x :=
                Set.indicator_nonneg (fun _ _ => by positivity) x
              positivity
            · push Not at hlt hgt
              have hx_tail : x ∈ tailR := hlt
              have hx_B2 : x ∈ B2 := by simpa [B2, Metric.mem_closedBall, dist_zero_right] using hgt
              simp only [Set.indicator_of_mem hx_tail, Set.indicator_of_mem hx_B2]
              have hstep1 : |g i x * coordDeriv i (chi R) x * psi (t x)| ≤
                  Cχ * (|g i x| * |t x| ^ 2 / R) := by
                rw [abs_mul, abs_mul]
                have hcd := hCχ R hR i x
                have hpsi := abs_psi_le_sq (t x)
                rw [← sq_abs (t x)] at hpsi
                calc |g i x| * |coordDeriv i (chi R) x| * |psi (t x)|
                    ≤ |g i x| * (Cχ / R) * |t x| ^ 2 :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hcd (abs_nonneg _)) hpsi
                        (abs_nonneg _) (by positivity)
                  _ = Cχ * (|g i x| * |t x| ^ 2 / R) := by ring
              have hstep2 := poly_elliptic_bound (abs_nonneg (g i x)) (abs_nonneg (t x)) hR
              rw [sq_abs (g i x)] at hstep2
              exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hCχ_nonneg)
      _ = Cχ * ((1 / 2) * (∫ x, tailR.indicator (fun y => (g i y) ^ 2) x) +
            (1 / 3) * (∫ x, tailR.indicator (fun y => |t y| ^ 6) x) +
            32 / (3 * R ^ 3)) := by
          rw [integral_const_mul]
          congr 1
          have hadd1 := integral_add ((hint_g_tail.const_mul (1 / 2)).add (hint_t_tail.const_mul (1 / 3))) hint_const
          simp only [Pi.add_apply] at hadd1
          have hadd2 := integral_add (hint_g_tail.const_mul (1 / 2)) (hint_t_tail.const_mul (1 / 3))
          change (∫ x, ((1 / 2) * tailR.indicator (fun y => (g i y) ^ 2) x +
              (1 / 3) * tailR.indicator (fun y => |t y| ^ 6) x) +
              B2.indicator (fun _ => 1 / (6 * R ^ 6)) x) = _
          rw [hadd1, hadd2, integral_const_mul, integral_const_mul,
            integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
            Measure.real_def, hvol_B2]
          have hcalc : 64 * R ^ 3 * (1 / (6 * R ^ 6)) = 32 / (3 * R ^ 3) := by
            field_simp [hR.ne']
            ring
          rw [hcalc]
  have hdrift_tend : ∀ j : Fin 3,
      Tendsto (fun R : ℝ => ∫ x, u x j * coordDeriv j (chi R) x * Psi (t x)) atTop (nhds 0) := by
    intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (64 * (Cχ + 1))
    have hδ : 0 < δ := by positivity
    have htail_t := tendsto_tail_integral_zero ht6_int (fun x => pow_nonneg (abs_nonneg _) 6)
    have htail_u := tendsto_tail_integral_zero (hu6_int j) (fun x => pow_nonneg (abs_nonneg _) 6)
    have htail_comb : Tendsto (fun R : ℝ =>
        Cχ * ((1 / 2) * (∫ x, {y : Space | R ≤ ‖y‖}.indicator (fun y => |t y| ^ 6) x) +
          (1 / (6 * δ ^ 2)) * (∫ x, {y : Space | R ≤ ‖y‖}.indicator (fun y => |u y j| ^ 6) x)))
        atTop (nhds 0) := by
      have h := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul htail_t).add
        ((tendsto_const_nhds (x := (1 / (6 * δ ^ 2) : ℝ))).mul htail_u)
      simpa using (tendsto_const_nhds (x := Cχ)).mul h
    rw [Metric.tendsto_atTop] at htail_comb
    obtain ⟨R0, hR0⟩ := htail_comb (ε / 2) (half_pos hε)
    refine ⟨max R0 1, fun R hR => ?_⟩
    have hR_ge1 : 1 ≤ R := (le_max_right R0 1).trans hR
    have hR_pos : 0 < R := by linarith
    have hR_geR0 : R0 ≤ R := (le_max_left R0 1).trans hR
    rw [Real.dist_eq, sub_zero]
    let B2 : Set Space := Metric.closedBall (0 : Space) (2 * R)
    let tailR : Set Space := {y : Space | R ≤ ‖y‖}
    have htailR_meas : MeasurableSet tailR :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    have hvol_B2 : (volume B2).toReal = 64 * R ^ 3 := by
      rw [volume_closedBall_space (2 * R) (by positivity), ENNReal.toReal_ofReal (by positivity)]
      ring
    have hint_const : Integrable (B2.indicator (fun _ : Space => δ / (3 * R ^ 3))) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    have hint_t_tail : Integrable (tailR.indicator (fun y => |t y| ^ 6)) volume :=
      ht6_int.indicator htailR_meas
    have hint_u_tail : Integrable (tailR.indicator (fun y => |u y j| ^ 6)) volume :=
      (hu6_int j).indicator htailR_meas
    have hint_rhs : Integrable (fun x => Cχ * ((1 / 2) * tailR.indicator (fun y => |t y| ^ 6) x +
        (1 / (6 * δ ^ 2)) * tailR.indicator (fun y => |u y j| ^ 6) x +
        B2.indicator (fun _ => δ / (3 * R ^ 3)) x)) volume :=
      ((hint_t_tail.const_mul (1 / 2)).add (hint_u_tail.const_mul (1 / (6 * δ ^ 2))) |>.add hint_const).const_mul Cχ
    have hbound : |∫ x, u x j * coordDeriv j (chi R) x * Psi (t x)| ≤
        Cχ * ((1 / 2) * (∫ x, tailR.indicator (fun y => |t y| ^ 6) x) +
          (1 / (6 * δ ^ 2)) * (∫ x, tailR.indicator (fun y => |u y j| ^ 6) x)) +
        Cχ * ((64 / 3) * δ) := by
      calc |∫ x, u x j * coordDeriv j (chi R) x * Psi (t x)|
          ≤ ∫ x, |u x j * coordDeriv j (chi R) x * Psi (t x)| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x => u x j * coordDeriv j (chi R) x * Psi (t x))
        _ ≤ ∫ x, Cχ * ((1 / 2) * tailR.indicator (fun y => |t y| ^ 6) x +
              (1 / (6 * δ ^ 2)) * tailR.indicator (fun y => |u y j| ^ 6) x +
              B2.indicator (fun _ => δ / (3 * R ^ 3)) x) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
              hint_rhs (Filter.Eventually.of_forall fun x => ?_)
            change |u x j * coordDeriv j (chi R) x * Psi (t x)| ≤ _
            by_cases hlt : ‖x‖ < R
            · rw [coordDeriv_chi_eq_zero_of_norm_lt hR_pos j hlt]
              simp only [mul_zero, zero_mul, abs_zero]
              have h1 : 0 ≤ tailR.indicator (fun y => |t y| ^ 6) x :=
                Set.indicator_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) 6) x
              have h2 : 0 ≤ tailR.indicator (fun y => |u y j| ^ 6) x :=
                Set.indicator_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) 6) x
              have h3 : 0 ≤ B2.indicator (fun _ : Space => δ / (3 * R ^ 3)) x :=
                Set.indicator_nonneg (fun _ _ => by positivity) x
              positivity
            · by_cases hgt : 2 * R < ‖x‖
              · rw [coordDeriv_chi_eq_zero_of_norm_gt hR_pos j hgt]
                simp only [mul_zero, zero_mul, abs_zero]
                have h1 : 0 ≤ tailR.indicator (fun y => |t y| ^ 6) x :=
                  Set.indicator_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) 6) x
                have h2 : 0 ≤ tailR.indicator (fun y => |u y j| ^ 6) x :=
                  Set.indicator_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) 6) x
                have h3 : 0 ≤ B2.indicator (fun _ : Space => δ / (3 * R ^ 3)) x :=
                  Set.indicator_nonneg (fun _ _ => by positivity) x
                positivity
              · push Not at hlt hgt
                have hx_tail : x ∈ tailR := hlt
                have hx_B2 : x ∈ B2 := by simpa [B2, Metric.mem_closedBall, dist_zero_right] using hgt
                simp only [Set.indicator_of_mem hx_tail, Set.indicator_of_mem hx_B2]
                have hstep1 : |u x j * coordDeriv j (chi R) x * Psi (t x)| ≤
                    Cχ * (|u x j| * |t x| ^ 3 / R) := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (Psi_nonneg (t x))]
                  have hcd := hCχ R hR_pos j x
                  have hPsi := Psi_le_cube (t x)
                  calc |u x j| * |coordDeriv j (chi R) x| * Psi (t x)
                      ≤ |u x j| * (Cχ / R) * |t x| ^ 3 :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hcd (abs_nonneg _)) hPsi
                          (Psi_nonneg _) (by positivity)
                    _ = Cχ * (|u x j| * |t x| ^ 3 / R) := by ring
                have hstep2 := poly_drift_bound (abs_nonneg (u x j)) (abs_nonneg (t x)) hR_pos hδ
                exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hCχ_nonneg)
        _ = Cχ * ((1 / 2) * (∫ x, tailR.indicator (fun y => |t y| ^ 6) x) +
              (1 / (6 * δ ^ 2)) * (∫ x, tailR.indicator (fun y => |u y j| ^ 6) x)) +
            Cχ * ((64 / 3) * δ) := by
            rw [integral_const_mul]
            have hadd1 := integral_add
              ((hint_t_tail.const_mul (1 / 2)).add (hint_u_tail.const_mul (1 / (6 * δ ^ 2)))) hint_const
            simp only [Pi.add_apply] at hadd1
            have hadd2 := integral_add (hint_t_tail.const_mul (1 / 2)) (hint_u_tail.const_mul (1 / (6 * δ ^ 2)))
            have hinner : ∫ x, ((1 / 2) * tailR.indicator (fun y => |t y| ^ 6) x +
                (1 / (6 * δ ^ 2)) * tailR.indicator (fun y => |u y j| ^ 6) x +
                B2.indicator (fun _ => δ / (3 * R ^ 3)) x) =
                ((1 / 2) * (∫ x, tailR.indicator (fun y => |t y| ^ 6) x) +
                (1 / (6 * δ ^ 2)) * (∫ x, tailR.indicator (fun y => |u y j| ^ 6) x)) +
                (64 / 3) * δ := by
              rw [hadd1, hadd2, integral_const_mul, integral_const_mul,
                integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
                Measure.real_def, hvol_B2]
              have hcalc : 64 * R ^ 3 * (δ / (3 * R ^ 3)) = (64 / 3) * δ := by
                field_simp [hR_pos.ne']
              rw [hcalc]
            rw [hinner]
            ring
    have htail_lt : Cχ * ((1 / 2) * (∫ x, tailR.indicator (fun y => |t y| ^ 6) x) +
        (1 / (6 * δ ^ 2)) * (∫ x, tailR.indicator (fun y => |u y j| ^ 6) x)) < ε / 2 := by
      have h := hR0 R hR_geR0
      rw [Real.dist_eq, sub_zero] at h
      exact (le_abs_self _).trans_lt h
    have hconst_le : Cχ * ((64 / 3) * δ) ≤ ε / 3 := by
      dsimp [δ]
      have hpos : 0 < Cχ + 1 := by linarith
      have h1 : Cχ / (Cχ + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have heq : Cχ * ((64 / 3) * (ε / (64 * (Cχ + 1)))) = (ε / 3) * (Cχ / (Cχ + 1)) := by
        field_simp [hpos.ne']
      rw [heq]
      calc (ε / 3) * (Cχ / (Cχ + 1)) ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε / 3 := mul_one _
    linarith
  have hsum_tend : Tendsto (fun R : ℝ =>
      ∑ i : Fin 3, ∫ x, chi R x * psiDeriv (t x) * (g i x) ^ 2) atTop (nhds 0) := by
    have hrhs_tend : Tendsto (fun R : ℝ =>
        -(∑ i : Fin 3, ∫ x, g i x * coordDeriv i (chi R) x * psi (t x)) +
        ∑ j : Fin 3, ∫ x, u x j * coordDeriv j (chi R) x * Psi (t x)) atTop (nhds 0) := by
      have h1 := (tendsto_finsetSum Finset.univ fun i _ => hell_tend i).neg
      have h2 := tendsto_finsetSum Finset.univ fun j _ => hdrift_tend j
      simpa using h1.add h2
    refine hrhs_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (henergy R hR).symm
  -- Deduce that the product of psiDeriv(t) and g vanishes a.e.
  have hpg_zero : ∀ i : Fin 3, ∀ᵐ x ∂volume, psiDeriv (t x) * g i x = 0 := by
    intro i
    have hint_pg : Integrable (fun x => psiDeriv (t x) * (g i x) ^ 2) volume := by
      refine Integrable.mono' ((hg2_int i).const_mul 3)
        ((continuous_psiDeriv.comp_aestronglyMeasurable ht6.aestronglyMeasurable).mul (hg2_int i).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (psiDeriv_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (psiDeriv_le_three _) (sq_nonneg _)
    have hball_zero : ∀ N : ℕ, ∫ x in Metric.closedBall (0 : Space) (N : ℝ),
        psiDeriv (t x) * (g i x) ^ 2 = 0 := by
      intro N
      have hnonneg : 0 ≤ ∫ x in Metric.closedBall (0 : Space) (N : ℝ),
          psiDeriv (t x) * (g i x) ^ 2 :=
        setIntegral_nonneg measurableSet_closedBall fun x _ =>
          mul_nonneg (psiDeriv_nonneg _) (sq_nonneg _)
      have hle_zero : ∫ x in Metric.closedBall (0 : Space) (N : ℝ),
          psiDeriv (t x) * (g i x) ^ 2 ≤ 0 := by
        refine ge_of_tendsto hsum_tend ?_
        filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with R hR
        have hR_pos : 0 < R := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have hterm_nonneg : ∀ k : Fin 3, 0 ≤ ∫ x, chi R x * psiDeriv (t x) * (g k x) ^ 2 :=
          fun k => integral_nonneg fun x =>
            mul_nonneg (mul_nonneg (chi_nonneg R x) (psiDeriv_nonneg _)) (sq_nonneg _)
        have hsingle : ∫ x in Metric.closedBall (0 : Space) (N : ℝ),
            psiDeriv (t x) * (g i x) ^ 2 ≤ ∫ x, chi R x * psiDeriv (t x) * (g i x) ^ 2 := by
          rw [← integral_indicator measurableSet_closedBall]
          have hint_chi : Integrable (fun x => chi R x * psiDeriv (t x) * (g i x) ^ 2) volume := by
            refine Integrable.mono' hint_pg
              (((isTest_continuous (isTest_chi hR_pos)).aestronglyMeasurable.mul
                (continuous_psiDeriv.comp_aestronglyMeasurable ht6.aestronglyMeasurable)).mul
                (hg2_int i).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (chi_nonneg R x) (psiDeriv_nonneg _)) (sq_nonneg _)),
              mul_assoc]
            calc chi R x * (psiDeriv (t x) * (g i x) ^ 2)
                ≤ 1 * (psiDeriv (t x) * (g i x) ^ 2) :=
                  mul_le_mul_of_nonneg_right (chi_le_one R x) (mul_nonneg (psiDeriv_nonneg _) (sq_nonneg _))
              _ = psiDeriv (t x) * (g i x) ^ 2 := one_mul _
          refine integral_mono (hint_pg.indicator measurableSet_closedBall) hint_chi fun x => ?_
          by_cases hx : x ∈ Metric.closedBall (0 : Space) (N : ℝ)
          · simp only [Set.indicator_of_mem hx]
            have hxR : ‖x‖ ≤ R := by
              have hmem : ‖x‖ ≤ (N : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
              linarith
            rw [chi_eq_one_of_norm_le hR_pos hxR, one_mul]
          · simp only [Set.indicator_of_notMem hx]
            exact mul_nonneg (mul_nonneg (chi_nonneg R x) (psiDeriv_nonneg _)) (sq_nonneg _)
        exact hsingle.trans (Finset.single_le_sum (fun k _ => hterm_nonneg k) (Finset.mem_univ i))
      linarith
    have hae_ball : ∀ N : ℕ, ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : Space) (N : ℝ) →
        psiDeriv (t x) * (g i x) ^ 2 = 0 := by
      intro N
      have h0 := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => mul_nonneg (psiDeriv_nonneg (t x)) (sq_nonneg (g i x)))
        hint_pg.integrableOn).mp (hball_zero N)
      change ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : Space) (N : ℝ)),
        psiDeriv (t x) * (g i x) ^ 2 = 0 at h0
      rwa [ae_restrict_iff' measurableSet_closedBall] at h0
    have hae_all : ∀ᵐ x ∂volume, ∀ N : ℕ, x ∈ Metric.closedBall (0 : Space) (N : ℝ) →
        psiDeriv (t x) * (g i x) ^ 2 = 0 := ae_all_iff.mpr hae_ball
    filter_upwards [hae_all] with x hx
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    have hsq := hx N (by simpa [Metric.mem_closedBall, dist_zero_right] using hN)
    rcases mul_eq_zero.mp hsq with h1 | h2
    · rw [h1, zero_mul]
    · rw [sq_eq_zero_iff.mp h2, mul_zero]
  -- Step 5: Weak gradient of h := psi ∘ t is 0, so mollifications are constant 0, hence t = 0 a.e.
  let h : Space → ℝ := fun x => psi (t x)
  have hh6 : MemLp h 6 volume := by
    refine MemLp.mono ht6 (continuous_psi.comp_aestronglyMeasurable ht6.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    simpa only [Real.norm_eq_abs] using abs_psi_le_abs (t x)
  have hh_weak : ∀ (i : Fin 3) (φ : Space → ℝ), IsTest φ →
      ∫ x, h x * coordDeriv i φ x = -(∫ x, (0 : ℝ) * φ x) := by
    intro i φ hφ
    simp only [zero_mul, integral_zero, neg_zero]
    have hlhs_tend : Tendsto (fun k => ∫ x, coordDeriv i φ x * psi (mollify (ns k) t x)) atTop
        (nhds (∫ x, coordDeriv i φ x * psi (t x))) :=
      tendsto_integral_mul_comp_ae
        ((isTest_continuous (isTest_coordDeriv hφ i)).integrable_of_hasCompactSupport
          (isTest_coordDeriv hφ i).2)
        continuous_psi abs_psi_le_one htn_meas hns_ae
    have hrhs_tend : Tendsto (fun k => -(∫ x, φ x * psiDeriv (mollify (ns k) t x) * mollify (ns k) (g i) x))
        atTop (nhds (-(∫ x, φ x * psiDeriv (t x) * g i x))) :=
      (tendsto_integral_mul_comp_L2 (by norm_num : (0 : ℝ) ≤ 3)
        (isTest_memLp hφ 2) (hg2 i) (fun k => hgn_lp2 k i) (hg_moll_tend i)
        continuous_psiDeriv abs_psiDeriv_le_three htn_meas hns_ae).neg
    have heq_k : ∀ k : ℕ, (∫ x, coordDeriv i φ x * psi (mollify (ns k) t x)) =
        -(∫ x, φ x * psiDeriv (mollify (ns k) t x) * mollify (ns k) (g i) x) := by
      intro k
      have hpsi_t1 : ContDiff ℝ 1 (fun y => psi (mollify (ns k) t y)) :=
        (contDiff_psi.comp (htn_smooth k)).of_le (by simp)
      have hibp := integral_mul_coordDeriv_eq_neg hpsi_t1 hφ i
      have htn1 : ContDiff ℝ 1 (mollify (ns k) t) := (htn_smooth k).of_le (by simp)
      have hcd : ∀ x, coordDeriv i (fun y => psi (mollify (ns k) t y)) x =
          psiDeriv (mollify (ns k) t x) * mollify (ns k) (g i) x := by
        intro x
        rw [coordDeriv_comp_real i (hasDerivAt_psi (mollify (ns k) t x))
          (htn1.differentiable (by simp) x), htn_cd k i x]
      have h1 : (∫ x, coordDeriv i φ x * psi (mollify (ns k) t x)) =
          ∫ x, psi (mollify (ns k) t x) * coordDeriv i φ x := by
        congr 1; ext x; ring
      rw [h1, hibp]
      congr 1; congr 1; ext x; rw [hcd x]; ring
    have hrhs_tend' : Tendsto (fun k => ∫ x, coordDeriv i φ x * psi (mollify (ns k) t x)) atTop
        (nhds (-(∫ x, φ x * psiDeriv (t x) * g i x))) := by
      simpa only [← heq_k] using hrhs_tend
    have hlim := tendsto_nhds_unique hlhs_tend hrhs_tend'
    have hzero_int : (∫ x, φ x * psiDeriv (t x) * g i x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hpg_zero i] with x hx
      change φ x * psiDeriv (t x) * g i x = 0
      rw [mul_assoc, hx, mul_zero]
    rw [hzero_int, neg_zero] at hlim
    have hcomm : (∫ x, h x * coordDeriv i φ x) = ∫ x, coordDeriv i φ x * psi (t x) := by
      congr 1; ext x; ring
    rw [hcomm, hlim]
  have hh_loc : LocallyIntegrable h volume := hh6.locallyIntegrable (by norm_num)
  have hmoll_zero : ∀ n : ℕ, mollify n h = 0 := by
    intro n
    have hfderiv_zero : ∀ x : Space, fderiv ℝ (mollify n h) x = 0 := by
      intro x
      ext v
      have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp only [ContinuousLinearMap.map_smul, zero_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hcd : (fderiv ℝ (mollify n h) x) (Pi.single i (1 : ℝ)) = 0 := by
        change coordDeriv i (mollify n h) x = 0
        rw [coordDeriv_mollify_of_weakDeriv n hh_loc i (hh_weak i) x, mollify_eq_integral]
        simp
      rw [hcd, mul_zero]
    have hconst : ∀ x : Space, mollify n h x = mollify n h 0 := fun x =>
      is_const_of_fderiv_eq_zero ((contDiff_mollify n hh_loc).differentiable (by simp))
        hfderiv_zero x 0
    have hc_zero : mollify n h 0 = 0 := by
      by_contra hne
      have hh6' : MemLp h (ENNReal.ofReal 6) volume := by simpa using hh6
      have hml := memLp_mollify n (by norm_num : (1 : ℝ) < 6) hh6'
      have heq_const : mollify n h = fun _ => mollify n h 0 := funext hconst
      rw [heq_const] at hml
      have hne_top : eLpNorm (fun _ : Space => mollify n h 0) (ENNReal.ofReal 6) volume < ⊤ := hml.2
      have hvol_ne : (volume : Measure Space) ≠ 0 := by
        intro h0
        have := volume_univ_space
        rw [h0] at this
        simp at this
      rw [eLpNorm_const (mollify n h 0) (by norm_num : ENNReal.ofReal 6 ≠ 0) hvol_ne,
        volume_univ_space, ENNReal.top_rpow_of_pos (by norm_num),
        ENNReal.mul_top (by simp [hne])] at hne_top
      exact lt_irrefl ⊤ hne_top
    ext x
    rw [hconst x, hc_zero]
    rfl
  have hh6' : MemLp h (ENNReal.ofReal 6) volume := by simpa using hh6
  have htend_h := tendsto_eLpNorm_mollify (by norm_num : (1 : ℝ) < 6) hh6'
  have heLp_h_eq : ∀ n : ℕ, eLpNorm (mollify n h - h) (ENNReal.ofReal 6) volume =
      eLpNorm h (ENNReal.ofReal 6) volume := by
    intro n
    rw [hmoll_zero n, zero_sub, eLpNorm_neg]
  simp_rw [heLp_h_eq] at htend_h
  have heLp_zero : eLpNorm h (ENNReal.ofReal 6) volume = 0 :=
    tendsto_nhds_unique tendsto_const_nhds htend_h
  have hh_ae : h =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff hh6.aestronglyMeasurable (by norm_num)).mp heLp_zero
  filter_upwards [hh_ae] with x hx
  exact (psi_eq_zero_iff (t x)).mp hx

end OMA.Proof_arxiv_2603_16658_R1_H1

theorem OMA.solution : OMA.R_arxiv_2603_16658_R1.H1 := by
  exact OMA.Proof_arxiv_2603_16658_R1_H1.H1_proof

