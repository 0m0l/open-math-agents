import OMAReductions.R_Dickson_generalized_twin_primes_R2

/-!
Proof of `OMA.R_Dickson_generalized_twin_primes_R2.H1` via a self-contained rectangular
Newman-Zagier Tauberian proof of the Prime Number Theorem (`Chebyshev.psi x / x → 1`)
and Chebyshev's `theta` asymptotic on translated dyadic odd blocks.
-/

open Finset Filter MeasureTheory Complex Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace OMA_Dickson_R2_H1_Proof

/- ### Section 1: Rectangular Newman-Zagier Tauberian Theorem -/

/-- Counterclockwise boundary integral of `f` around the rectangle `[a, b] x [c, d]`. -/
noncomputable def rectB (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
  I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

private lemma hasDerivAt_arctan_div {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (a / (a ^ 2 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t / a) (1 / a) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const a⁻¹
  have h2 := (Real.hasDerivAt_arctan (x / a)).comp x h1
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hden : a ^ 2 + x ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg ha2 (sq_nonneg x)).ne'
  have heq : 1 / (1 + (x / a) ^ 2) * (1 / a) = a / (a ^ 2 + x ^ 2) := by
    have hrew : 1 + (x / a) ^ 2 = (a ^ 2 + x ^ 2) / a ^ 2 := by field_simp [ha]
    rw [hrew]
    field_simp [ha, hden]
  rw [heq] at h2
  exact h2

private lemma hasDerivAt_half_log_sq_add {a : ℝ} (ha : a ≠ 0) (y : ℝ) :
    HasDerivAt (fun t : ℝ => (2 : ℝ)⁻¹ * Real.log (a ^ 2 + t ^ 2))
      (y / (a ^ 2 + y ^ 2)) y := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hpos : 0 < a ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)
  have h1 : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (0 + (2 : ℕ) * y ^ (2 - 1)) y :=
    (hasDerivAt_const y (a ^ 2)).add (hasDerivAt_pow 2 y)
  have h2 := (h1.log hpos.ne').const_mul (2 : ℝ)⁻¹
  have heq : (2 : ℝ)⁻¹ * ((0 + (2 : ℕ) * y ^ (2 - 1)) / (a ^ 2 + y ^ 2)) = y / (a ^ 2 + y ^ 2) := by
    simp only [zero_add, Nat.cast_ofNat]
    ring
  rw [heq] at h2
  exact h2

private lemma integral_real_div_sq_add {a c d : ℝ} (ha : a ≠ 0) :
    (∫ t : ℝ in c..d, a / (a ^ 2 + t ^ 2)) = Real.arctan (d / a) - Real.arctan (c / a) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_arctan_div ha x) ?_
  refine Continuous.intervalIntegrable ?_ c d
  exact continuous_const.div (continuous_const.add (continuous_pow 2))
    (fun x => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg x)).ne')

private lemma integral_real_id_div_sq_add_symm {a R : ℝ} (ha : a ≠ 0) :
    (∫ y : ℝ in (-R)..R, y / (a ^ 2 + y ^ 2)) = 0 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (fun y _ => hasDerivAt_half_log_sq_add ha y)
    (Continuous.intervalIntegrable
      (continuous_id.div (continuous_const.add (continuous_pow 2))
        (fun y => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne')) _ _)
  rw [h]
  simp

private lemma integral_inv_vertical {a R : ℝ} (ha : a ≠ 0) :
    I * (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹) =
      (2 * Real.arctan (R / a) : ℝ) * I := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have heq : ∀ y : ℝ, I * ((a : ℂ) + (y : ℂ) * I)⁻¹ =
      ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ) + ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
    intro y
    have hpos : (a ^ 2 + y ^ 2 : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne'
    have hposC : ((a : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos
    have hne : (a : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      exact ha hre
    rw [mul_inv_eq_iff_eq_mul₀ hne]
    push_cast
    field_simp [hposC]
    linear_combination -(a : ℂ) * (y : ℂ) * I_sq
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [heq]
  have hint1 : IntervalIntegrable (fun y : ℝ => ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-R) R :=
    (Complex.continuous_ofReal.comp (continuous_id.div
      (continuous_const.add (continuous_pow 2))
      (fun y => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne'))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun y : ℝ => ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) * I) volume (-R) R :=
    ((Complex.continuous_ofReal.comp (continuous_const.div
      (continuous_const.add (continuous_pow 2))
      (fun y => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne'))).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_real_id_div_sq_add_symm ha, integral_real_div_sq_add ha]
  simp only [ofReal_zero, zero_add, neg_div, Real.arctan_neg, sub_neg_eq_add]
  push_cast
  ring

private lemma rectB_inv_eq {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    rectB (fun z => z⁻¹) (-δ) R (-R) R = 2 * (Real.pi : ℂ) * I := by
  unfold rectB
  have hint_bot : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) volume (-δ) R := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.inv₀ (by fun_prop) fun x h0 => ?_
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hint_top : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (R : ℂ) * I)⁻¹) volume (-δ) R := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.inv₀ (by fun_prop) fun x h0 => ?_
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hhoriz : (∫ x : ℝ in (-δ)..R, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) + (R : ℂ) * I)⁻¹) =
      ((2 * (Real.arctan 1 + Real.arctan (δ / R)) : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_sub hint_bot hint_top]
    have heq : ∀ x : ℝ, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + (R : ℂ) * I)⁻¹ =
        (2 : ℂ) * I * ((R / (R ^ 2 + x ^ 2) : ℝ) : ℂ) := by
      intro x
      have hpos : (R ^ 2 + x ^ 2 : ℝ) ≠ 0 := by positivity
      have hposC : ((R : ℂ) ^ 2 + (x : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos
      have h1 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have h2 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have hprod : ((x : ℂ) - (R : ℂ) * I) * ((x : ℂ) + (R : ℂ) * I) = (R : ℂ) ^ 2 + (x : ℂ) ^ 2 := by
        linear_combination -(R : ℂ) ^ 2 * I_sq
      push_cast
      rw [show (x : ℂ) + -(R : ℂ) * I = (x : ℂ) - (R : ℂ) * I by ring,
        inv_sub_inv h1 h2, hprod]
      field_simp [hposC]
      ring
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_real_div_sq_add hR.ne', div_self hR.ne', neg_div, Real.arctan_neg, sub_neg_eq_add]
    push_cast
    ring
  rw [hhoriz, integral_inv_vertical hR.ne', integral_inv_vertical (neg_ne_zero.mpr hδ.ne')]
  rw [div_self hR.ne', div_neg, Real.arctan_neg, Real.arctan_one]
  have hinv : Real.arctan (R / δ) = Real.pi / 2 - Real.arctan (δ / R) := by
    have := Real.arctan_inv_of_pos (div_pos hδ hR)
    rwa [inv_div] at this
  rw [hinv]
  push_cast
  ring

private lemma rectB_eq_zero_of_diff {f : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : DifferentiableOn ℂ f (Set.Icc a b ×ℂ Set.Icc c d)) :
    rectB f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
    add_im, mul_im, zero_add, Set.uIcc_of_le hab, Set.uIcc_of_le hcd, smul_eq_mul] at h
  exact h hf

private lemma rectB_cauchy_zero {h : ℂ → ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U)
    (hh : DifferentiableOn ℂ h U) :
    rectB (fun z => h z / z) (-δ) R (-R) R = 2 * (Real.pi : ℂ) * I * h 0 := by
  have h0_mem : (0 : ℂ) ∈ U := hsub ⟨by simp [hδ.le, hR.le], by simp [hR.le]⟩
  have hQ_diff : DifferentiableOn ℂ (dslope h 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0_mem)).mpr hh
  have hQ_zero : rectB (dslope h 0) (-δ) R (-R) R = 0 :=
    rectB_eq_zero_of_diff (by linarith) (by linarith) (hQ_diff.mono hsub)
  have h_eq : ∀ z : ℂ, z ≠ 0 → dslope h 0 z = h z / z - h 0 * z⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, sub_div, div_eq_mul_inv]
    ring
  have hcont_h : ContinuousOn h (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) :=
    (hh.mono hsub).continuousOn
  have hint_edge_horiz : ∀ y : ℝ, y = -R ∨ y = R →
      IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (y : ℂ) * I) / ((x : ℂ) + (y : ℂ) * I)) volume (-δ) R ∧
      IntervalIntegrable (fun x : ℝ => h 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹) volume (-δ) R := by
    intro y hy
    have hy0 : y ≠ 0 := by rcases hy with rfl | rfl <;> linarith
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; exact hy0 this
    have hmem : ∀ x ∈ Set.uIcc (-δ) R, (x : ℂ) + (y : ℂ) * I ∈ Set.Icc (-δ) R ×ℂ Set.Icc (-R) R := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      refine ⟨by simpa using hx, ?_⟩
      rcases hy with rfl | rfl <;> simp [hR.le]
    have hc1 : ContinuousOn (fun x : ℝ => h ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc (-δ) R) :=
      hcont_h.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn hmem
    have hc2 : ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹) (Set.uIcc (-δ) R) :=
      (Continuous.inv₀ (by fun_prop) hne).continuousOn
    exact ⟨(hc1.div (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) _)
      (fun x _ => hne x)).intervalIntegrable,
      (continuousOn_const.mul hc2).intervalIntegrable⟩
  have hint_edge_vert : ∀ x : ℝ, x = -δ ∨ x = R →
      IntervalIntegrable (fun y : ℝ => h ((x : ℂ) + (y : ℂ) * I) / ((x : ℂ) + (y : ℂ) * I)) volume (-R) R ∧
      IntervalIntegrable (fun y : ℝ => h 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹) volume (-R) R := by
    intro x hx
    have hx0 : x ≠ 0 := by rcases hx with rfl | rfl <;> linarith
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 => by
      have := congrArg Complex.re h0; simp at this; exact hx0 this
    have hmem : ∀ y ∈ Set.uIcc (-R) R, (x : ℂ) + (y : ℂ) * I ∈ Set.Icc (-δ) R ×ℂ Set.Icc (-R) R := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      refine ⟨?_, by simpa using hy⟩
      rcases hx with rfl | rfl <;> constructor <;> simp <;> linarith
    have hc1 : ContinuousOn (fun y : ℝ => h ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc (-R) R) :=
      hcont_h.comp (by fun_prop : Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn hmem
    have hc2 : ContinuousOn (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹) (Set.uIcc (-R) R) :=
      (Continuous.inv₀ (by fun_prop) hne).continuousOn
    exact ⟨(hc1.div (by fun_prop : ContinuousOn (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) _)
      (fun y _ => hne y)).intervalIntegrable,
      (continuousOn_const.mul hc2).intervalIntegrable⟩
  have hB : rectB (dslope h 0) (-δ) R (-R) R =
      rectB (fun z => h z / z) (-δ) R (-R) R - h 0 * rectB (fun z => z⁻¹) (-δ) R (-R) R := by
    unfold rectB
    have hb1 : ∀ x : ℝ, dslope h 0 ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
        h ((x : ℂ) + ((-R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I) -
        h 0 * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹ := fun x => h_eq _ (fun h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)
    have hb2 : ∀ x : ℝ, dslope h 0 ((x : ℂ) + (R : ℂ) * I) =
        h ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I) -
        h 0 * ((x : ℂ) + (R : ℂ) * I)⁻¹ := fun x => h_eq _ (fun h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)
    have hb3 : ∀ y : ℝ, dslope h 0 ((R : ℂ) + (y : ℂ) * I) =
        h ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I) -
        h 0 * ((R : ℂ) + (y : ℂ) * I)⁻¹ := fun y => h_eq _ (fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)
    have hb4 : ∀ y : ℝ, dslope h 0 (((-δ : ℝ) : ℂ) + (y : ℂ) * I) =
        h (((-δ : ℝ) : ℂ) + (y : ℂ) * I) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I) -
        h 0 * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => h_eq _ (fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)
    simp_rw [hb1, hb2, hb3, hb4]
    rw [intervalIntegral.integral_sub (hint_edge_horiz (-R) (Or.inl rfl)).1
          (hint_edge_horiz (-R) (Or.inl rfl)).2,
        intervalIntegral.integral_sub (hint_edge_horiz R (Or.inr rfl)).1
          (hint_edge_horiz R (Or.inr rfl)).2,
        intervalIntegral.integral_sub (hint_edge_vert R (Or.inr rfl)).1
          (hint_edge_vert R (Or.inr rfl)).2,
        intervalIntegral.integral_sub (hint_edge_vert (-δ) (Or.inl rfl)).1
          (hint_edge_vert (-δ) (Or.inl rfl)).2]
    simp only [intervalIntegral.integral_const_mul]
    ring
  rw [hB, rectB_inv_eq hδ hR, sub_eq_zero] at hQ_zero
  rw [hQ_zero, mul_comm]

private lemma differentiable_laplace_trunc {f : ℝ → ℂ} {M T : ℝ} (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) :
    Differentiable ℂ (fun z : ℂ => ∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => f t * Complex.exp (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t => f t * (-(t : ℂ) * Complex.exp (-z * (t : ℂ)))
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bdd 0 le_rfl)
  let B : ℝ := M * T * Real.exp ((‖z₀‖ + 1) * T)
  have hmeas_uIoc : AEStronglyMeasurable f (volume.restrict (Set.uIoc 0 T)) := by
    rw [Set.uIoc_of_le hT]
    exact hf_meas.mono_set Set.Ioc_subset_Ioi_self
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc 0 T)) := fun z =>
    hmeas_uIoc.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
  have hF_int : IntervalIntegrable (F z₀) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Integrable.mono' (g := fun _ : ℝ => M * Real.exp (‖z₀‖ * T))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by rw [← Set.uIoc_of_le hT]; exact hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have h1 : -z₀.re ≤ ‖z₀‖ := (neg_le_abs z₀.re).trans (Complex.abs_re_le_norm z₀)
      nlinarith [ht.1, ht.2, norm_nonneg z₀]
    exact mul_le_mul (hf_bdd t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hM0
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 T)) :=
    hmeas_uIoc.mul (((continuous_neg.comp Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ B := by
    refine Filter.Eventually.of_forall fun t ht z hz => ?_
    rw [Set.uIoc_of_le hT] at ht
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := Metric.mem_ball.mp hz
      have htri := norm_sub_norm_le z z₀
      rw [dist_eq_norm] at this
      linarith
    simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
      Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have h1 : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
      nlinarith [ht.1, ht.2, norm_nonneg z₀]
    have hstep1 : t * Real.exp (-z * (t : ℂ)).re ≤ T * Real.exp ((‖z₀‖ + 1) * T) :=
      mul_le_mul ht.2 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hT
    calc
      ‖f t‖ * (t * Real.exp (-z * (t : ℂ)).re)
        ≤ M * (T * Real.exp ((‖z₀‖ + 1) * T)) :=
          mul_le_mul (hf_bdd t ht.1.le) hstep1 (mul_nonneg ht.1.le (Real.exp_pos _).le) hM0
      _ = B := by ring
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    refine Filter.Eventually.of_forall fun t _ z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * (t : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * -(t : ℂ)) z := h1.cexp
    simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (f t)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) (Filter.Eventually.of_forall hF_meas)
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2.differentiableAt

private lemma integral_Ioi_exp_neg_mul {a T : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Set.Ioi T, Real.exp (-a * t)) = Real.exp (-a * T) / a := by
  have hderiv : ∀ t ∈ Set.Ici T,
      HasDerivAt (fun x : ℝ => -Real.exp (-a * x) / a) (Real.exp (-a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ => -Real.exp (-a * x) / a) (-(Real.exp (-a * t) * -a) / a) t :=
      ((h1.exp).neg).div_const a
    rw [show -(Real.exp (-a * t) * -a) / a = Real.exp (-a * t) by
      rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ ha.ne']] at h2
    exact h2
  have htend : Tendsto (fun x : ℝ => -Real.exp (-a * x) / a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -a * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    have h2 := Real.tendsto_exp_atBot.comp h1
    simpa using (h2.neg).div_const a
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) T) htend
  rw [h]
  ring

private lemma norm_laplace_tail_le {f : ℝ → ℂ} {M T : ℝ} (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) :
    ‖(∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) -
      (∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ)))‖ ≤
      M * Real.exp (-z.re * T) / z.re := by
  have hre : ∀ t : ℝ, (-z * (t : ℂ)).re = -z.re * t := fun t => by simp [neg_mul]
  have hint_all : IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
    refine Integrable.mono'
      (g := fun t : ℝ => M * Real.exp (-z.re * t))
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul M)
      (hf_meas.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp, hre]
    exact mul_le_mul_of_nonneg_right (hf_bdd t ht.le) (Real.exp_pos _).le
  have hsplit : (∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) =
      (∫ t : ℝ in Set.Ioc (0 : ℝ) T, f t * Complex.exp (-z * (t : ℂ))) +
      (∫ t : ℝ in Set.Ioi T, f t * Complex.exp (-z * (t : ℂ))) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi hT)), Set.Ioc_union_Ioi_eq_Ioi hT]
  rw [intervalIntegral.integral_of_le hT, hsplit, add_sub_cancel_left]
  calc
    ‖∫ t : ℝ in Set.Ioi T, f t * Complex.exp (-z * (t : ℂ))‖
      ≤ ∫ t : ℝ in Set.Ioi T, ‖f t * Complex.exp (-z * (t : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Set.Ioi T, M * Real.exp (-z.re * t) := by
        refine setIntegral_mono_on (hint_all.mono_set (Set.Ioi_subset_Ioi hT)).norm
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) T).const_mul M) measurableSet_Ioi ?_
        intro t ht
        rw [norm_mul, Complex.norm_exp, hre]
        exact mul_le_mul_of_nonneg_right (hf_bdd t (hT.trans ht.le)) (Real.exp_pos _).le
    _ = M * Real.exp (-z.re * T) / z.re := by
        rw [integral_const_mul, integral_Ioi_exp_neg_mul hz, mul_div_assoc]

private lemma norm_exp_mul_laplace_trunc_le {f : ℝ → ℂ} {M T : ℝ} (hT : 0 ≤ T)
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) {z : ℂ} (hz : z.re < 0) :
    ‖Complex.exp ((T : ℂ) * z) *
      (∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ)))‖ ≤ M / (-z.re) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bdd 0 le_rfl)
  have ha : 0 < -z.re := neg_pos.mpr hz
  have hre : ∀ t : ℝ, (-z * (t : ℂ)).re = (-z.re) * t := fun t => by simp [neg_mul]
  have h_int : (∫ t : ℝ in (0 : ℝ)..T, M * Real.exp ((-z.re) * t)) =
      M * (Real.exp ((-z.re) * T) - 1) / (-z.re) := by
    rw [intervalIntegral.integral_const_mul]
    have hderiv : ∀ t ∈ Set.uIcc 0 T,
        HasDerivAt (fun x : ℝ => Real.exp ((-z.re) * x) / (-z.re)) (Real.exp ((-z.re) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (-z.re) * x) (-z.re) t := by
        simpa using (hasDerivAt_id t).const_mul (-z.re)
      have h2 : HasDerivAt (fun x : ℝ => Real.exp ((-z.re) * x) / (-z.re))
          (Real.exp ((-z.re) * t) * (-z.re) / (-z.re)) t := (h1.exp).div_const (-z.re)
      rw [mul_div_cancel_right₀ _ ha.ne'] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hbound : ‖∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖ ≤
      M * Real.exp ((-z.re) * T) / (-z.re) := by
    calc
      ‖∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖
        ≤ ∫ t : ℝ in (0 : ℝ)..T, M * Real.exp ((-z.re) * t) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hT ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          refine Filter.Eventually.of_forall fun t ht => ?_
          rw [norm_mul, Complex.norm_exp, hre]
          exact mul_le_mul_of_nonneg_right (hf_bdd t ht.1.le) (Real.exp_pos _).le
      _ = M * (Real.exp ((-z.re) * T) - 1) / (-z.re) := h_int
      _ ≤ M * Real.exp ((-z.re) * T) / (-z.re) := by
          gcongr
          linarith
  rw [norm_mul, Complex.norm_exp]
  have hreT : ((T : ℂ) * z).re = T * z.re := by simp
  rw [hreT]
  calc
    Real.exp (T * z.re) * ‖∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖
      ≤ Real.exp (T * z.re) * (M * Real.exp ((-z.re) * T) / (-z.re)) :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = M / (-z.re) := by
        rw [mul_div_assoc', ← mul_assoc, mul_comm (Real.exp (T * z.re)) M, mul_assoc,
          ← Real.exp_add]
        have : T * z.re + (-z.re) * T = 0 := by ring
        rw [this, Real.exp_zero, mul_one]

/-- The Newman kernel `z⁻¹ + z / R^2`. -/
noncomputable def newmanK (R : ℝ) (z : ℂ) : ℂ := z⁻¹ + z / (R : ℂ) ^ 2

private lemma norm_newmanK_horiz {R x sgn : ℝ} (hR : 0 < R) (hx : |x| ≤ R)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ‖newmanK R ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * |x| / R ^ 2 := by
  set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hz_ne : z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [z] at him
    rcases hsgn with rfl | rfl <;> simp [hR.ne'] at him
  have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hK : newmanK R z = ((x : ℂ) * ((x : ℂ) + (2 * sgn * R : ℝ) * I)) / ((R : ℂ) ^ 2 * z) := by
    unfold newmanK
    field_simp [hz_ne, hR_ne]
    simp only [z]
    push_cast
    ring_nf
    simp only [I_sq]
    have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn2
    linear_combination (R : ℂ) ^ 2 * (-hsgnC)
  rw [hK, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have h1 : ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖ ≤ 3 * R := by
    calc
      ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖
        ≤ ‖(x : ℂ)‖ + ‖((2 * sgn * R : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + |2 * sgn * R| := by simp [Complex.norm_real]
      _ ≤ R + 2 * R := by
          have : |2 * sgn * R| = 2 * R := by
            rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
          linarith
      _ = 3 * R := by ring
  have h2 : R ≤ ‖z‖ := by
    have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hzim : |z.im| = R := by
      simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
    linarith
  calc
    |x| * ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖ / (R ^ 2 * ‖z‖)
      ≤ |x| * (3 * R) / (R ^ 2 * R) := by gcongr
    _ = 3 * |x| / R ^ 2 := by field_simp [hR.ne']

private lemma norm_newmanK_vert {R y sgn : ℝ} (hR : 0 < R) (hy : |y| ≤ R)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ‖newmanK R (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 3 / R := by
  set z : ℂ := ((sgn * R : ℝ) : ℂ) + (y : ℂ) * I
  have hz_ge : R ≤ ‖z‖ := by
    have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hzre : |z.re| = R := by
      simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero]
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
    linarith
  have hz_le : ‖z‖ ≤ 2 * R := by
    calc
      ‖z‖ ≤ ‖((sgn * R : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |sgn * R| + |y| := by simp [Complex.norm_real]
      _ ≤ R + R := by
          have : |sgn * R| = R := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
          linarith
      _ = 2 * R := by ring
  unfold newmanK
  calc
    ‖z⁻¹ + z / (R : ℂ) ^ 2‖
      ≤ ‖z⁻¹‖ + ‖z / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = ‖z‖⁻¹ + ‖z‖ / R ^ 2 := by
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    _ ≤ R⁻¹ + (2 * R) / R ^ 2 := by gcongr
    _ = 3 / R := by field_simp [hR.ne']; ring

private lemma newman_tauberian {f : ℝ → ℂ} {g : ℂ → ℂ} {M : ℝ} {U : Set ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M)
    (hU_open : IsOpen U)
    (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_eq : ∀ z : ℂ, 0 < z.re →
      g z = ∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, f t) atTop (𝓝 (g 0)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bdd 0 le_rfl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR_pos, hR_big⟩ : ∃ R : ℝ, 0 < R ∧ 24 * M / (2 * Real.pi * R) < ε / 2 := by
    refine ⟨max 1 (48 * M / (Real.pi * ε) + 1), by positivity, ?_⟩
    have hR1 : 48 * M / (Real.pi * ε) < max 1 (48 * M / (Real.pi * ε) + 1) := by
      have : 48 * M / (Real.pi * ε) < 48 * M / (Real.pi * ε) + 1 := by linarith
      exact this.trans_le (le_max_right _ _)
    have hRpos : 0 < max 1 (48 * M / (Real.pi * ε) + 1) := by positivity
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < Real.pi * ε)).mp hR1
    nlinarith [Real.pi_pos]
  have hK_comp : IsCompact (Set.Icc (0 : ℝ) R ×ℂ Set.Icc (-R) R) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : Set.Icc (0 : ℝ) R ×ℂ Set.Icc (-R) R ⊆ U := fun z hz => hU_sub hz.1.1
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
  set δ : ℝ := min (δ₀ / 2) R
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) hR_pos
  have hδ_le_R : δ ≤ R := min_le_right _ _
  have hrect_sub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    by_cases hre : 0 ≤ z.re
    · exact hU_sub hre
    · push Not at hre
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨(0 : ℂ) + (z.im : ℂ) * I, ⟨by simp [hR_pos.le], by simpa using hz.2⟩, ?_⟩
      have hdist : dist z ((0 : ℂ) + (z.im : ℂ) * I) = |z.re| := by
        rw [dist_eq_norm]
        have hsub : z - ((0 : ℂ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      rw [hdist, abs_of_neg hre]
      have h1 : -z.re ≤ δ := by linarith [hz.1.1]
      have h2 : δ ≤ δ₀ / 2 := min_le_left _ _
      linarith
  have hKg_cont : ContinuousOn (fun z => newmanK R z * g z)
      ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by
    have hK_cont : ContinuousOn (newmanK R) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
      (continuousOn_inv₀.mono fun z hz => hz.2).add (continuousOn_id.div_const _)
    exact hK_cont.mul ((hg_diff.mono hrect_sub).continuousOn.mono Set.sdiff_subset)
  have h_top_bdd : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x ∈ Set.Icc (-δ) 0,
      ‖newmanK R ((x : ℂ) + (R : ℂ) * I) * g ((x : ℂ) + (R : ℂ) * I)‖ ≤ C₁ := by
    have hc : ContinuousOn (fun x : ℝ => newmanK R ((x : ℂ) + (R : ℂ) * I) * g ((x : ℂ) + (R : ℂ) * I))
        (Set.Icc (-δ) 0) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (R : ℂ) * I)).continuousOn ?_
      intro x hx
      refine ⟨⟨⟨by simpa using hx.1, by simp; linarith [hx.2, hR_pos]⟩, by simp [hR_pos.le]⟩, ?_⟩
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  have h_bot_bdd : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x ∈ Set.Icc (-δ) 0,
      ‖newmanK R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ C₂ := by
    have hc : ContinuousOn (fun x : ℝ => newmanK R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
        g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-δ) 0) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + ((-R : ℝ) : ℂ) * I)).continuousOn ?_
      intro x hx
      refine ⟨⟨⟨by simpa using hx.1, by simp; linarith [hx.2, hR_pos]⟩, by simp [hR_pos.le]⟩, ?_⟩
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  have h_left_bdd : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ y ∈ Set.Icc (-R) R,
      ‖newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ C₃ := by
    have hc : ContinuousOn (fun y : ℝ => newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
        g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun y : ℝ => ((-δ : ℝ) : ℂ) + (y : ℂ) * I)).continuousOn ?_
      intro y hy
      refine ⟨⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩, ?_⟩
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩
  obtain ⟨C₁, hC₁, hC₁_le⟩ := h_top_bdd
  obtain ⟨C₂, hC₂, hC₂_le⟩ := h_bot_bdd
  obtain ⟨C₃, hC₃, hC₃_le⟩ := h_left_bdd
  have hG3_tend : Tendsto (fun T : ℝ => ((C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ)) / (2 * Real.pi))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (C₁ + C₂) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun T : ℝ => 2 * R * C₃ * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have ha : Tendsto (fun T : ℝ => -T * δ) atTop atBot := by
        have hrew : (fun T : ℝ => -T * δ) = (fun T : ℝ => (-δ) * T) := by ext T; ring
        rw [hrew]
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp ha).const_mul (2 * R * C₃)
    simpa using (h1.add h2).div_const (2 * Real.pi)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hG3_tend.eventually (gt_mem_nhds (half_pos hε))] with T hT_pos hT_err
  set gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))
  have hgT_diff : Differentiable ℂ gT := differentiable_laplace_trunc hT_pos.le hf_meas hf_bdd
  have hgT0 : gT 0 = ∫ t : ℝ in (0 : ℝ)..T, f t := by simp [gT]
  rw [dist_comm, dist_eq_norm, ← hgT0]
  let h : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2) * (g z - gT z)
  have hh_diff : DifferentiableOn ℂ h U := by
    refine (((Differentiable.cexp (differentiable_id.const_mul (T : ℂ))).mul
      (differentiable_const 1 |>.add ((differentiable_pow 2).div_const ((R : ℂ) ^ 2)))).differentiableOn).mul
      (hg_diff.sub hgT_diff.differentiableOn)
  have hh0 : h 0 = g 0 - gT 0 := by simp [h]
  let F : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * newmanK R z * (g z - gT z)
  let H : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * newmanK R z * g z
  let HT : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * newmanK R z * gT z
  have hF_eq_hdiv : ∀ z : ℂ, z ≠ 0 → h z / z = F z := by
    intro z hz
    simp only [h, F, newmanK]
    field_simp [hz, ofReal_ne_zero.mpr hR_pos.ne']
  have hF_sub : ∀ z : ℂ, F z = H z - HT z := fun z => by simp only [F, H, HT]; ring
  have hcauchy : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) = rectB F (-δ) R (-R) R := by
    rw [← hh0, ← rectB_cauchy_zero hδ_pos hR_pos hU_open hrect_sub hh_diff]
    unfold rectB
    congr 1; congr 1; congr 1
    · exact intervalIntegral.integral_congr fun x _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith)
    · exact intervalIntegral.integral_congr fun x _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith)
    · congr 1; exact intervalIntegral.integral_congr fun y _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith)
    · congr 1; exact intervalIntegral.integral_congr fun y _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith)
  have hHT_R2 : rectB HT (-R) (-δ) (-R) R = 0 := by
    refine rectB_eq_zero_of_diff (by linarith) (by linarith) ?_
    have hK_diff : DifferentiableOn ℂ (newmanK R) (Set.Icc (-R) (-δ) ×ℂ Set.Icc (-R) R) := by
      refine DifferentiableOn.add (differentiableOn_inv.mono fun z hz h0 => ?_)
        (differentiable_id.div_const _).differentiableOn
      have hre := hz.1.2
      rw [h0] at hre
      simp at hre
      linarith
    exact (((Differentiable.cexp (differentiable_id.const_mul (T : ℂ))).differentiableOn).mul
      hK_diff).mul hgT_diff.differentiableOn
  have hint_H_horiz : ∀ y : ℝ, y = -R ∨ y = R →
      IntervalIntegrable (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * I)) volume (-δ) 0 := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    have hc1 : ContinuousOn (fun x : ℝ => Complex.exp ((T : ℂ) * ((x : ℂ) + (y : ℂ) * I)))
        (Set.Icc (-δ) 0) := by fun_prop
    have hc2 : ContinuousOn (fun x : ℝ => newmanK R ((x : ℂ) + (y : ℂ) * I) *
        g ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn ?_
      intro x hx
      refine ⟨⟨⟨by simpa using hx.1, by simp; linarith [hx.2, hR_pos]⟩, ?_⟩, hne x⟩
      rcases hy with rfl | rfl <;> simp [hR_pos.le]
    have hprod : ContinuousOn (fun x : ℝ => Complex.exp ((T : ℂ) * ((x : ℂ) + (y : ℂ) * I)) *
        (newmanK R ((x : ℂ) + (y : ℂ) * I) * g ((x : ℂ) + (y : ℂ) * I))) (Set.Icc (-δ) 0) :=
      hc1.mul hc2
    exact hprod.congr fun x _ => by simp only [H]; ring
  have hint_HT_horiz : ∀ y : ℝ, y = -R ∨ y = R → ∀ a b : ℝ,
      IntervalIntegrable (fun x : ℝ => HT ((x : ℂ) + (y : ℂ) * I)) volume a b := by
    intro y hy a b
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    refine Continuous.intervalIntegrable ?_ a b
    have hK_c : Continuous (fun x : ℝ => newmanK R ((x : ℂ) + (y : ℂ) * I)) :=
      (Continuous.inv₀ (by fun_prop) hne).add
        ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).div_const _)
    exact (((Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).mul hK_c).mul
      (hgT_diff.continuous.comp (by fun_prop)))
  have hint_F_horiz : ∀ y : ℝ, y = -R ∨ y = R → ∀ a b : ℝ, -δ ≤ a → a ≤ b → b ≤ R →
      IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) volume a b := by
    intro y hy a b ha hab hb
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    refine ContinuousOn.intervalIntegrable ?_
    have hcF : ContinuousOn F ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by
      have hc1 : ContinuousOn (fun z => Complex.exp ((T : ℂ) * z))
          ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by fun_prop
      have hc2 : ContinuousOn (newmanK R) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
        (continuousOn_inv₀.mono fun z hz => hz.2).add (continuousOn_id.div_const _)
      have hc3 : ContinuousOn (fun z => g z - gT z) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
        ((hg_diff.mono hrect_sub).continuousOn.sub hgT_diff.continuous.continuousOn).mono Set.sdiff_subset
      exact (hc1.mul hc2).mul hc3
    refine hcF.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn ?_
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    refine ⟨⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, ?_⟩, hne x⟩
    rcases hy with rfl | rfl <;> simp [hR_pos.le]
  have hint_H_left : IntervalIntegrable (fun y : ℝ => H (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) volume (-R) R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    have hc1 : ContinuousOn (fun y : ℝ => Complex.exp ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)))
        (Set.Icc (-R) R) := by fun_prop
    have hc2 : ContinuousOn (fun y : ℝ => newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
        g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun y : ℝ => ((-δ : ℝ) : ℂ) + (y : ℂ) * I)).continuousOn ?_
      intro y hy
      refine ⟨⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩, ?_⟩
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hprod : ContinuousOn (fun y : ℝ => Complex.exp ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) *
        (newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * g (((-δ : ℝ) : ℂ) + (y : ℂ) * I))) (Set.Icc (-R) R) :=
      hc1.mul hc2
    exact hprod.congr fun y _ => by simp only [H]; ring
  have hint_HT_left : IntervalIntegrable (fun y : ℝ => HT (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) volume (-R) R := by
    refine Continuous.intervalIntegrable ?_ (-R) R
    have hne : ∀ y : ℝ, ((-δ : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hK_c : Continuous (fun y : ℝ => newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) :=
      (Continuous.inv₀ (by fun_prop) hne).add
        ((by fun_prop : Continuous (fun y : ℝ => ((-δ : ℝ) : ℂ) + (y : ℂ) * I)).div_const _)
    exact (((Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).mul hK_c).mul
      (hgT_diff.continuous.comp (by fun_prop)))
  let I1b : ℂ := ∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  let I1t : ℂ := ∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + (R : ℂ) * I)
  let I1r : ℂ := I * (∫ y : ℝ in (-R)..R, F ((R : ℂ) + (y : ℂ) * I))
  let I2b : ℂ := ∫ x : ℝ in (-R)..(0 : ℝ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  let I2t : ℂ := ∫ x : ℝ in (-R)..(0 : ℝ), HT ((x : ℂ) + (R : ℂ) * I)
  let I2l : ℂ := I * (∫ y : ℝ in (-R)..R, HT (((-R : ℝ) : ℂ) + (y : ℂ) * I))
  let I3b : ℂ := ∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  let I3t : ℂ := ∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + (R : ℂ) * I)
  let I3l : ℂ := I * (∫ y : ℝ in (-R)..R, H (((-δ : ℝ) : ℂ) + (y : ℂ) * I))
  have hdecomp : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
      (I1b - I1t + I1r) + (-I2b + I2t + I2l) + (I3b - I3t - I3l) := by
    have hcomb : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
        rectB F (-δ) R (-R) R - rectB HT (-R) (-δ) (-R) R := by
      rw [hcauchy, hHT_R2, sub_zero]
    rw [hcomb]
    unfold rectB
    have hFb := (intervalIntegral.integral_add_adjacent_intervals
      (hint_F_horiz (-R) (Or.inl rfl) (-δ) 0 le_rfl (by linarith) hR_pos.le)
      (hint_F_horiz (-R) (Or.inl rfl) 0 R (by linarith) hR_pos.le le_rfl)).symm
    have hFt := (intervalIntegral.integral_add_adjacent_intervals
      (hint_F_horiz R (Or.inr rfl) (-δ) 0 le_rfl (by linarith) hR_pos.le)
      (hint_F_horiz R (Or.inr rfl) 0 R (by linarith) hR_pos.le le_rfl)).symm
    rw [hFb, hFt]
    have hF_bot_mid : (∫ x : ℝ in (-δ)..(0 : ℝ), F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
        I3b - (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
      simp_rw [hF_sub]
      exact intervalIntegral.integral_sub (hint_H_horiz (-R) (Or.inl rfl))
        (hint_HT_horiz (-R) (Or.inl rfl) (-δ) 0)
    have hF_top_mid : (∫ x : ℝ in (-δ)..(0 : ℝ), F ((x : ℂ) + (R : ℂ) * I)) =
        I3t - (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + (R : ℂ) * I)) := by
      simp_rw [hF_sub]
      exact intervalIntegral.integral_sub (hint_H_horiz R (Or.inr rfl))
        (hint_HT_horiz R (Or.inr rfl) (-δ) 0)
    have hF_left_mid : (∫ y : ℝ in (-R)..R, F (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in (-R)..R, H (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, HT (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
      simp_rw [hF_sub]
      exact intervalIntegral.integral_sub hint_H_left hint_HT_left
    have hHT_bot : (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
        (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) = I2b :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_HT_horiz (-R) (Or.inl rfl) (-R) (-δ))
        (hint_HT_horiz (-R) (Or.inl rfl) (-δ) 0)
    have hHT_top : (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) + (R : ℂ) * I)) +
        (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + (R : ℂ) * I)) = I2t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_HT_horiz R (Or.inr rfl) (-R) (-δ))
        (hint_HT_horiz R (Or.inr rfl) (-δ) 0)
    rw [hF_bot_mid, hF_top_mid, hF_left_mid]
    dsimp only [I1b, I1t, I1r, I2l, I3l]
    linear_combination -hHT_bot + hHT_top
  have hF_point_horiz : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ x ∈ Set.uIoc (0 : ℝ) R,
      ‖F ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
    intro sgn hsgn x hx
    rw [Set.uIoc_of_le hR_pos.le] at hx
    set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
    have hzre : z.re = x := by simp [z]
    have hxpos : 0 < x := hx.1
    have hK := norm_newmanK_horiz hR_pos (by rw [abs_of_pos hxpos]; exact hx.2) hsgn
    have htail : ‖g z - gT z‖ ≤ M * Real.exp (-x * T) / x := by
      rw [hg_eq z (by linarith [hzre])]
      simpa [hzre, gT] using norm_laplace_tail_le hT_pos.le hf_meas hf_bdd (z := z) (by linarith [hzre])
    have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * x) := by
      rw [Complex.norm_exp]; simp [z]
    simp only [F, norm_mul, hexp]
    rw [abs_of_pos hxpos] at hK
    calc
      Real.exp (T * x) * ‖newmanK R z‖ * ‖g z - gT z‖
        ≤ Real.exp (T * x) * (3 * x / R ^ 2) * (M * Real.exp (-x * T) / x) := by gcongr
      _ = 3 * M / R ^ 2 := by
          rw [show -x * T = -(T * x) by ring, Real.exp_neg]
          have hexp_ne : Real.exp (T * x) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hxpos.ne', hR_pos.ne', hexp_ne]
  have hG1_bot : ‖I1b‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (a := 0) (b := R) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hF_point_horiz (-1) (Or.inr rfl) x hx
        simpa [neg_one_mul] using h1)
    rw [sub_zero, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG1_top : ‖I1t‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => F ((x : ℂ) + (R : ℂ) * I)) (a := 0) (b := R) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hF_point_horiz 1 (Or.inl rfl) x hx
        simpa [one_mul] using h1)
    rw [sub_zero, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG1_right : ‖I1r‖ ≤ 6 * M / R := by
    dsimp only [I1r]
    rw [norm_mul, norm_I, one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => F ((R : ℂ) + (y : ℂ) * I)) (a := -R) (b := R) (C := 3 * M / R ^ 2)
      (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        set z : ℂ := (R : ℂ) + (y : ℂ) * I
        have hzre : z.re = R := by simp [z]
        have hyabs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2⟩
        have hK := norm_newmanK_vert hR_pos hyabs (Or.inl rfl)
        simp only [one_mul] at hK
        have htail : ‖g z - gT z‖ ≤ M * Real.exp (-R * T) / R := by
          rw [hg_eq z (by linarith [hzre])]
          simpa [hzre, gT] using norm_laplace_tail_le hT_pos.le hf_meas hf_bdd (z := z) (by linarith [hzre])
        have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * R) := by
          rw [Complex.norm_exp]; simp [z]
        simp only [F, norm_mul, hexp]
        calc
          Real.exp (T * R) * ‖newmanK R z‖ * ‖g z - gT z‖
            ≤ Real.exp (T * R) * (3 / R) * (M * Real.exp (-R * T) / R) := by gcongr
          _ = 3 * M / R ^ 2 := by
              rw [show -R * T = -(T * R) by ring, Real.exp_neg]
              have hexp_ne : Real.exp (T * R) ≠ 0 := (Real.exp_pos _).ne'
              field_simp [hR_pos.ne', hexp_ne])
    have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at h
    exact h.trans_eq (by field_simp [hR_pos.ne']; ring)
  have hHT_point_horiz : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ x ∈ Set.uIoc (-R) (0 : ℝ),
      ‖HT ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
    intro sgn hsgn x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
    rcases eq_or_lt_of_le hx.2 with rfl | hxneg
    · have hK0 : newmanK R z = 0 := by
        have hK := norm_newmanK_horiz hR_pos (x := 0) (by simp [hR_pos.le]) hsgn
        simp only [abs_zero, mul_zero, zero_div] at hK
        exact norm_le_zero_iff.mp hK
      simp only [HT, hK0, mul_zero, zero_mul, norm_zero]
      positivity
    · have hnx : 0 < -x := neg_pos.mpr hxneg
      have hzre : z.re = x := by simp [z]
      have hxabs : |x| = -x := abs_of_neg hxneg
      have hK := norm_newmanK_horiz hR_pos (by rw [hxabs]; linarith [hx.1]) hsgn
      rw [hxabs] at hK
      have htr := norm_exp_mul_laplace_trunc_le hT_pos.le hf_bdd (z := z) (by linarith [hzre])
      rw [hzre] at htr
      have hrew : HT z = newmanK R z * (Complex.exp ((T : ℂ) * z) * gT z) := by
        simp only [HT]; ring
      rw [hrew, norm_mul]
      calc
        ‖newmanK R z‖ * ‖Complex.exp ((T : ℂ) * z) * gT z‖
          ≤ (3 * (-x) / R ^ 2) * (M / (-x)) := by
            exact mul_le_mul hK htr (norm_nonneg _) (by positivity)
        _ = 3 * M / R ^ 2 := by
            field_simp [hxneg.ne, hR_pos.ne']
  have hG2_bot : ‖I2b‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (a := -R) (b := 0) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hHT_point_horiz (-1) (Or.inr rfl) x hx
        simpa [neg_one_mul] using h1)
    rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG2_top : ‖I2t‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => HT ((x : ℂ) + (R : ℂ) * I)) (a := -R) (b := 0) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hHT_point_horiz 1 (Or.inl rfl) x hx
        simpa [one_mul] using h1)
    rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG2_left : ‖I2l‖ ≤ 6 * M / R := by
    dsimp only [I2l]
    rw [norm_mul, norm_I, one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => HT (((-R : ℝ) : ℂ) + (y : ℂ) * I)) (a := -R) (b := R) (C := 3 * M / R ^ 2)
      (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * I
        have hzre : z.re = -R := by simp [z]
        have hyabs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2⟩
        have hK := norm_newmanK_vert hR_pos hyabs (Or.inr rfl)
        simp only [neg_one_mul] at hK
        have htr := norm_exp_mul_laplace_trunc_le hT_pos.le hf_bdd (z := z) (by linarith [hzre])
        rw [hzre, neg_neg] at htr
        have hrew : HT z = newmanK R z * (Complex.exp ((T : ℂ) * z) * gT z) := by
          simp only [HT]; ring
        rw [hrew, norm_mul]
        calc
          ‖newmanK R z‖ * ‖Complex.exp ((T : ℂ) * z) * gT z‖
            ≤ (3 / R) * (M / R) := by gcongr
          _ = 3 * M / R ^ 2 := by field_simp [hR_pos.ne'])
    have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at h
    exact h.trans_eq (by field_simp [hR_pos.ne']; ring)
  have h_exp_int : (∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x)) ≤ 1 / T := by
    have hderiv : ∀ x ∈ Set.uIcc (-δ) 0,
        HasDerivAt (fun t : ℝ => Real.exp (T * t) / T) (Real.exp (T * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => T * t) T x := by
        simpa using (hasDerivAt_id x).const_mul T
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (T * t) / T) (Real.exp (T * x) * T / T) x :=
        (h1.exp).div_const T
      rw [mul_div_cancel_right₀ _ hT_pos.ne'] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    have : 0 ≤ Real.exp (T * -δ) / T := by positivity
    linarith
  have hG3_bot : ‖I3b‖ ≤ C₂ / T := by
    dsimp only [I3b]
    calc
      ‖∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖
        ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), C₂ * Real.exp (T * x) := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          refine Filter.Eventually.of_forall fun x hx => ?_
          have hrew : H ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
              Complex.exp ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
              (newmanK R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
            simp only [H]; ring
          rw [hrew, norm_mul, Complex.norm_exp]
          have hre : ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)).re = T * x := by simp
          rw [hre, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC₂_le x ⟨hx.1.le, hx.2⟩) (Real.exp_pos _).le
      _ = C₂ * ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) := intervalIntegral.integral_const_mul _ _
      _ ≤ C₂ * (1 / T) := mul_le_mul_of_nonneg_left h_exp_int hC₂
      _ = C₂ / T := by ring
  have hG3_top : ‖I3t‖ ≤ C₁ / T := by
    dsimp only [I3t]
    calc
      ‖∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + (R : ℂ) * I)‖
        ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), C₁ * Real.exp (T * x) := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          refine Filter.Eventually.of_forall fun x hx => ?_
          have hrew : H ((x : ℂ) + (R : ℂ) * I) =
              Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)) *
              (newmanK R ((x : ℂ) + (R : ℂ) * I) * g ((x : ℂ) + (R : ℂ) * I)) := by
            simp only [H]; ring
          rw [hrew, norm_mul, Complex.norm_exp]
          have hre : ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)).re = T * x := by simp
          rw [hre, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC₁_le x ⟨hx.1.le, hx.2⟩) (Real.exp_pos _).le
      _ = C₁ * ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) := intervalIntegral.integral_const_mul _ _
      _ ≤ C₁ * (1 / T) := mul_le_mul_of_nonneg_left h_exp_int hC₁
      _ = C₁ / T := by ring
  have hG3_left : ‖I3l‖ ≤ 2 * R * C₃ * Real.exp (-T * δ) := by
    dsimp only [I3l]
    rw [norm_mul, norm_I, one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => H (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (a := -R) (b := R)
      (C := C₃ * Real.exp (-T * δ)) (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        have hrew : H (((-δ : ℝ) : ℂ) + (y : ℂ) * I) =
            Complex.exp ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) *
            (newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
          simp only [H]; ring
        rw [hrew, norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)).re = -T * δ := by simp
        rw [hre, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC₃_le y ⟨hy.1.le, hy.2⟩) (Real.exp_pos _).le)
    have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at h
    linarith
  have hnorm_lhs : ‖2 * (Real.pi : ℂ) * I * (g 0 - gT 0)‖ = 2 * Real.pi * ‖g 0 - gT 0‖ := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  have htotal : 2 * Real.pi * ‖g 0 - gT 0‖ ≤
      24 * M / R + ((C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ)) := by
    rw [← hnorm_lhs, hdecomp]
    have htri1 := norm_add_le ((I1b - I1t + I1r) + (-I2b + I2t + I2l)) (I3b - I3t - I3l)
    have htri2 := norm_add_le (I1b - I1t + I1r) (-I2b + I2t + I2l)
    have hsum12 : 3 * M / R + 3 * M / R + 6 * M / R = 12 * M / R := by ring
    have hsum24 : 12 * M / R + 12 * M / R = 24 * M / R := by ring
    have hg1 : ‖I1b - I1t + I1r‖ ≤ 12 * M / R := by
      have ha := norm_add_le (I1b - I1t) I1r
      have hb := norm_sub_le I1b I1t
      linarith
    have hg2 : ‖-I2b + I2t + I2l‖ ≤ 12 * M / R := by
      have ha := norm_add_le (-I2b + I2t) I2l
      have hb := norm_add_le (-I2b) I2t
      rw [norm_neg] at hb
      linarith
    have hg3 : ‖I3b - I3t - I3l‖ ≤ (C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ) := by
      have ha := norm_sub_le (I3b - I3t) I3l
      have hb := norm_sub_le I3b I3t
      rw [add_div]
      linarith
    linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv : ‖g 0 - gT 0‖ ≤ 24 * M / (2 * Real.pi * R) +
      ((C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ)) / (2 * Real.pi) := by
    have h1 := (div_le_div_iff_of_pos_right hpi).mpr htotal
    rw [mul_div_cancel_left₀ _ hpi.ne', add_div, div_div, mul_comm R (2 * Real.pi)] at h1
    exact h1
  linarith

/- ### Section 2: Zagier Monotonicity Lemma and Prime Number Theorem -/

private lemma tendsto_div_self_of_monotone_of_integral_tendsto {A : ℝ → ℝ} {L : ℝ}
    (hA_mono : ∀ ⦃x y : ℝ⦄, 1 ≤ x → x ≤ y → A x ≤ A y)
    (hA_int : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t : ℝ => A (Real.exp t) / Real.exp t - 1) volume 0 T)
    (hL : Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, (A (Real.exp t) / Real.exp t - 1))
      atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => A x / x) atTop (𝓝 1) := by
  let F : ℝ → ℝ := fun T => ∫ t : ℝ in (0 : ℝ)..T, (A (Real.exp t) / Real.exp t - 1)
  have hF_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      F b - F a = ∫ t : ℝ in a..b, (A (Real.exp t) / Real.exp t - 1) := by
    intro a b ha hab
    have hint_ab : IntervalIntegrable (fun t : ℝ => A (Real.exp t) / Real.exp t - 1) volume a b := by
      refine (hA_int b (ha.trans hab)).mono_set ?_
      rw [Set.uIcc_of_le (ha.trans hab), Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc_left ha
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hA_int a ha) hint_ab
    dsimp only [F]
    linarith
  have hint_exp_sub : ∀ (r a b : ℝ),
      (∫ s : ℝ in a..b, (r * Real.exp (a - s) - 1)) =
      r * (1 - Real.exp (a - b)) - (b - a) := by
    intro r a b
    have hderiv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => -r * Real.exp (a - t) - t) (r * Real.exp (a - s) - 1) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => a - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub a
      have h2 : HasDerivAt (fun t : ℝ => -r * Real.exp (a - t) - t)
          (-r * (Real.exp (a - s) * -1) - 1) s := ((h1.exp).const_mul (-r)).sub (hasDerivAt_id s)
      rw [show -r * (Real.exp (a - s) * -1) - 1 = r * Real.exp (a - s) - 1 by ring] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_self, Real.exp_zero, mul_one]
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  -- Upper bound: eventually A x / x < 1 + δ
  have h_upper : ∀ᶠ x : ℝ in atTop, A x / x < 1 + δ := by
    set r : ℝ := 1 + δ
    have hr_gt1 : 1 < r := by linarith
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
    set c : ℝ := (r - 1) - Real.log r
    have hc_pos : 0 < c := by
      have := Real.log_lt_sub_one_of_pos (by linarith : 0 < r) hr_gt1.ne'
      linarith
    have hdiff_tend : Tendsto (fun t : ℝ => F (t + Real.log r) - F t) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => F (t + Real.log r)) atTop (𝓝 L) :=
        hL.comp (tendsto_atTop_add_const_right atTop (Real.log r) tendsto_id)
      simpa using h1.sub hL
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hdiff_tend.eventually (gt_mem_nhds hc_pos))
    refine eventually_atTop.mpr ⟨Real.exp (max T₀ 0), fun x hx => ?_⟩
    have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
    set t : ℝ := Real.log x
    have ht_ge_T0 : T₀ ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ 0)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_left T₀ 0).trans h1
    have ht_nonneg : 0 ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ 0)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_right T₀ 0).trans h1
    have hexpt : Real.exp t = x := Real.exp_log hx_pos
    by_contra hnot
    push Not at hnot
    have hAt : r * Real.exp t ≤ A (Real.exp t) := by
      rw [hexpt]
      exact (le_div_iff₀ hx_pos).mp hnot
    have hint_ab : IntervalIntegrable (fun s : ℝ => A (Real.exp s) / Real.exp s - 1)
        volume t (t + Real.log r) := by
      refine (hA_int (t + Real.log r) (by linarith)).mono_set ?_
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_left ht_nonneg
    have hmono_int : (∫ s : ℝ in t..(t + Real.log r), (r * Real.exp (t - s) - 1)) ≤
        ∫ s : ℝ in t..(t + Real.log r), (A (Real.exp s) / Real.exp s - 1) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _) hint_ab fun s hs => ?_
      have h1_le_et : 1 ≤ Real.exp t := Real.one_le_exp ht_nonneg
      have het_le_es : Real.exp t ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
      have hAs : r * Real.exp t ≤ A (Real.exp s) := hAt.trans (hA_mono h1_le_et het_le_es)
      have hdiv : r * Real.exp (t - s) ≤ A (Real.exp s) / Real.exp s := by
        rw [Real.exp_sub, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hAs (Real.exp_pos s).le
      linarith
    rw [← hF_sub ht_nonneg (by linarith), hint_exp_sub] at hmono_int
    have hr_eval : r * (1 - Real.exp (t - (t + Real.log r))) - (t + Real.log r - t) = c := by
      rw [show t - (t + Real.log r) = -Real.log r by ring, Real.exp_neg,
        Real.exp_log (by linarith : 0 < r)]
      field_simp [(by linarith : r ≠ 0)]
      dsimp only [c]
      ring
    rw [hr_eval] at hmono_int
    linarith [hT₀ t ht_ge_T0]
  -- Lower bound: eventually 1 - δ < A x / x
  have h_lower : ∀ᶠ x : ℝ in atTop, 1 - δ < A x / x := by
    set μ : ℝ := 1 - δ
    have hμ_pos : 0 < μ := by linarith
    have hμ_lt1 : μ < 1 := by linarith
    set hstep : ℝ := -Real.log μ
    have hh_pos : 0 < hstep := neg_pos.mpr (Real.log_neg hμ_pos hμ_lt1)
    set c' : ℝ := (μ - 1) - Real.log μ
    have hc'_pos : 0 < c' := by
      have := Real.log_lt_sub_one_of_pos hμ_pos hμ_lt1.ne
      linarith
    have hdiff_tend : Tendsto (fun t : ℝ => F t - F (t - hstep)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => F (t - hstep)) atTop (𝓝 L) :=
        hL.comp (tendsto_atTop_add_const_right atTop (-hstep) tendsto_id)
      simpa using hL.sub h1
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hdiff_tend.eventually (lt_mem_nhds (neg_lt_zero.mpr hc'_pos)))
    refine eventually_atTop.mpr ⟨Real.exp (max T₀ hstep), fun x hx => ?_⟩
    have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
    set t : ℝ := Real.log x
    have ht_ge_T0 : T₀ ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ hstep)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_left T₀ hstep).trans h1
    have ht_ge_h : hstep ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ hstep)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_right T₀ hstep).trans h1
    have hexpt : Real.exp t = x := Real.exp_log hx_pos
    by_contra hnot
    push Not at hnot
    have hAt : A (Real.exp t) ≤ μ * Real.exp t := by
      rw [hexpt]
      exact (div_le_iff₀ hx_pos).mp hnot
    have hint_ab : IntervalIntegrable (fun s : ℝ => A (Real.exp s) / Real.exp s - 1)
        volume (t - hstep) t := by
      refine (hA_int t (by linarith)).mono_set ?_
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_left (by linarith)
    have hmono_int : (∫ s : ℝ in (t - hstep)..t, (A (Real.exp s) / Real.exp s - 1)) ≤
        ∫ s : ℝ in (t - hstep)..t, (μ * Real.exp (t - s) - 1) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint_ab
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
      have h1_le_es : 1 ≤ Real.exp s := Real.one_le_exp (by linarith [hs.1])
      have hes_le_et : Real.exp s ≤ Real.exp t := Real.exp_le_exp.mpr hs.2
      have hAs : A (Real.exp s) ≤ μ * Real.exp t := (hA_mono h1_le_es hes_le_et).trans hAt
      have hdiv : A (Real.exp s) / Real.exp s ≤ μ * Real.exp (t - s) := by
        rw [Real.exp_sub, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hAs (Real.exp_pos s).le
      linarith
    have h_eval_lower : (∫ s : ℝ in (t - hstep)..t, (μ * Real.exp (t - s) - 1)) = -c' := by
      have hderiv : ∀ s ∈ Set.uIcc (t - hstep) t,
          HasDerivAt (fun u : ℝ => -μ * Real.exp (t - u) - u) (μ * Real.exp (t - s) - 1) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub t
        have h2 : HasDerivAt (fun u : ℝ => -μ * Real.exp (t - u) - u)
            (-μ * (Real.exp (t - s) * -1) - 1) s := ((h1.exp).const_mul (-μ)).sub (hasDerivAt_id s)
        rw [show -μ * (Real.exp (t - s) * -1) - 1 = μ * Real.exp (t - s) - 1 by ring] at h2
        exact h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [sub_self, Real.exp_zero, mul_one, show t - (t - hstep) = hstep by ring]
      have hexph : Real.exp hstep = μ⁻¹ := by
        dsimp only [hstep]
        rw [Real.exp_neg, Real.exp_log hμ_pos]
      rw [hexph]
      dsimp only [c', hstep]
      field_simp [hμ_pos.ne']
      ring
    rw [← hF_sub (by linarith) (by linarith), h_eval_lower] at hmono_int
    linarith [hT₀ t ht_ge_T0]
  filter_upwards [h_upper, h_lower] with x hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma laplace_step_eq_LSeries_div {a : ℕ → ℂ}
    (hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n : ℕ => (n : ℝ))
    {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
      ((∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) / (Real.exp t : ℂ)) * Complex.exp (-z * (t : ℂ))) =
    LSeries a (z + 1) / (z + 1) := by
  set s : ℂ := z + 1
  have hs_re : (1 : ℝ) < s.re := by simp [s, hz]
  have hs_ne : s ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
  have hO' : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    simpa using hO
  have hL := LSeries_eq_mul_integral' a zero_le_one hs_re hO'
  have hdiv : LSeries a s / s =
      ∫ u : ℝ in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊u⌋₊, a k) * (u : ℂ) ^ (-(s + 1)) := by
    rw [hL, mul_div_cancel_left₀ _ hs_ne]
  rw [hdiv]
  have hcomp := MeasureTheory.integral_comp_exp_Ioi
    (fun u : ℝ => (∑ k ∈ Icc 1 ⌊u⌋₊, a k) * (u : ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at hcomp
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [Complex.real_smul]
  have hcpow : ((Real.exp t : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (t : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]
  rw [hcpow, Complex.ofReal_exp]
  have hexp_eq : Complex.exp (t : ℂ) * Complex.exp (-(s + 1) * (t : ℂ)) =
      (Complex.exp (t : ℂ))⁻¹ * Complex.exp (-z * (t : ℂ)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [s]
    ring
  rw [div_eq_mul_inv]
  calc
    (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * (Complex.exp (t : ℂ))⁻¹ * Complex.exp (-z * (t : ℂ))
      = (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * ((Complex.exp (t : ℂ))⁻¹ * Complex.exp (-z * (t : ℂ))) := by ring
    _ = (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * (Complex.exp (t : ℂ) * Complex.exp (-(s + 1) * (t : ℂ))) := by
        rw [hexp_eq]
    _ = Complex.exp (t : ℂ) * ((∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * Complex.exp (-(s + 1) * (t : ℂ))) := by ring

private lemma integral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ))) = z⁻¹ := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z) (Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-z)
    have h2 : HasDerivAt (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z)
        (-(Complex.exp (-z * (t : ℂ)) * -z) / z) t := ((h1.cexp).neg).div_const z
    rw [show -(Complex.exp (-z * (t : ℂ)) * -z) / z = Complex.exp (-z * (t : ℂ)) by
      rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hz_ne]] at h2
    exact h2
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
    refine Integrable.mono' (g := fun t : ℝ => Real.exp (-z.re * t))
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0)
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_exp]
    simp [neg_mul]
  have htend : Tendsto (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun x : ℝ => -z.re * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id
    have h2 : Tendsto (fun x : ℝ => Real.exp (-z.re * x) / ‖z‖) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).div_const ‖z‖
    refine h2.congr fun x => ?_
    rw [norm_div, norm_neg, Complex.norm_exp]
    simp [neg_mul]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, zero_sub, neg_div, neg_neg, one_div] at h
  exact h

private lemma psi_eq_sum_Icc_one (x : ℝ) :
    Chebyshev.psi x = ∑ k ∈ Icc 1 ⌊x⌋₊, Λ k := by
  unfold Chebyshev.psi
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [mem_Ioc, mem_Icc]
  omega

private lemma measurable_step_sum {α : Type*} [AddCommMonoid α] [MeasurableSpace α]
    (a : ℕ → α) : Measurable (fun t : ℝ => ∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) := by
  have h1 : Measurable (fun n : ℕ => ∑ k ∈ Icc 1 n, a k) := measurable_of_countable _
  exact h1.comp (Nat.measurable_floor.comp Real.measurable_exp)

private lemma psi_integral_and_pnt :
    (∃ L₀ : ℝ, Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T,
      (Chebyshev.psi (Real.exp t) / Real.exp t - 1)) atTop (𝓝 L₀)) ∧
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) := by
  let f : ℝ → ℂ := fun t => ((Chebyshev.psi (Real.exp t) / Real.exp t - 1 : ℝ) : ℂ)
  let G0 : ℂ → ℂ := fun z =>
    (-deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (z + 1) /
      DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) - 1) / (z + 1)
  let U0 : Set ℂ := {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) ≠ 0 ∧ z + 1 ≠ 0}
  have hL1_diff : Differentiable ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) :=
    DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hU0_open : IsOpen U0 := by
    have h1 : IsOpen {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) ≠ 0} :=
      isOpen_ne.preimage (hL1_diff.continuous.comp (continuous_id.add continuous_const))
    have h2 : IsOpen {z : ℂ | z + 1 ≠ 0} :=
      isOpen_ne.preimage (continuous_id.add continuous_const)
    exact h1.inter h2
  have hU0_sub : {z : ℂ | 0 ≤ z.re} ⊆ U0 := by
    intro z hz
    change 0 ≤ z.re at hz
    have hs_re : (1 : ℝ) ≤ (z + 1).re := by simp; linarith
    refine ⟨?_, fun h0 => by have := congrArg Complex.re h0; simp at this; linarith⟩
    by_cases h1 : z + 1 = 1
    · rw [h1]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 1)
          (Or.inr h1) hs_re)
  have hG0_diff : DifferentiableOn ℂ G0 U0 := by
    intro z hz
    have hcomp : DifferentiableAt ℂ (fun w => DirichletCharacter.LFunctionTrivChar₁ 1 (w + 1)) z :=
      (hL1_diff (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
    have hcomp_d : DifferentiableAt ℂ (fun w => deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (w + 1)) z :=
      (hL1_diff.deriv (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
    exact (((hcomp_d.neg.div hcomp hz.1).sub (differentiableAt_const 1)).div
      (differentiableAt_id.add (differentiableAt_const 1)) hz.2).differentiableWithinAt
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
    have hm : Measurable (fun t : ℝ => Chebyshev.psi (Real.exp t)) := by
      simp_rw [psi_eq_sum_Icc_one]
      exact measurable_step_sum (fun k => Λ k)
    exact (Complex.continuous_ofReal.measurable.comp
      ((hm.div Real.measurable_exp).sub measurable_const)).aestronglyMeasurable
  have hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ Real.log 4 + 5 := by
    intro t _
    simp only [f, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < Real.exp t := Real.exp_pos t
    have h0 : 0 ≤ Chebyshev.psi (Real.exp t) / Real.exp t :=
      div_nonneg (Chebyshev.psi_nonneg _) hpos.le
    have h1 : Chebyshev.psi (Real.exp t) / Real.exp t ≤ Real.log 4 + 4 :=
      (div_le_iff₀ hpos).mpr (Chebyshev.psi_le_const_mul_self hpos.le)
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  have hO_vm : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(Λ k : ℂ)‖) =O[atTop] fun n : ℕ => (n : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
    have hsum : (∑ k ∈ Icc 1 n, ‖(Λ k : ℂ)‖) = Chebyshev.psi n := by
      rw [psi_eq_sum_Icc_one, Nat.floor_natCast]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [hsum, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hG0_eq : ∀ z : ℂ, 0 < z.re →
      G0 z = ∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ)) := by
    intro z hz
    set s : ℂ := z + 1
    have hs_re : (1 : ℝ) < s.re := by simp [s, hz]
    have hs_ne1 : s ≠ 1 := by intro h0; rw [h0] at hs_re; simp at hs_re
    have hs_ne0 : s ≠ 0 := by intro h0; rw [h0] at hs_re; simp at hs_re; linarith
    have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
    have hG0_L : G0 z = LSeries (fun k => (Λ k : ℂ)) s / s - z⁻¹ := by
      have hL_eq : DirichletCharacter.LFunctionTrivChar 1 s = LSeries 1 s := by
        rw [DirichletCharacter.LFunctionTrivChar,
          DirichletCharacter.LFunction_eq_LSeries _ hs_re, DirichletCharacter.LSeries_modOne_eq]
      have hdL_eq : deriv (DirichletCharacter.LFunctionTrivChar 1) s = deriv (LSeries 1) s := by
        rw [DirichletCharacter.LFunctionTrivChar,
          DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hs_re,
          DirichletCharacter.LSeries_modOne_eq]
      have hL_ne : LSeries 1 s ≠ 0 := by
        rw [LSeries_one_eq_riemannZeta hs_re]
        exact riemannZeta_ne_zero_of_one_le_re hs_re.le
      have hvm : LSeries (fun k => (Λ k : ℂ)) s = -deriv (LSeries 1) s / LSeries 1 s :=
        ArithmeticFunction.LSeries_vonMangoldt_eq hs_re
      have hL1_s : DirichletCharacter.LFunctionTrivChar₁ 1 s = z * LSeries 1 s := by
        rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne1, hL_eq]
        simp [s]
      have hdL1_s : deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s =
          z * deriv (LSeries 1) s + LSeries 1 s := by
        rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs_ne1, hL_eq, hdL_eq]
        simp [s]
      dsimp only [G0]
      change (-deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s /
        DirichletCharacter.LFunctionTrivChar₁ 1 s - 1) / s = _
      rw [hL1_s, hdL1_s, hvm]
      have hs_eq : s = z + 1 := rfl
      field_simp [hs_ne0, hz_ne, hL_ne]
      rw [hs_eq]
      ring
    rw [hG0_L, ← laplace_step_eq_LSeries_div hO_vm hz, ← integral_Ioi_cexp_neg_mul hz]
    have hint1 : IntegrableOn (fun t : ℝ =>
        ((∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, (Λ k : ℂ)) / (Real.exp t : ℂ)) * Complex.exp (-z * (t : ℂ)))
        (Set.Ioi 0) := by
      refine Integrable.mono' (g := fun t : ℝ => (Real.log 4 + 4) * Real.exp (-z.re * t))
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul (Real.log 4 + 4))
        (((measurable_step_sum (fun k => (Λ k : ℂ))).div
          (Complex.continuous_ofReal.measurable.comp Real.measurable_exp)).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hsum : (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, (Λ k : ℂ)) = ((Chebyshev.psi (Real.exp t) : ℝ) : ℂ) := by
        rw [psi_eq_sum_Icc_one]; push_cast; rfl
      rw [hsum, ← ofReal_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos t).le),
        Complex.norm_exp]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (Real.exp_pos t)).mpr (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le))
        (Real.exp_pos _).le
    have hint2 : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
      refine Integrable.mono' (g := fun t : ℝ => Real.exp (-z.re * t))
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0)
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Complex.norm_exp]; simp [neg_mul]
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hsum : (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, (Λ k : ℂ)) = ((Chebyshev.psi (Real.exp t) : ℝ) : ℂ) := by
      rw [psi_eq_sum_Icc_one]; push_cast; rfl
    simp only [f, hsum]
    push_cast
    ring
  have hnewm := newman_tauberian hf_meas hf_bdd hU0_open hU0_sub hG0_diff hG0_eq
  have hre_tend : Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T,
      (Chebyshev.psi (Real.exp t) / Real.exp t - 1)) atTop (𝓝 (G0 0).re) := by
    have h := (Complex.continuous_re.tendsto (G0 0)).comp hnewm
    refine h.congr fun T => ?_
    change (∫ t : ℝ in (0 : ℝ)..T, ((Chebyshev.psi (Real.exp t) / Real.exp t - 1 : ℝ) : ℂ)).re = _
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hint_real : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t : ℝ => Chebyshev.psi (Real.exp t) / Real.exp t - 1) volume 0 T := by
    intro T hT
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hm : Measurable (fun t : ℝ => Chebyshev.psi (Real.exp t) / Real.exp t - 1) := by
      simp_rw [psi_eq_sum_Icc_one]
      exact ((measurable_step_sum (fun k => Λ k)).div Real.measurable_exp).sub measurable_const
    refine Integrable.mono' (g := fun _ : ℝ => Real.log 4 + 5)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hb := hf_bdd t ht.1.le
    simpa only [f, Complex.norm_real, Real.norm_eq_abs] using hb
  have hmono : ∀ ⦃x y : ℝ⦄, 1 ≤ x → x ≤ y → Chebyshev.psi x ≤ Chebyshev.psi y := by
    intro x y _ hxy
    rw [psi_eq_sum_Icc_one, psi_eq_sum_Icc_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  exact ⟨⟨(G0 0).re, hre_tend⟩, tendsto_div_self_of_monotone_of_integral_tendsto hmono hint_real hre_tend⟩

/- ### Section 3: Chebyshev theta PNT and Dyadic Odd-Block Prime Lower Bound -/

private lemma theta_div_self_tendsto :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hpnt : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) :=
    psi_integral_and_pnt.2
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hupper : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      calc
        (Chebyshev.psi x - Chebyshev.theta x) / x
          ≤ (C * Real.sqrt x) / x := div_le_div_of_nonneg_right (hC x) hx.le
        _ = (C * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by rw [hsq]
        _ = C / Real.sqrt x := mul_div_mul_right C (Real.sqrt x) hsq_pos.ne'
  have hsub := hpnt.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr fun x => ?_
  ring

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have h1 : (23 / 20 : ℝ) ≤ Real.exp (3 / 20) := by
    have := Real.add_one_le_exp (3 / 20 : ℝ)
    linarith
  have h2 : (2 : ℝ) < (23 / 20 : ℝ) ^ 5 := by norm_num
  have h3 : (23 / 20 : ℝ) ^ 5 ≤ (Real.exp (3 / 20)) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) h1 5
  have h4 : (Real.exp (3 / 20)) ^ 5 = Real.exp (3 / 4) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h5 : (2 : ℝ) < Real.exp (3 / 4) := by linarith
  have h6 := Real.log_lt_log (by norm_num) h5
  rwa [Real.log_exp] at h6

private lemma theta_diff_le_count_mul_log (d t : ℕ) (ht : 1 ≤ t) :
    Chebyshev.theta ((4 * 2 ^ t + 2 * d : ℕ) : ℝ) -
      Chebyshev.theta ((2 * 2 ^ t + 2 * d : ℕ) : ℝ) ≤
    ((∑ i ∈ range (2 ^ t),
      if (2 * (2 ^ t + i + d) + 1).Prime then (1 : ℤ) else 0 : ℤ) : ℝ) *
      Real.log ((4 * 2 ^ t + 2 * d : ℕ) : ℝ) := by
  set A : ℕ := 2 * 2 ^ t + 2 * d
  set B : ℕ := 4 * 2 ^ t + 2 * d
  have h2t : 2 ≤ 2 ^ t := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have htheta_diff : Chebyshev.theta (B : ℝ) - Chebyshev.theta (A : ℝ) =
      ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    have hunion : Ioc 0 A ∪ Ioc A B = Ioc 0 B := by
      ext p; simp only [mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Ioc 0 A) (Ioc A B) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by simp only [mem_Ioc] at h1 h2; omega
    rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hcard : ((Ioc A B).filter Nat.Prime).card =
      ((range (2 ^ t)).filter (fun i => (2 * (2 ^ t + i + d) + 1).Prime)).card := by
    symm
    refine Finset.card_bij (fun i _ => 2 * (2 ^ t + i + d) + 1) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_range, mem_Ioc] at hi ⊢
      exact ⟨by omega, hi.2⟩
    · intro i₁ _ i₂ _ h
      omega
    · intro p hp
      simp only [mem_filter, mem_Ioc, mem_range] at hp ⊢
      have hodd : p % 2 = 1 := by
        rcases hp.2.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      refine ⟨(p - 1) / 2 - (2 ^ t + d), ⟨by omega, ?_⟩, by omega⟩
      have heq : 2 * (2 ^ t + ((p - 1) / 2 - (2 ^ t + d)) + d) + 1 = p := by omega
      rw [heq]
      exact hp.2
  have hsum_cast :
      (((Ioc A B).filter Nat.Prime).card : ℝ) =
      ((∑ i ∈ range (2 ^ t),
        if (2 * (2 ^ t + i + d) + 1).Prime then (1 : ℤ) else 0 : ℤ) : ℝ) := by
    rw [hcard, Finset.card_filter, Nat.cast_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [htheta_diff, ← hsum_cast]
  calc
    ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log (p : ℝ)
      ≤ ∑ _p ∈ (Ioc A B).filter Nat.Prime, Real.log (B : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [mem_filter, mem_Ioc] at hp
        exact Real.log_le_log (Nat.cast_pos.mpr hp.2.pos) (Nat.cast_le.mpr hp.1.2)
    _ = (((Ioc A B).filter Nat.Prime).card : ℝ) * Real.log (B : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end OMA_Dickson_R2_H1_Proof

/- ### Section 4: Final Proof of `OMA.R_Dickson_generalized_twin_primes_R2.H1` -/

theorem OMA.solution : OMA.R_Dickson_generalized_twin_primes_R2.H1 := by
  intro d
  have htheta := OMA_Dickson_R2_H1_Proof.theta_div_self_tendsto
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htheta (1 / 20) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max X₀ 1)
  refine ⟨max (max 45 (4 * d)) N₀, fun t ht => ?_⟩
  have ht45 : 45 ≤ t := (le_max_left 45 (4 * d)).trans ((le_max_left _ N₀).trans ht)
  have htd : 4 * d ≤ t := (le_max_right 45 (4 * d)).trans ((le_max_left _ N₀).trans ht)
  have htN : N₀ ≤ t := (le_max_right _ N₀).trans ht
  have ht_lt_pow : t < 2 ^ t := Nat.lt_two_pow_self
  set A : ℕ := 2 * 2 ^ t + 2 * d
  set B : ℕ := 4 * 2 ^ t + 2 * d
  set S : ℤ := ∑ i ∈ range (2 ^ t),
    if (2 * (2 ^ t + i + d) + 1).Prime then (1 : ℤ) else 0
  have hA_ge_X0 : X₀ ≤ (A : ℝ) := by
    have h1 : X₀ ≤ (N₀ : ℝ) := (le_max_left X₀ 1).trans hN₀
    have h2 : N₀ ≤ A := by omega
    exact h1.trans (Nat.cast_le.mpr h2)
  have hB_ge_X0 : X₀ ≤ (B : ℝ) := hA_ge_X0.trans (Nat.cast_le.mpr (by omega))
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_close := hX₀ (A : ℝ) hA_ge_X0
  have hB_close := hX₀ (B : ℝ) hB_ge_X0
  rw [Real.dist_eq, abs_lt] at hA_close hB_close
  have hthetaA : Chebyshev.theta (A : ℝ) < (21 / 20 : ℝ) * (A : ℝ) := by
    have h1 : Chebyshev.theta (A : ℝ) / (A : ℝ) < 21 / 20 := by linarith [hA_close.2]
    exact (div_lt_iff₀ hA_pos).mp h1
  have hthetaB : (19 / 20 : ℝ) * (B : ℝ) < Chebyshev.theta (B : ℝ) := by
    have h1 : 19 / 20 < Chebyshev.theta (B : ℝ) / (B : ℝ) := by linarith [hB_close.1]
    exact (lt_div_iff₀ hB_pos).mp h1
  have hA_cast : (A : ℝ) = 2 * (2 : ℝ) ^ t + 2 * (d : ℝ) := by
    dsimp only [A]; push_cast; ring
  have hB_cast : (B : ℝ) = 4 * (2 : ℝ) ^ t + 2 * (d : ℝ) := by
    dsimp only [B]; push_cast; ring
  have hd_le : (4 : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ t := by
    have hnat : 4 * d ≤ 2 ^ t := by omega
    exact_mod_cast hnat
  have hdiff_lb : (33 / 20 : ℝ) * (2 : ℝ) ^ t < Chebyshev.theta (B : ℝ) - Chebyshev.theta (A : ℝ) := by
    linarith [hthetaA, hthetaB, hA_cast, hB_cast, hd_le]
  have hB_le_pow : (B : ℝ) ≤ (2 : ℝ) ^ (t + 3) := by
    have hnat : B ≤ 2 ^ (t + 3) := by
      have hpow : 2 ^ (t + 3) = 8 * 2 ^ t := by rw [pow_add]; ring
      omega
    exact_mod_cast hnat
  have hlogB_le : Real.log (B : ℝ) ≤ (4 / 5 : ℝ) * (t : ℝ) := by
    have h1 : Real.log (B : ℝ) ≤ Real.log ((2 : ℝ) ^ (t + 3)) :=
      Real.log_le_log hB_pos hB_le_pow
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 < 3 / 4 := OMA_Dickson_R2_H1_Proof.log_two_lt_three_fourths
    have ht_real : (45 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht45
    have ht3_pos : (0 : ℝ) < ((t + 3 : ℕ) : ℝ) := by positivity
    have h2 : ((t + 3 : ℕ) : ℝ) * Real.log 2 ≤ ((t + 3 : ℕ) : ℝ) * (3 / 4) :=
      mul_le_mul_of_nonneg_left hlog2.le ht3_pos.le
    push_cast at h1 h2
    linarith
  have hS_nonneg : (0 : ℝ) ≤ (S : ℝ) := by
    dsimp only [S]
    rw [Int.cast_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs <;> norm_num
  have hdiff_ub : Chebyshev.theta (B : ℝ) - Chebyshev.theta (A : ℝ) ≤
      (S : ℝ) * Real.log (B : ℝ) :=
    OMA_Dickson_R2_H1_Proof.theta_diff_le_count_mul_log d t (by omega)
  have hdiff_ub2 : (S : ℝ) * Real.log (B : ℝ) ≤ (S : ℝ) * ((4 / 5 : ℝ) * (t : ℝ)) :=
    mul_le_mul_of_nonneg_left hlogB_le hS_nonneg
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hineq_real : (2 : ℝ) * (2 : ℝ) ^ t < (t : ℝ) * (S : ℝ) := by
    linarith
  exact_mod_cast hineq_real
