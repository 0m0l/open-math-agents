import OMAReductions.R_oeis_a020495_R1_H1_R1

open Finset Filter MeasureTheory Complex Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace OMA_A020495_Proof

/-! ### Section 1: Rectangular Newman-Zagier Tauberian Theorem -/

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

/-! ### Section 2: Zagier Monotonicity Lemma and PNT / Twisted Chebyshev Bounds -/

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

/-- Twisted Chebyshev sum `∑_{1 ≤ k ≤ ⌊x⌋₊} (χ k).re * Λ k`. -/
noncomputable def psiChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 ⌊x⌋₊, (χ k).re * Λ k

private lemma psiChi_integral_and_littleo {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ_ne : χ ≠ 1) (hχ_real : ∀ k : ℕ, ((χ k).re : ℂ) = χ k ∧ |(χ k).re| ≤ 1) :
    (∃ Lχ : ℝ, Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T,
      (psiChi χ (Real.exp t) / Real.exp t)) atTop (𝓝 Lχ)) ∧
    Tendsto (fun x : ℝ => psiChi χ x / x) atTop (𝓝 0) := by
  let f : ℝ → ℂ := fun t => ((psiChi χ (Real.exp t) / Real.exp t : ℝ) : ℂ)
  let Gχ : ℂ → ℂ := fun z =>
    (-deriv (DirichletCharacter.LFunction χ) (z + 1) / DirichletCharacter.LFunction χ (z + 1)) / (z + 1)
  let Uχ : Set ℂ := {z : ℂ | DirichletCharacter.LFunction χ (z + 1) ≠ 0 ∧ z + 1 ≠ 0}
  have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ_ne
  have hUχ_open : IsOpen Uχ :=
    (isOpen_ne.preimage (hL_diff.continuous.comp (continuous_id.add continuous_const))).inter
      (isOpen_ne.preimage (continuous_id.add continuous_const))
  have hUχ_sub : {z : ℂ | 0 ≤ z.re} ⊆ Uχ := by
    intro z hz
    change 0 ≤ z.re at hz
    have hs_re : (1 : ℝ) ≤ (z + 1).re := by simp; linarith
    exact ⟨DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne) hs_re,
      fun h0 => by have := congrArg Complex.re h0; simp at this; linarith⟩
  have hGχ_diff : DifferentiableOn ℂ Gχ Uχ := by
    intro z hz
    have hcomp : DifferentiableAt ℂ (fun w => DirichletCharacter.LFunction χ (w + 1)) z :=
      (hL_diff (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
    have hcomp_d : DifferentiableAt ℂ (fun w => deriv (DirichletCharacter.LFunction χ) (w + 1)) z :=
      (hL_diff.deriv (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
    exact ((hcomp_d.neg.div hcomp hz.1).div
      (differentiableAt_id.add (differentiableAt_const 1)) hz.2).differentiableWithinAt
  have hpsiChi_abs : ∀ x : ℝ, |psiChi χ x| ≤ Chebyshev.psi x := by
    intro x
    rw [psiChi, psi_eq_sum_Icc_one]
    calc
      |∑ k ∈ Icc 1 ⌊x⌋₊, (χ k).re * Λ k|
        ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, |(χ k).re * Λ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, Λ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hχ_real k).2
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
    have hm : Measurable (fun t : ℝ => psiChi χ (Real.exp t)) :=
      measurable_step_sum (fun k => (χ k).re * Λ k)
    exact (Complex.continuous_ofReal.measurable.comp (hm.div Real.measurable_exp)).aestronglyMeasurable
  have hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ Real.log 4 + 4 := by
    intro t _
    simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos t)]
    exact (div_le_iff₀ (Real.exp_pos t)).mpr
      ((hpsiChi_abs (Real.exp t)).trans (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le))
  have hO_tw : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖χ k * (Λ k : ℂ)‖) =O[atTop] fun n : ℕ => (n : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      ∑ k ∈ Icc 1 n, ‖χ k * (Λ k : ℂ)‖
        ≤ ∑ k ∈ Icc 1 n, Λ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one k)
      _ = Chebyshev.psi n := by rw [psi_eq_sum_Icc_one, Nat.floor_natCast]
      _ ≤ (Real.log 4 + 4) * n := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hGχ_eq : ∀ z : ℂ, 0 < z.re →
      Gχ z = ∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ)) := by
    intro z hz
    set s : ℂ := z + 1
    have hs_re : (1 : ℝ) < s.re := by simp [s, hz]
    have hL_eq : Gχ z = LSeries (fun k => χ k * (Λ k : ℂ)) s / s := by
      dsimp only [Gχ]
      change (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) / s = _
      rw [DirichletCharacter.LFunction_eq_LSeries χ hs_re,
        DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs_re,
        ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs_re]
      rfl
    rw [hL_eq, ← laplace_step_eq_LSeries_div hO_tw hz]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hsum : (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, χ k * (Λ k : ℂ)) = ((psiChi χ (Real.exp t) : ℝ) : ℂ) := by
      rw [psiChi]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hχ_real k).1]
    simp only [f, hsum]
    push_cast
    rfl
  have hnewm := newman_tauberian hf_meas hf_bdd hUχ_open hUχ_sub hGχ_diff hGχ_eq
  have hre_tend : Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T,
      (psiChi χ (Real.exp t) / Real.exp t)) atTop (𝓝 (Gχ 0).re) := by
    have h := (Complex.continuous_re.tendsto (Gχ 0)).comp hnewm
    refine h.congr fun T => ?_
    change (∫ t : ℝ in (0 : ℝ)..T, ((psiChi χ (Real.exp t) / Real.exp t : ℝ) : ℂ)).re = _
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  -- Deduce psiChi x / x → 0 using monotonicity of psi + psiChi!
  obtain ⟨⟨L₀, hL₀⟩, hpnt⟩ := psi_integral_and_pnt
  let A : ℝ → ℝ := fun x => Chebyshev.psi x + psiChi χ x
  have hA_mono : ∀ ⦃x y : ℝ⦄, 1 ≤ x → x ≤ y → A x ≤ A y := by
    intro x y _ hxy
    have hA_eq : ∀ u : ℝ, A u = ∑ k ∈ Icc 1 ⌊u⌋₊, (1 + (χ k).re) * Λ k := fun u => by
      dsimp only [A]
      rw [psi_eq_sum_Icc_one, psiChi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hA_eq x, hA_eq y]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)) ?_
    intro k _ _
    have h1 : 0 ≤ 1 + (χ k).re := by linarith [(abs_le.mp (hχ_real k).2).1]
    exact mul_nonneg h1 ArithmeticFunction.vonMangoldt_nonneg
  have hint_psi : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t : ℝ => Chebyshev.psi (Real.exp t) / Real.exp t - 1) volume 0 T := by
    intro T hT
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hm : Measurable (fun t : ℝ => Chebyshev.psi (Real.exp t) / Real.exp t - 1) := by
      simp_rw [psi_eq_sum_Icc_one]
      exact ((measurable_step_sum (fun k => Λ k)).div Real.measurable_exp).sub measurable_const
    refine Integrable.mono' (g := fun _ : ℝ => Real.log 4 + 5)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    rw [Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ Chebyshev.psi (Real.exp t) / Real.exp t :=
      div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos t).le
    have h1 : Chebyshev.psi (Real.exp t) / Real.exp t ≤ Real.log 4 + 4 :=
      (div_le_iff₀ (Real.exp_pos t)).mpr (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    constructor <;> linarith
  have hint_chi : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t : ℝ => psiChi χ (Real.exp t) / Real.exp t) volume 0 T := by
    intro T hT
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hm : Measurable (fun t : ℝ => psiChi χ (Real.exp t) / Real.exp t) :=
      (measurable_step_sum (fun k => (χ k).re * Λ k)).div Real.measurable_exp
    refine Integrable.mono' (g := fun _ : ℝ => Real.log 4 + 4)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hb := hf_bdd t ht.1.le
    simpa only [f, Complex.norm_real, Real.norm_eq_abs] using hb
  have hA_int : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t : ℝ => A (Real.exp t) / Real.exp t - 1) volume 0 T := by
    intro T hT
    have heq : (fun t : ℝ => A (Real.exp t) / Real.exp t - 1) =
        fun t : ℝ => (Chebyshev.psi (Real.exp t) / Real.exp t - 1) +
          (psiChi χ (Real.exp t) / Real.exp t) := by
      ext t; dsimp only [A]; ring
    rw [heq]
    exact (hint_psi T hT).add (hint_chi T hT)
  have hA_tend : Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T,
      (A (Real.exp t) / Real.exp t - 1)) atTop (𝓝 (L₀ + (Gχ 0).re)) := by
    refine (hL₀.add hre_tend).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [← intervalIntegral.integral_add (hint_psi T hT) (hint_chi T hT)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [A]; ring
  have hA_div := tendsto_div_self_of_monotone_of_integral_tendsto hA_mono hA_int hA_tend
  have hchi_div : Tendsto (fun x : ℝ => psiChi χ x / x) atTop (𝓝 0) := by
    have hsub := hA_div.sub hpnt
    rw [sub_self] at hsub
    refine hsub.congr fun x => ?_
    dsimp only [A]; ring
  exact ⟨⟨(Gχ 0).re, hre_tend⟩, hchi_div⟩

/-! ### Section 3: Convergence of `∑_{p ≤ m} (χ p).re / p` -/

private lemma integral_psiChi_log_nat {q : ℕ} (χ : DirichletCharacter ℂ q) {N : ℕ} (hN : 1 ≤ N) :
    (∫ t : ℝ in (0 : ℝ)..(Real.log (N : ℝ)), (psiChi χ (Real.exp t) / Real.exp t)) =
      (∑ k ∈ Icc 1 N, (χ k).re * Λ k / (k : ℝ)) - psiChi χ (N : ℝ) / (N : ℝ) := by
  have hint_piece : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => psiChi χ (Real.exp t) / Real.exp t) volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hm : Measurable (fun t : ℝ => psiChi χ (Real.exp t) / Real.exp t) :=
      (measurable_step_sum (fun k => (χ k).re * Λ k)).div Real.measurable_exp
    refine Integrable.mono' (g := fun _ : ℝ => Real.log 4 + 4)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos t)]
    refine (div_le_iff₀ (Real.exp_pos t)).mpr ?_
    calc
      |psiChi χ (Real.exp t)|
        ≤ ∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, |(χ k).re * Λ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, Λ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have h1 : |(χ k).re| ≤ 1 := (Complex.abs_re_le_norm (χ k)).trans (χ.norm_le_one k)
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg h1
      _ = Chebyshev.psi (Real.exp t) := (psi_eq_sum_Icc_one _).symm
      _ ≤ (Real.log 4 + 4) * Real.exp t := Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le
  induction N, hN using Nat.le_induction with
  | base =>
    simp [psiChi, ArithmeticFunction.vonMangoldt_apply_one]
  | succ N hN ih =>
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hlog_le : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log hN_pos (by exact_mod_cast Nat.le_succ N)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_piece le_rfl hlogN_nonneg) (hint_piece hlogN_nonneg hlog_le), ih]
    -- On (log N, log (N+1)), psiChi χ (exp t) = psiChi χ N a.e.
    have hstep_int : (∫ t : ℝ in (Real.log (N : ℝ))..(Real.log ((N + 1 : ℕ) : ℝ)),
        (psiChi χ (Real.exp t) / Real.exp t)) =
        psiChi χ (N : ℝ) * ((N : ℝ)⁻¹ - ((N + 1 : ℕ) : ℝ)⁻¹) := by
      have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (Real.log (N : ℝ)) (Real.log ((N + 1 : ℕ) : ℝ)) →
          psiChi χ (Real.exp t) / Real.exp t = psiChi χ (N : ℝ) * Real.exp (-t) := by
        have hne_ae : ∀ᵐ t ∂volume, t ≠ Real.log ((N + 1 : ℕ) : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hne_ae] with t ht_ne ht
        rw [Set.uIoc_of_le hlog_le] at ht
        have ht_lt : t < Real.log ((N + 1 : ℕ) : ℝ) := lt_of_le_of_ne ht.2 ht_ne
        have hexp_ge : (N : ℝ) ≤ Real.exp t := by
          rw [← Real.exp_log hN_pos]; exact Real.exp_le_exp.mpr ht.1.le
        have hexp_lt : Real.exp t < (N : ℝ) + 1 := by
          have h1 : Real.exp t < Real.exp (Real.log ((N + 1 : ℕ) : ℝ)) := Real.exp_lt_exp.mpr ht_lt
          rw [Real.exp_log hN1_pos] at h1
          simpa using h1
        have hfl : ⌊Real.exp t⌋₊ = N := (Nat.floor_eq_iff (Real.exp_pos t).le).mpr ⟨hexp_ge, hexp_lt⟩
        have hpsi_eq : psiChi χ (Real.exp t) = psiChi χ (N : ℝ) := by
          simp only [psiChi, hfl, Nat.floor_natCast]
        rw [hpsi_eq, Real.exp_neg, div_eq_mul_inv]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
      have hderiv : ∀ t ∈ Set.uIcc (Real.log (N : ℝ)) (Real.log ((N + 1 : ℕ) : ℝ)),
          HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
        have h2 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (-(Real.exp (-t) * -1)) t := (h1.exp).neg
        rw [show -(Real.exp (-t) * -1) = Real.exp (-t) by ring] at h2
        exact h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      rw [Real.exp_neg, Real.exp_neg, Real.exp_log hN1_pos, Real.exp_log hN_pos]
      ring
    rw [hstep_int]
    have hsum_succ : (∑ k ∈ Icc 1 (N + 1), (χ k).re * Λ k / (k : ℝ)) =
        (∑ k ∈ Icc 1 N, (χ k).re * Λ k / (k : ℝ)) + (χ (N + 1 : ℕ)).re * Λ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
      have h1 : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), add_comm]
    have hpsi_succ : psiChi χ ((N + 1 : ℕ) : ℝ) =
        psiChi χ (N : ℝ) + (χ (N + 1 : ℕ)).re * Λ (N + 1) := by
      simp only [psiChi, Nat.floor_natCast]
      have h1 : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), add_comm]
    rw [hsum_succ, hpsi_succ]
    simp only [div_eq_mul_inv]
    ring

private lemma summable_nonprime_vonMangoldt_div :
    Summable (fun k : ℕ => if ¬ k.Prime then Λ k / (k : ℝ) else 0) := by
  let g : ℕ → ℝ := fun k => if ¬ k.Prime then Λ k else 0
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k => by
    dsimp only [g]
    by_cases hk : k.Prime
    · simp [hk]
    · simp [hk, ArithmeticFunction.vonMangoldt_nonneg]
  have hsum_eq : ∀ n : ℕ, (∑ k ∈ Icc 1 n, g k) = Chebyshev.psi n - Chebyshev.theta n := by
    intro n
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp only [mem_Icc, mem_Ioc]; omega
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, g k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
    rw [hsum_eq n, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _)),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← Real.sqrt_eq_rpow]
    exact hC (n : ℝ)
  have hLS : LSeriesSummable (fun n : ℕ => (g n : ℂ)) (1 : ℂ) :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg hO hg_nonneg (by norm_num) (by norm_num)
  have hnorm : Summable (fun k : ℕ => ‖LSeries.term (fun n : ℕ => (g n : ℂ)) (1 : ℂ) k‖) :=
    hLS.norm
  refine hnorm.congr fun k => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [LSeries.term_zero]
  · simp only [LSeries.term_of_ne_zero hk, cpow_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hg_nonneg k), Complex.norm_natCast]
    dsimp only [g]
    split_ifs <;> simp

private lemma abel_test_inv_log {a : ℕ → ℝ}
    (hconv : ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ k ∈ Icc 2 N, a k) atTop (𝓝 L)) :
    ∃ L' : ℝ, Tendsto (fun N : ℕ => ∑ k ∈ Icc 2 N, a k / Real.log (k : ℝ)) atTop (𝓝 L') := by
  let A : ℕ → ℝ := fun N => ∑ k ∈ Icc 2 N, a k
  let b : ℕ → ℝ := fun k => (Real.log (k : ℝ))⁻¹
  have hb_pos : ∀ {k : ℕ}, 2 ≤ k → 0 < b k := fun {k} hk =>
    inv_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < k by omega)))
  have hb_anti : ∀ {k : ℕ}, 2 ≤ k → b (k + 1) ≤ b k := fun {k} hk => by
    dsimp only [b]
    refine inv_anti₀ (Real.log_pos (by exact_mod_cast (show 1 < k by omega))) ?_
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
  have hb_le_two : ∀ {k : ℕ}, 2 ≤ k → b k ≤ b 2 := fun {k} hk => by
    dsimp only [b]
    refine inv_anti₀ (Real.log_pos (by norm_num)) ?_
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hsbp : ∀ {M N : ℕ}, 2 ≤ M → M ≤ N →
      (∑ k ∈ Ioc M N, a k * b k) =
      (A N - A M) * b N + ∑ k ∈ Ico M N, (A k - A M) * (b k - b (k + 1)) := by
    intro M N hM hMN
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ N hMN ih =>
      have hIoc : Ioc M (N + 1) = insert (N + 1) (Ioc M N) := by
        ext k; simp only [mem_Ioc, mem_insert]; omega
      have hIco : Ico M (N + 1) = insert N (Ico M N) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      have hA_succ : A (N + 1) = A N + a (N + 1) := by
        dsimp only [A]
        have h1 : Icc 2 (N + 1) = insert (N + 1) (Icc 2 N) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp)]
        ring
      rw [hIoc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp), hA_succ]
      ring
  have htele : ∀ {M N : ℕ}, M ≤ N →
      (∑ k ∈ Ico M N, (b k - b (k + 1))) = b M - b N := by
    intro M N hMN
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ N hMN ih =>
      have hIco : Ico M (N + 1) = insert N (Ico M N) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]
      ring
  have hB_diff : ∀ {M N : ℕ}, 2 ≤ M → M ≤ N →
      (∑ k ∈ Icc 2 N, a k / Real.log (k : ℝ)) - (∑ k ∈ Icc 2 M, a k / Real.log (k : ℝ)) =
      ∑ k ∈ Ioc M N, a k * b k := by
    intro M N hM hMN
    have hdisj : Disjoint (Icc 2 M) (Ioc M N) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        simp only [mem_Icc, mem_Ioc] at h1 h2; omega
    have hunion : Icc 2 M ∪ Ioc M N = Icc 2 N := by
      ext k; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    simp_rw [div_eq_mul_inv]
    rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  obtain ⟨L, hL⟩ := hconv
  have hCauchyA : CauchySeq A := hL.cauchySeq
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hCauchyA (ε * Real.log 2 / 2) (by positivity)
  refine ⟨max K 2, fun m hm n hn => ?_⟩
  have hbound : ∀ {M N : ℕ}, max K 2 ≤ M → M ≤ N →
      |(∑ k ∈ Icc 2 N, a k / Real.log (k : ℝ)) - (∑ k ∈ Icc 2 M, a k / Real.log (k : ℝ))| < ε := by
    intro M N hM hMN
    have hM2 : 2 ≤ M := (le_max_right K 2).trans hM
    have hMK : K ≤ M := (le_max_left K 2).trans hM
    have hN2 : 2 ≤ N := hM2.trans hMN
    have hNK : K ≤ N := hMK.trans hMN
    rw [hB_diff hM2 hMN, hsbp hM2 hMN]
    have h1 : |(A N - A M) * b N| ≤ (ε * Real.log 2 / 2) * b N := by
      rw [abs_mul, abs_of_pos (hb_pos hN2)]
      have hd := hK N hNK M hMK
      rw [Real.dist_eq] at hd
      exact mul_le_mul_of_nonneg_right hd.le (hb_pos hN2).le
    have h2 : |∑ k ∈ Ico M N, (A k - A M) * (b k - b (k + 1))| ≤
        (ε * Real.log 2 / 2) * (b M - b N) := by
      calc
        |∑ k ∈ Ico M N, (A k - A M) * (b k - b (k + 1))|
          ≤ ∑ k ∈ Ico M N, |(A k - A M) * (b k - b (k + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Ico M N, (ε * Real.log 2 / 2) * (b k - b (k + 1)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkM : M ≤ k := (mem_Ico.mp hk).1
            have hk2 : 2 ≤ k := hM2.trans hkM
            have hkK : K ≤ k := hMK.trans hkM
            have hd := hK k hkK M hMK
            rw [Real.dist_eq] at hd
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb_anti hk2))]
            exact mul_le_mul_of_nonneg_right hd.le (sub_nonneg.mpr (hb_anti hk2))
        _ = (ε * Real.log 2 / 2) * ∑ k ∈ Ico M N, (b k - b (k + 1)) := by
            rw [Finset.mul_sum]
        _ = (ε * Real.log 2 / 2) * (b M - b N) := by rw [htele hMN]
    have h3 : (ε * Real.log 2 / 2) * b M ≤ ε / 2 := by
      calc
        (ε * Real.log 2 / 2) * b M ≤ (ε * Real.log 2 / 2) * b 2 :=
          mul_le_mul_of_nonneg_left (hb_le_two hM2) (by positivity)
        _ = ε / 2 := by
            dsimp only [b]
            norm_num
            field_simp [hlog2_pos.ne']
    have htri := abs_add_le ((A N - A M) * b N) (∑ k ∈ Ico M N, (A k - A M) * (b k - b (k + 1)))
    linarith
  rcases le_total m n with hmn | hnm
  · rw [Real.dist_eq, abs_sub_comm]; exact hbound hm hmn
  · rw [Real.dist_eq]; exact hbound hn hnm

private lemma tendsto_sum_chi_primes_div {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ_ne : χ ≠ 1) (hχ_real : ∀ k : ℕ, ((χ k).re : ℂ) = χ k ∧ |(χ k).re| ≤ 1) :
    ∃ L : ℝ, Tendsto (fun m : ℕ => ∑ p ∈ (Icc 2 m).filter Nat.Prime, (χ p).re / (p : ℝ))
      atTop (𝓝 L) := by
  obtain ⟨⟨Lχ, hLχ⟩, hchi0⟩ := psiChi_integral_and_littleo hχ_ne hχ_real
  -- Step 1: ∑_{1 ≤ k ≤ N} (χ k).re * Λ k / k → Lχ
  have hsum_vm : Tendsto (fun N : ℕ => ∑ k ∈ Icc 1 N, (χ k).re * Λ k / (k : ℝ)) atTop (𝓝 Lχ) := by
    have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hint_tend : Tendsto (fun N : ℕ =>
        ∫ t : ℝ in (0 : ℝ)..(Real.log (N : ℝ)), (psiChi χ (Real.exp t) / Real.exp t))
        atTop (𝓝 Lχ) := hLχ.comp hlog_tend
    have hdiv_tend : Tendsto (fun N : ℕ => psiChi χ (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      hchi0.comp tendsto_natCast_atTop_atTop
    have hadd := hint_tend.add hdiv_tend
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [integral_psiChi_log_nat χ hN]
    ring
  -- Step 2: non-prime terms are summable
  have hnonprime_summable : Summable (fun k : ℕ => if ¬ k.Prime then (χ k).re * Λ k / (k : ℝ) else 0) := by
    refine Summable.of_norm_bounded summable_nonprime_vonMangoldt_div fun k => ?_
    by_cases hk : k.Prime
    · simp [hk]
    · simp only [hk, not_false_eq_true, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hχ_real k).2)
        (Nat.cast_nonneg k)
  have hnonprime_tend : ∃ Lnp : ℝ, Tendsto (fun N : ℕ =>
      ∑ k ∈ (Icc 1 N).filter (fun k => ¬ k.Prime), (χ k).re * Λ k / (k : ℝ)) atTop (𝓝 Lnp) := by
    refine ⟨∑' k : ℕ, (if ¬ k.Prime then (χ k).re * Λ k / (k : ℝ) else 0), ?_⟩
    have h1 := (hnonprime_summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun N => ?_
    rw [Finset.sum_filter]
    have hrange : range (N + 1) = insert 0 (Icc 1 N) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [Function.comp_apply, hrange, Finset.sum_insert (by simp)]
    simp
  obtain ⟨Lnp, hLnp⟩ := hnonprime_tend
  -- Step 3: ∑_{p ∈ (Icc 2 N).filter Prime} (χ p).re * log p / p converges
  let a : ℕ → ℝ := fun k => if k.Prime then (χ k).re * Real.log (k : ℝ) / (k : ℝ) else 0
  have ha_conv : Tendsto (fun N : ℕ => ∑ k ∈ Icc 2 N, a k) atTop (𝓝 (Lχ - Lnp)) := by
    refine (hsum_vm.sub hLnp).congr fun N => ?_
    have hsplit := Finset.sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime
      (fun k => (χ k).re * Λ k / (k : ℝ))
    have hprime_eq : (∑ k ∈ (Icc 1 N).filter Nat.Prime, (χ k).re * Λ k / (k : ℝ)) =
        ∑ k ∈ Icc 2 N, a k := by
      rw [Finset.sum_filter]
      have hsub : ∀ k ∈ Icc 2 N,
          (if k.Prime then (χ k).re * Λ k / (k : ℝ) else 0) = a k := by
        intro k _
        dsimp only [a]
        split_ifs with hp
        · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        · rfl
      by_cases hN1 : 1 ≤ N
      · have hIcc : Icc 1 N = insert 1 (Icc 2 N) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp only [Nat.not_prime_one, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl hsub
      · have hN0 : N = 0 := by omega
        subst hN0; simp
    linarith
  -- Step 4: Abel's test with 1 / log k
  obtain ⟨L', hL'⟩ := abel_test_inv_log ⟨Lχ - Lnp, ha_conv⟩
  refine ⟨L', hL'.congr fun m => ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  dsimp only [a]
  split_ifs with hp
  · have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    field_simp [hlog_ne]
  · simp

/-! ### Section 4: Quadratic Dirichlet Character for Non-Square `n` -/

private lemma odd_of_coprime_four_mul {a n : ℕ} (h : a.Coprime (4 * n)) : Odd a := by
  have h2 : a.Coprime 2 := h.coprime_dvd_right (by omega : 2 ∣ 4 * n)
  exact Nat.odd_iff.mpr (Nat.Coprime.symm h2 |> fun hc => by
    have := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hc
    omega)

private noncomputable def jacobiDirichletChar (n : ℕ) (hn : 0 < n) :
    DirichletCharacter ℂ (4 * n) where
  toFun a := if IsUnit a then ((jacobiSym (n : ℤ) a.val : ℤ) : ℂ) else 0
  map_one' := by
    have : Fact (1 < 4 * n) := ⟨by omega⟩
    simp [ZMod.val_one, jacobiSym.one_right]
  map_mul' a b := by
    by_cases ha : IsUnit a
    · by_cases hb : IsUnit b
      · have hab : IsUnit (a * b) := ha.mul hb
        simp only [ha, hb, hab, ↓reduceIte]
        have : NeZero (4 * n) := ⟨by omega⟩
        have hca : a.val.Coprime (4 * n) := (ZMod.isUnit_iff_coprime a.val (4 * n)).mp (by simpa using ha)
        have hcb : b.val.Coprime (4 * n) := (ZMod.isUnit_iff_coprime b.val (4 * n)).mp (by simpa using hb)
        have hoa : Odd a.val := odd_of_coprime_four_mul hca
        have hob : Odd b.val := odd_of_coprime_four_mul hcb
        have ha0 : a.val ≠ 0 := by rcases hoa with ⟨k, hk⟩; omega
        have hb0 : b.val ≠ 0 := by rcases hob with ⟨k, hk⟩; omega
        have hmod := jacobiSym.mod_right' n (hoa.mul hob)
        rw [ZMod.val_mul, ← hmod, jacobiSym.mul_right' (n : ℤ) ha0 hb0]
        push_cast
        rfl
      · have hab : ¬ IsUnit (a * b) := fun h => hb (IsUnit.mul_iff.mp h).2
        simp [hb, hab]
    · have hab : ¬ IsUnit (a * b) := fun h => ha (IsUnit.mul_iff.mp h).1
      simp [ha, hab]
  map_nonunit' a ha := by simp [ha]

private lemma jacobiDirichletChar_apply (n : ℕ) (hn : 0 < n) (a : ZMod (4 * n)) :
    jacobiDirichletChar n hn a = if IsUnit a then ((jacobiSym (n : ℤ) a.val : ℤ) : ℂ) else 0 := rfl

private lemma jacobiDirichletChar_real (n : ℕ) (hn : 0 < n) (k : ℕ) :
    ((jacobiDirichletChar n hn k).re : ℂ) = jacobiDirichletChar n hn k ∧
    |(jacobiDirichletChar n hn k).re| ≤ 1 := by
  rw [jacobiDirichletChar_apply]
  split_ifs with hu
  · rcases jacobiSym.trichotomy (n : ℤ) (k : ZMod (4 * n)).val with h | h | h <;> (rw [h]; simp)
  · simp

private lemma jacobiDirichletChar_prime_eq (n : ℕ) (hn : 0 < n) {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hndvd : ¬ p ∣ n) :
    (jacobiDirichletChar n hn p).re = (jacobiSym (n : ℤ) p : ℝ) := by
  have : NeZero (4 * n) := ⟨by omega⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcop : p.Coprime (4 * n) := by
    refine Nat.Coprime.mul_right ?_ (hp.coprime_iff_not_dvd.mpr hndvd)
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by
      have : p ≤ 4 := Nat.le_of_dvd (by norm_num) hd
      have : p ≠ 4 := fun h4 => by subst h4; exact absurd hp (by decide)
      have : p = 3 := by omega
      subst this
      norm_num at hd)
  have hu : IsUnit (p : ZMod (4 * n)) := (ZMod.isUnit_iff_coprime p (4 * n)).mpr hcop
  rw [jacobiDirichletChar_apply, if_pos hu, ZMod.val_natCast, ← jacobiSym.mod_right' n hp_odd]
  simp

private lemma isSquare_of_forall_even_factorization {n : ℕ} (hn : n ≠ 0)
    (heven : ∀ q : ℕ, Even (n.factorization q)) : IsSquare n := by
  let m : ℕ := ∏ q ∈ n.primeFactors, q ^ (n.factorization q / 2)
  refine ⟨m, ?_⟩
  rw [← sq]
  have hm2 : m ^ 2 = ∏ q ∈ n.primeFactors, q ^ (n.factorization q) := by
    dsimp only [m]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← pow_mul]
    congr 1
    obtain ⟨k, hk⟩ := heven q
    omega
  rw [hm2]
  exact (Nat.prod_factorization_pow_eq_self hn).symm

private lemma jacobiDirichletChar_ne_one {n : ℕ} (hn : 0 < n) (hns : ¬ IsSquare n) :
    jacobiDirichletChar n hn ≠ 1 := by
  have : NeZero (4 * n) := ⟨by omega⟩
  -- Helper: show there is b coprime to 4 * n with jacobiSym n b = -1
  suffices h : ∃ b : ℕ, b.Coprime (4 * n) ∧ jacobiSym (n : ℤ) b = -1 by
    obtain ⟨b, hcop, hjac⟩ := h
    intro heq
    have hval := congrArg (fun (χ : DirichletCharacter ℂ (4 * n)) => χ b) heq
    have hu : IsUnit (b : ZMod (4 * n)) := (ZMod.isUnit_iff_coprime b (4 * n)).mpr hcop
    have hb_odd : Odd b := odd_of_coprime_four_mul hcop
    have h1 : (1 : DirichletCharacter ℂ (4 * n)) b = 1 := MulChar.one_apply hu
    have h2 : jacobiDirichletChar n hn b = -1 := by
      rw [jacobiDirichletChar_apply, if_pos hu, ZMod.val_natCast, ← jacobiSym.mod_right' n hb_odd, hjac]
      norm_num
    rw [h1, h2] at hval
    norm_num at hval
  by_cases hodd : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ Odd (n.factorization q)
  · -- Case 1: some odd prime q divides n to an odd power
    obtain ⟨q, hq_prime, hq_ne2, hq_odd_exp⟩ := hodd
    set e : ℕ := n.factorization q
    have he_pos : 0 < e := by rcases hq_odd_exp with ⟨k, hk⟩; omega
    have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
    set r : ℕ := n / q ^ e
    have hn_eq1 : n = q ^ e * r := (Nat.mul_div_cancel' hqe_dvd).symm
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrp
      · rw [hr0, mul_zero] at hn_eq1; omega
      · exact hrp
    have hq_ndvd_r : ¬ q ∣ r := by
      intro hdvd
      have : q ^ (e + 1) ∣ n := by
        rw [hn_eq1, pow_succ]
        exact mul_dvd_mul_left (q ^ e) hdvd
      have hle := (hq_prime.pow_dvd_iff_le_factorization hn.ne').mp this
      omega
    set t : ℕ := r.factorization 2
    have h2t_dvd : 2 ^ t ∣ r := Nat.ordProj_dvd r 2
    set r' : ℕ := r / 2 ^ t
    have hr_eq : r = 2 ^ t * r' := (Nat.mul_div_cancel' h2t_dvd).symm
    have hr'_pos : 0 < r' := by
      rcases Nat.eq_zero_or_pos r' with h0 | hp
      · rw [h0, mul_zero] at hr_eq; omega
      · exact hp
    have h2_ndvd_r' : ¬ 2 ∣ r' := by
      intro hdvd
      have : 2 ^ (t + 1) ∣ r := by
        rw [hr_eq, pow_succ]
        exact mul_dvd_mul_left (2 ^ t) hdvd
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hr_pos.ne').mp this
      omega
    have hr'_odd : Odd r' := Nat.odd_iff.mpr (by omega)
    have hq_odd : Odd q := hq_prime.odd_of_ne_two hq_ne2
    have hq_ndvd_r' : ¬ q ∣ r' := fun hdvd => hq_ndvd_r (by rw [hr_eq]; exact dvd_mul_of_dvd_right hdvd _)
    have hcop_mod : (q ^ e).Coprime (8 * r') := by
      refine Nat.Coprime.pow_left e ?_
      refine Nat.Coprime.mul_right ?_ (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_r')
      exact (hq_prime.coprime_iff_not_dvd.mpr fun hd => by
        have := hq_prime.dvd_of_dvd_pow (show q ∣ 2 ^ 3 by simpa using hd)
        have := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp this
        exact hq_ne2 this)
    -- Find a quadratic nonresidue u mod q
    have : Fact q.Prime := ⟨hq_prime⟩
    have hchar_ne2 : ringChar (ZMod q) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n q]; exact hq_ne2
    obtain ⟨u, hu_ns⟩ := FiniteField.exists_nonsquare hchar_ne2
    have hu_ne0 : u ≠ 0 := by rintro rfl; exact hu_ns IsSquare.zero
    have hleg_u : legendreSym q (u.val : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa using hu_ns
    have hua_cop : u.val.Coprime q := by
      refine (hq_prime.coprime_iff_not_dvd.mpr fun hd => ?_).symm
      have : (u.val : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff u.val q).mpr hd
      rw [ZMod.natCast_zmod_val] at this
      exact hu_ne0 this
    let b := (Nat.chineseRemainder hcop_mod u.val 1).1
    have hb_mod1 : b ≡ u.val [MOD q ^ e] := (Nat.chineseRemainder hcop_mod u.val 1).2.1
    have hb_mod2 : b ≡ 1 [MOD 8 * r'] := (Nat.chineseRemainder hcop_mod u.val 1).2.2
    have hb_mod8 : b ≡ 1 [MOD 8] := hb_mod2.of_dvd (dvd_mul_right 8 r')
    have hb_mod4 : b % 4 = 1 := by
      have h1 : b % 8 = 1 := by simpa [Nat.ModEq] using hb_mod8
      omega
    have hb_odd : Odd b := Nat.odd_iff.mpr (by omega)
    have hb_cop_qe : b.Coprime (q ^ e) := by
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hb_mod1]
      exact hua_cop.pow_right e
    have hb_cop_8r' : b.Coprime (8 * r') := by
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hb_mod2]
      exact Nat.coprime_one_left _
    have hb_cop_4n : b.Coprime (4 * n) := by
      have h2_cop : b.Coprime 2 := hb_cop_8r'.coprime_dvd_right (by omega : 2 ∣ 8 * r')
      have hr'_cop : b.Coprime r' := hb_cop_8r'.coprime_dvd_right (dvd_mul_left r' 8)
      rw [hn_eq1, hr_eq]
      have h4n_eq : 4 * (q ^ e * (2 ^ t * r')) = (2 ^ (t + 2)) * (q ^ e * r') := by ring
      rw [h4n_eq]
      exact (h2_cop.pow_right (t + 2)).mul_right (hb_cop_qe.mul_right hr'_cop)
    refine ⟨b, hb_cop_4n, ?_⟩
    rw [hn_eq1, hr_eq]
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.pow_left]
    -- Factor 1: jacobiSym q b = -1
    have hJq : jacobiSym (q : ℤ) b = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd hb_mod4]
      rw [← jacobiSym.legendreSym.to_jacobiSym q (b : ℤ)]
      have hb_modq : b ≡ u.val [MOD q] := hb_mod1.of_dvd (dvd_pow_self q he_pos.ne')
      rw [legendreSym.mod q (b : ℤ)]
      have hmod_eq : (b : ℤ) % (q : ℤ) = (u.val : ℤ) % (q : ℤ) := by
        exact_mod_cast hb_modq
      rw [hmod_eq, ← legendreSym.mod q (u.val : ℤ), hleg_u]
    -- Factor 2: jacobiSym 2 b = 1
    have hJ2 : jacobiSym (2 : ℤ) b = 1 := by
      rw [jacobiSym.at_two hb_odd, ZMod.χ₈_nat_mod_eight]
      have h1 : b % 8 = 1 := by simpa [Nat.ModEq] using hb_mod8
      rw [h1]; decide
    -- Factor 3: jacobiSym r' b = 1
    have hJr' : jacobiSym (r' : ℤ) b = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hr'_odd hb_mod4]
      have hb_modr' : b ≡ 1 [MOD r'] := hb_mod2.of_dvd (dvd_mul_left r' 8)
      rw [jacobiSym.mod_left]
      have hmod_eq : (b : ℤ) % (r' : ℤ) = (1 : ℤ) % (r' : ℤ) := by
        exact_mod_cast hb_modr'
      rw [hmod_eq, ← jacobiSym.mod_left, jacobiSym.one_left]
    rw [hJq, hJ2, hJr', one_pow, mul_one, mul_one, hq_odd_exp.neg_one_pow]
  · -- Case 2: every odd prime has even exponent in n, so n.factorization 2 is odd!
    push Not at hodd
    have h2_odd : Odd (n.factorization 2) := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      apply hns
      refine isSquare_of_forall_even_factorization hn.ne' fun q => ?_
      by_cases hqp : q.Prime
      · by_cases hq2 : q = 2
        · subst hq2; exact hnot
        · exact Nat.not_odd_iff_even.mp (hodd q hqp hq2)
      · rw [Nat.factorization_eq_zero_of_not_prime n hqp]; exact Even.zero
    set e : ℕ := n.factorization 2
    have h2e_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
    set r : ℕ := n / 2 ^ e
    have hn_eq : n = 2 ^ e * r := (Nat.mul_div_cancel' h2e_dvd).symm
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | hp
      · rw [h0, mul_zero] at hn_eq; omega
      · exact hp
    have h2_ndvd_r : ¬ 2 ∣ r := by
      intro hdvd
      have : 2 ^ (e + 1) ∣ n := by
        rw [hn_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ e) hdvd
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp this
      omega
    have hr_sq : IsSquare r := by
      refine isSquare_of_forall_even_factorization hr_pos.ne' fun q => ?_
      by_cases hqp : q.Prime
      · by_cases hq2 : q = 2
        · subst hq2
          rw [Nat.factorization_eq_zero_of_not_dvd h2_ndvd_r]; exact Even.zero
        · have hfac : n.factorization q = r.factorization q := by
            rw [hn_eq, Nat.factorization_mul (by positivity) hr_pos.ne', Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hq2,
              zero_add]
          rw [← hfac]
          exact Nat.not_odd_iff_even.mp (hodd q hqp hq2)
      · rw [Nat.factorization_eq_zero_of_not_prime r hqp]; exact Even.zero
    obtain ⟨m, hm_eq⟩ := hr_sq
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp at hm_eq; omega
      · exact hp
    have hm_odd : Odd m := by
      by_contra hnot
      have h2m : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
      exact h2_ndvd_r (by rw [hm_eq]; exact dvd_mul_of_dvd_left h2m m)
    have hcop_8m : Nat.Coprime 8 m := by
      have h2m : Nat.Coprime 2 m := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
        rcases hm_odd with ⟨k, hk⟩; omega)
      simpa using h2m.pow_left 3
    let b := (Nat.chineseRemainder hcop_8m 3 1).1
    have hb_mod8 : b ≡ 3 [MOD 8] := (Nat.chineseRemainder hcop_8m 3 1).2.1
    have hb_modm : b ≡ 1 [MOD m] := (Nat.chineseRemainder hcop_8m 3 1).2.2
    have hb8 : b % 8 = 3 := by simpa [Nat.ModEq] using hb_mod8
    have hb_odd : Odd b := Nat.odd_iff.mpr (by omega)
    have hb_cop2 : b.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    have hb_copm : b.Coprime m := by
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hb_modm]; exact Nat.coprime_one_left _
    have hb_cop_4n : b.Coprime (4 * n) := by
      rw [hn_eq, hm_eq]
      have h4n_eq : 4 * (2 ^ e * (m * m)) = 2 ^ (e + 2) * (m * m) := by ring
      rw [h4n_eq]
      exact (hb_cop2.pow_right (e + 2)).mul_right (hb_copm.mul_right hb_copm)
    refine ⟨b, hb_cop_4n, ?_⟩
    rw [hn_eq, hm_eq, ← sq]
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two hb_odd, ZMod.χ₈_nat_mod_eight, hb8]
    have hJ2 : ZMod.χ₈ (3 : ℕ) = -1 := by decide
    have hJm : jacobiSym ((m : ℤ) ^ 2) b = 1 :=
      jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact hb_copm.symm)
    rw [hJ2, hJm, mul_one, h2_odd.neg_one_pow]

end OMA_A020495_Proof

/-! ### Section 5: Final Proof of `OMA.R_oeis_a020495_R1_H1_R1.H1` -/

theorem OMA.solution : OMA.R_oeis_a020495_R1_H1_R1.H1 := by
  intro n hns
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hns IsSquare.zero)
  have : NeZero (4 * n) := ⟨by omega⟩
  let χ := OMA_A020495_Proof.jacobiDirichletChar n hn_pos
  have hχ_ne : χ ≠ 1 := OMA_A020495_Proof.jacobiDirichletChar_ne_one hn_pos hns
  have hχ_real := OMA_A020495_Proof.jacobiDirichletChar_real n hn_pos
  -- Step 1: ∑_{p ≤ m} (χ p).re / p converges
  obtain ⟨Lχ, hLχ⟩ := OMA_A020495_Proof.tendsto_sum_chi_primes_div hχ_ne hχ_real
  -- Step 2: ∑_{3 ≤ p ≤ m} (jacobiSym n p) / p differs from ∑_{2 ≤ p ≤ m} (χ p).re / p by a constant for m ≥ n
  let diffSum (m : ℕ) : ℝ :=
    (∑ p ∈ (Ico 3 (m + 1)).filter Nat.Prime, (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ)) -
    (∑ p ∈ (Icc 2 m).filter Nat.Prime, (χ p).re / (p : ℝ))
  have hdiff_const : ∀ m : ℕ, max 2 n ≤ m → diffSum m = diffSum (max 2 n) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih]
      dsimp only [diffSum]
      have hIco : Ico 3 (m + 1 + 1) = insert (m + 1) (Ico 3 (m + 1)) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        hIco, Finset.sum_insert (by simp), hIcc, Finset.sum_insert (by simp)]
      by_cases hp : (m + 1).Prime
      · have hndvd : ¬ (m + 1) ∣ n := Nat.not_dvd_of_pos_of_lt hn_pos (by omega)
        have heq := OMA_A020495_Proof.jacobiDirichletChar_prime_eq n hn_pos hp (by omega) hndvd
        rw [if_pos hp, if_pos hp, heq]
        ring
      · rw [if_neg hp, if_neg hp]
        ring
  have hjac_tend : ∃ L : ℝ, Tendsto (fun m : ℕ =>
      ∑ p ∈ (Ico 3 (m + 1)).filter Nat.Prime, (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ))
      atTop (𝓝 L) := by
    refine ⟨Lχ + diffSum (max 2 n), ?_⟩
    refine (hLχ.add tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 n)] with m hm
    rw [← hdiff_const m hm]
    dsimp only [diffSum]
    ring
  obtain ⟨L, hL⟩ := hjac_tend
  -- Step 3: Compare log (partialProduct n m) using OMA.R_oeis_a020495_R1.log_error
  have hlog_cauchy : CauchySeq (fun m : ℕ => Real.log (OMA.S_oeis_a020495.partialProduct n m)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (4 / ε + 1)
    refine ⟨max 2 (max K₁ K₂), fun a ha b hb => ?_⟩
    have hstep : ∀ {u v : ℕ}, max 2 (max K₁ K₂) ≤ u → u ≤ v →
        |Real.log (OMA.S_oeis_a020495.partialProduct n v) -
          Real.log (OMA.S_oeis_a020495.partialProduct n u)| < ε := by
      intro u v hu huv
      have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
      have huK1 : K₁ ≤ u := ((le_max_left K₁ K₂).trans (le_max_right 2 _)).trans hu
      have hvK1 : K₁ ≤ v := huK1.trans huv
      have huK2 : K₂ ≤ u := ((le_max_right K₁ K₂).trans (le_max_right 2 _)).trans hu
      have herr := OMA.R_oeis_a020495_R1.log_error n u v hu2 huv
      have htail_eq : (∑ p ∈ (Ico (u + 1) (v + 1)).filter Nat.Prime, (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ)) =
          (∑ p ∈ (Ico 3 (v + 1)).filter Nat.Prime, (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ)) -
          (∑ p ∈ (Ico 3 (u + 1)).filter Nat.Prime, (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ)) := by
        simp only [Finset.sum_filter]
        rw [eq_sub_iff_add_eq', Finset.sum_Ico_consecutive _ (by omega) (by omega)]
      have htail_lt : |∑ p ∈ (Ico (u + 1) (v + 1)).filter Nat.Prime, (jacobiSym (n : ℤ) p : ℝ) / (p : ℝ)| < ε / 2 := by
        rw [htail_eq]
        simpa [Real.dist_eq] using hK₁ v hvK1 u huK1
      have hu_pos : (0 : ℝ) < (u : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < u by omega))
      have hv_pos : (0 : ℝ) < (v : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < v by omega))
      have h2u : 2 / ((u : ℝ) - 1) < ε / 2 := by
        have hK2' : (K₂ : ℝ) ≤ (u : ℝ) := by exact_mod_cast huK2
        have hg : 4 / ε < (u : ℝ) - 1 := by linarith
        rw [div_lt_iff₀ hε] at hg
        rw [div_lt_iff₀ hu_pos]
        linarith
      have h2v : (0 : ℝ) < 2 / ((v : ℝ) - 1) := by positivity
      rw [abs_le] at herr
      rw [abs_lt] at htail_lt ⊢
      constructor <;> linarith
    rcases le_total a b with hab | hba
    · rw [Real.dist_eq, abs_sub_comm]; exact hstep ha hab
    · rw [Real.dist_eq]; exact hstep hb hba
  obtain ⟨Llog, hLlog⟩ := cauchySeq_tendsto_of_complete hlog_cauchy
  refine ⟨Real.exp Llog, Real.exp_pos Llog, ?_⟩
  have hexp_tend : Tendsto (fun m : ℕ => OMA.S_oeis_a020495.partialProduct n m) atTop (𝓝 (Real.exp Llog)) := by
    simpa only [Real.exp_log (OMA.R_oeis_a020495_R1.product_pos n _), Function.comp_def] using hLlog.rexp
  refine hexp_tend.congr fun m => ?_
  unfold OMA.S_oeis_a020495.partialProduct
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, h1⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h3, by omega⟩
