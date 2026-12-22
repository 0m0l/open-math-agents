import OMAReductions.R_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1

-- Step riemannZeta.simple_prop_lt.R1.H1.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `riemannZeta.simple_prop_lt.R1.H1.R1.H1.R1.H1`

Establishes both analytic identities for the cosine integral kernel
`K x = ∫ t in (-1/2)..(1/2), cos (√2 * t) * cos (2 * π * x * t)`:
1. **Closed-form `sinc` ratio**: via product-to-sum and the Fundamental Theorem of Calculus
   `∫_{-1/2}^{1/2} cos (c * t) dt = Real.sinc (c / 2)`, giving
   `K x = (Real.sinc (π * x - 1 / √2) + Real.sinc (π * x + 1 / √2)) / 2` and
   `K 0 = Real.sinc (1 / √2)`.
2. **Small-gap lower bound on `[0, 1 / 3]`**: for `t ∈ [-1/2, 1/2]`, `|√2 * t| ≤ π / 2` gives
   `0 ≤ cos (√2 * t)` while `|2 * π * x * t| ≤ π / 3` gives `1 / 2 ≤ cos (2 * π * x * t)`, so
   `intervalIntegral.integral_mono_on` yields `(1 / 2) * K 0 ≤ K x` and hence
   `1 / 4 ≤ (K x / K 0) ^ 2`.
-/

namespace OMA.RiemannZetaThreePointSincH1

private lemma sqrt_two_div_two : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_eq_div_iff (by norm_num) hne]
  linarith

private lemma integral_cos_mul_eq_sinc (c : ℝ) :
    ∫ t in (-(1 : ℝ) / 2)..(1 / 2), Real.cos (c * t) = Real.sinc (c / 2) := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      zero_div, Real.sinc_zero]
    ring
  · have hderiv : ∀ t ∈ Set.uIcc (-(1 : ℝ) / 2) (1 / 2),
        HasDerivAt (fun s : ℝ => Real.sin (c * s) / c) (Real.cos (c * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      have h2 : HasDerivAt (fun s : ℝ => Real.sin (c * s)) (Real.cos (c * t) * c) t :=
        (Real.hasDerivAt_sin (c * t)).comp t h1
      exact (h2.div_const c).congr_deriv (mul_div_cancel_right₀ (Real.cos (c * t)) hc)
    have hint : IntervalIntegrable (fun t : ℝ => Real.cos (c * t)) MeasureTheory.volume
        (-(1 : ℝ) / 2) (1 / 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hc2 : c / 2 ≠ 0 := div_ne_zero hc (by norm_num)
    rw [Real.sinc_of_ne_zero hc2]
    rw [show c * (1 / 2) = c / 2 by ring, show c * (-(1 : ℝ) / 2) = -(c / 2) by ring, Real.sin_neg,
        div_div_eq_mul_div]
    ring

private lemma kernel_eq_sinc (x : ℝ) :
    (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
        Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t)) =
      (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) / 2 := by
  have htrig : ∀ t : ℝ,
      Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t) =
        (1 / 2 : ℝ) * (Real.cos ((2 * Real.pi * x - Real.sqrt 2) * t) +
          Real.cos ((2 * Real.pi * x + Real.sqrt 2) * t)) := by
    intro t
    have h1 : (2 * Real.pi * x - Real.sqrt 2) * t = 2 * Real.pi * x * t - Real.sqrt 2 * t := by ring
    have h2 : (2 * Real.pi * x + Real.sqrt 2) * t = 2 * Real.pi * x * t + Real.sqrt 2 * t := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  have heq : (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
        Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t)) =
      ∫ t in (-(1 : ℝ) / 2)..(1 / 2),
        (1 / 2 : ℝ) * (Real.cos ((2 * Real.pi * x - Real.sqrt 2) * t) +
          Real.cos ((2 * Real.pi * x + Real.sqrt 2) * t)) := by
    congr 1
    funext t
    exact htrig t
  rw [heq, intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun t : ℝ => Real.cos ((2 * Real.pi * x - Real.sqrt 2) * t))
      MeasureTheory.volume (-(1 : ℝ) / 2) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t : ℝ => Real.cos ((2 * Real.pi * x + Real.sqrt 2) * t))
      MeasureTheory.volume (-(1 : ℝ) / 2) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2,
      integral_cos_mul_eq_sinc (2 * Real.pi * x - Real.sqrt 2),
      integral_cos_mul_eq_sinc (2 * Real.pi * x + Real.sqrt 2)]
  have hm : (2 * Real.pi * x - Real.sqrt 2) / 2 = Real.pi * x - 1 / Real.sqrt 2 := by
    rw [sub_div, show (2 : ℝ) * Real.pi * x / 2 = Real.pi * x by ring, sqrt_two_div_two]
  have hp : (2 * Real.pi * x + Real.sqrt 2) / 2 = Real.pi * x + 1 / Real.sqrt 2 := by
    rw [add_div, show (2 : ℝ) * Real.pi * x / 2 = Real.pi * x by ring, sqrt_two_div_two]
  rw [hm, hp]
  ring

private lemma kernel_zero_eq :
    (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
        Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * 0 * t)) =
      Real.sinc (1 / Real.sqrt 2) := by
  have heq : (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
        Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * 0 * t)) =
      ∫ t in (-(1 : ℝ) / 2)..(1 / 2), Real.cos (Real.sqrt 2 * t) := by
    congr 1
    funext t
    simp
  rw [heq, integral_cos_mul_eq_sinc (Real.sqrt 2), sqrt_two_div_two]

private lemma kernel_zero_pos :
    0 < ∫ t in (-(1 : ℝ) / 2)..(1 / 2),
        Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * 0 * t) := by
  rw [kernel_zero_eq]
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hu_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hu_le1 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one hsq_pos]
    exact hsq_ge1
  have hu_lt_pi : 1 / Real.sqrt 2 < Real.pi := by linarith [Real.pi_gt_three]
  rw [Real.sinc_of_ne_zero hu_pos.ne']
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt_pi) hu_pos

private lemma kernel_ratio_eq (x : ℝ) :
    (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
        Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t)) /
      (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
        Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * 0 * t)) =
      (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
        (2 * Real.sinc (1 / Real.sqrt 2)) := by
  rw [kernel_eq_sinc x, kernel_zero_eq, div_div]

private lemma small_gap_lower (x : ℝ) (hx0 : 0 ≤ x) (hx13 : x ≤ 1 / 3) :
    (1 / 4 : ℝ) ≤
      ((∫ t in (-(1 : ℝ) / 2)..(1 / 2),
          Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t)) /
        (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
          Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * 0 * t))) ^ 2 := by
  have hK0_pos := kernel_zero_pos
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpoint : ∀ t ∈ Set.Icc (-(1 : ℝ) / 2) (1 / 2),
      (1 / 2 : ℝ) * (Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * 0 * t)) ≤
        Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t) := by
    intro t ⟨ht1, ht2⟩
    have hcos_sq : 0 ≤ Real.cos (Real.sqrt 2 * t) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> nlinarith
    have hcos_x : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * x * t) := by
      rcases le_total 0 t with ht0 | ht0
      · have hxt : x * t ≤ 1 / 6 := by nlinarith
        have hle : 2 * Real.pi * x * t ≤ Real.pi / 3 := by nlinarith [Real.pi_pos]
        have h0 : 0 ≤ 2 * Real.pi * x * t := by positivity
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hle
      · rw [← Real.cos_neg (2 * Real.pi * x * t)]
        have hxt : -(x * t) ≤ 1 / 6 := by nlinarith
        have hxt0 : 0 ≤ -(x * t) := by nlinarith
        have hle : -(2 * Real.pi * x * t) ≤ Real.pi / 3 := by nlinarith [Real.pi_pos]
        have h0 : 0 ≤ -(2 * Real.pi * x * t) := by nlinarith [Real.pi_pos]
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hle
    have hcos0 : Real.cos (2 * Real.pi * 0 * t) = 1 := by simp
    rw [hcos0, mul_one]
    nlinarith
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℝ) * (Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * 0 * t)))
      MeasureTheory.volume (-(1 : ℝ) / 2) (1 / 2) :=
    (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ => Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t))
      MeasureTheory.volume (-(1 : ℝ) / 2) (1 / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-(1 : ℝ) / 2) ≤ 1 / 2)
    hint_lhs hint_rhs hpoint
  rw [intervalIntegral.integral_const_mul] at hmono
  have hratio : (1 / 2 : ℝ) ≤
      (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
          Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t)) /
        (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
          Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * 0 * t)) :=
    (le_div_iff₀ hK0_pos).mpr (by linarith)
  nlinarith

end OMA.RiemannZetaThreePointSincH1

open OMA.RiemannZetaThreePointSincH1 in
theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1.H1 :=
  ⟨kernel_ratio_eq, small_gap_lower⟩
