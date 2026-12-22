import OMAReductions.R_riemannZeta_simple_prop_lt_R1_H1_R1
import Mathlib
-- Reduction riemannZeta.simple_prop_lt.R1.H1.R1.H1.R1 of step riemannZeta.simple_prop_lt.R1.H1.R1.H1
-- Credit: @Oceanswave

/-
# Closed-Form `sinc` Kernel Evaluation & Compact-Triangle Reduction for `riemannZeta.simple_prop_lt.R1.H1.R1.H1`

Reduces `OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1.H1` (the global non-negative two-variable
integral inequality `1345 / 1000000 ≤ (x + y) / 3000 + w x + w y + 2 * w (x + y)`) by eliminating
all interval integrals and cutting the quadrant `x, y ≥ 0` down to a single bounded symmetric
triangle:

* `H1`: **Closed-Form `sinc` Evaluation & Small-Gap Lower Bound** —
  1. Product-to-sum and the Fundamental Theorem of Calculus evaluate `K x / K 0` identically to
     `(Real.sinc (π * x - 1 / √2) + Real.sinc (π * x + 1 / √2)) / (2 * Real.sinc (1 / √2))`.
  2. For every `0 ≤ x ≤ 1 / 3`, pointwise comparison `cos (2 * π * x * t) ≥ cos (π / 3) = 1 / 2`
     on `[-1 / 2, 1 / 2]` proves `1 / 4 ≤ (K x / K 0) ^ 2`.
* `H2`: **Integral-Free Compact-Triangle `sinc` Core (`1 / 3 < x ≤ y`, `x + y < 4035 / 1000`)** —
  discharges `x + y ≥ 4035 / 1000` (from `(x + y) / 3000 ≥ 1345 / 1000000` and non-negativity of
  squares), discharges `x ≤ 1 / 3` and `y ≤ 1 / 3` (via `H1`), and uses `(x, y)` symmetry to
  restrict to the compact triangle `1 / 3 < x ≤ y`, `x + y < 4035 / 1000`.
-/

namespace OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1

/-- Exact `sinc` closed form of the normalized cosine kernel `K x / K 0` together with the
uniform lower bound `1 / 4 ≤ (K x / K 0) ^ 2` on `[0, 1 / 3]`. -/
def H1 : Prop :=
  let K (x : ℝ) := ∫ t in (-(1 : ℝ) / 2)..(1 / 2),
    Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t)
  (∀ x : ℝ, K x / K 0 =
    (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2))) ∧
  (∀ x : ℝ, 0 ≤ x → x ≤ 1 / 3 → (1 / 4 : ℝ) ≤ (K x / K 0) ^ 2)

/-- Integral-free closed-form `sinc` inequality restricted to the compact symmetric triangle
`1 / 3 < x ≤ y`, `x + y < 4035 / 1000`. -/
def H2 : Prop :=
  let g (x : ℝ) :=
    (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2))
  ∀ x y : ℝ, 1 / 3 < x → x ≤ y → x + y < 4035 / 1000 →
    (1345 / 1000000 : ℝ) ≤ (x + y) / 3000 + g x ^ 2 + g y ^ 2 + 2 * g (x + y) ^ 2

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1.H1 := by
  intro h1 h2 x y hx hy
  dsimp only at h1 ⊢
  obtain ⟨hsinc, hsmall⟩ := h1
  set K : ℝ → ℝ := fun z => ∫ t in (-(1 : ℝ) / 2)..(1 / 2),
    Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * z * t)
  change (1345 / 1000000 : ℝ) ≤
    (x + y) / 3000 + (K x / K 0) ^ 2 + (K y / K 0) ^ 2 + 2 * (K (x + y) / K 0) ^ 2
  by_cases hsum : (4035 / 1000 : ℝ) ≤ x + y
  · have hsq1 : 0 ≤ (K x / K 0) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (K y / K 0) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ (K (x + y) / K 0) ^ 2 := sq_nonneg _
    linarith
  · by_cases hx13 : x ≤ 1 / 3
    · have hwx : (1 / 4 : ℝ) ≤ (K x / K 0) ^ 2 := hsmall x hx hx13
      have hsq2 : 0 ≤ (K y / K 0) ^ 2 := sq_nonneg _
      have hsq3 : 0 ≤ (K (x + y) / K 0) ^ 2 := sq_nonneg _
      linarith
    · by_cases hy13 : y ≤ 1 / 3
      · have hwy : (1 / 4 : ℝ) ≤ (K y / K 0) ^ 2 := hsmall y hy hy13
        have hsq1 : 0 ≤ (K x / K 0) ^ 2 := sq_nonneg _
        have hsq3 : 0 ≤ (K (x + y) / K 0) ^ 2 := sq_nonneg _
        linarith
      · have hsum' : x + y < 4035 / 1000 := lt_of_not_ge hsum
        have hx' : 1 / 3 < x := lt_of_not_ge hx13
        have hy' : 1 / 3 < y := lt_of_not_ge hy13
        rw [hsinc x, hsinc y, hsinc (x + y)]
        rcases le_total x y with hxy | hyx
        · exact h2 x y hx' hxy hsum'
        · have htri := h2 y x hy' hyx (by linarith)
          dsimp only at htri
          rw [add_comm y x] at htri
          linarith

end OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1
namespace Sol_0
-- Step riemannZeta.simple_prop_lt.R1.H1.R1.H1.R1.H1
-- Credit: @Oceanswave

/-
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
theorem solution : OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1.H1 :=
  ⟨kernel_ratio_eq, small_gap_lower⟩
end Sol_0
namespace Sol_1
/-
# Proof of `riemannZeta.simple_prop_lt.R1.H1.R1.H1.R1.H2`

Proves the integral-free compact-triangle `sinc` inequality by rewriting `g x` in terms of
`sin (π x)` and `cos (π x)`, eliminating good intervals via monotonicity, and closing the
four remaining boxes by exact 1D Lagrange separation and quadratic Taylor bounds.
-/

-- Step riemannZeta.simple_prop_lt.R1.H1.R1.H1.R1.H2:
-- hypothesis H2 of reduction riemannZeta.simple_prop_lt.R1.H1.R1.H1.R1
-- Credit: @shirasemory

namespace OMA.P_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1_H2

private noncomputable def c : ℝ := 1 / Real.sqrt 2

private noncomputable def α : ℝ := c * Real.cos c / Real.sin c

private noncomputable def g (x : ℝ) : ℝ :=
  (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
    (2 * Real.sinc (1 / Real.sqrt 2))

/- ### Part 1: Elementary Taylor bounds for `Real.sin` and `Real.cos` on `[0, ∞)` -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (h' : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ t, 0 ≤ t → 0 ≤ f t := by
  intro t ht
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x).deriv]
        exact h' x (le_of_lt (by simpa [interior_Ici] using hx)))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) ht ht)

private lemma hasDerivAt_poly_term (n : ℕ) (a x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (n + 1) / a) (((n + 1 : ℕ) : ℝ) * x ^ n / a) x :=
  (hasDerivAt_pow (n + 1) x).div_const a

private lemma cos_ge_deg2 {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h := nonneg_of_deriv_nonneg (f := fun x => Real.cos x - (1 - x ^ 2 / 2))
    (f' := fun x => x - Real.sin x) (by norm_num)
    (fun x => by
      have hd : HasDerivAt (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2))
          (-Real.sin x - (0 - ((2 : ℕ) : ℝ) * x ^ 1 / 2)) x :=
        (Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_poly_term 1 2 x))
      convert hd using 1; push_cast; ring)
    (fun x hx => by linarith only [Real.sin_le hx]) t ht
  linarith only [h]

private lemma sin_ge_deg3 {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := nonneg_of_deriv_nonneg (f := fun x => Real.sin x - (x - x ^ 3 / 6))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2)) (by norm_num)
    (fun x => by
      have hd : HasDerivAt (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6))
          (Real.cos x - (1 - ((3 : ℕ) : ℝ) * x ^ 2 / 6)) x :=
        (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub (hasDerivAt_poly_term 2 6 x))
      convert hd using 1; push_cast; ring)
    (fun x hx => by linarith only [cos_ge_deg2 hx]) t ht
  linarith only [h]

private lemma cos_le_deg4 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
    (f' := fun x => Real.sin x - (x - x ^ 3 / 6)) (by norm_num)
    (fun x => by
      have hd : HasDerivAt (fun x : ℝ => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
          ((0 - ((2 : ℕ) : ℝ) * x ^ 1 / 2 + ((4 : ℕ) : ℝ) * x ^ 3 / 24) - -Real.sin x) x :=
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_poly_term 1 2 x)).add
          (hasDerivAt_poly_term 3 24 x)).sub (Real.hasDerivAt_cos x)
      convert hd using 1; push_cast; ring)
    (fun x hx => by linarith only [sin_ge_deg3 hx]) t ht
  linarith only [h]

private lemma sin_le_deg5 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
    (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (by norm_num)
    (fun x => by
      have hd : HasDerivAt (fun x : ℝ => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
          ((1 - ((3 : ℕ) : ℝ) * x ^ 2 / 6 + ((5 : ℕ) : ℝ) * x ^ 4 / 120) - Real.cos x) x :=
        (((hasDerivAt_id x).sub (hasDerivAt_poly_term 2 6 x)).add
          (hasDerivAt_poly_term 4 120 x)).sub (Real.hasDerivAt_sin x)
      convert hd using 1; push_cast; ring)
    (fun x hx => by linarith only [cos_le_deg4 hx]) t ht
  linarith only [h]

private lemma cos_ge_deg6 {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) (by norm_num)
    (fun x => by
      have hd : HasDerivAt
          (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
          (-Real.sin x -
            ((0 - ((2 : ℕ) : ℝ) * x ^ 1 / 2 + ((4 : ℕ) : ℝ) * x ^ 3 / 24) -
              ((6 : ℕ) : ℝ) * x ^ 5 / 720)) x :=
        (Real.hasDerivAt_cos x).sub
          ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_poly_term 1 2 x)).add
            (hasDerivAt_poly_term 3 24 x)).sub (hasDerivAt_poly_term 5 720 x))
      convert hd using 1; push_cast; ring)
    (fun x hx => by linarith only [sin_le_deg5 hx]) t ht
  linarith only [h]

private lemma sin_ge_deg7 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (by norm_num)
    (fun x => by
      have hd : HasDerivAt
          (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
          (Real.cos x -
            ((1 - ((3 : ℕ) : ℝ) * x ^ 2 / 6 + ((5 : ℕ) : ℝ) * x ^ 4 / 120) -
              ((7 : ℕ) : ℝ) * x ^ 6 / 5040)) x :=
        (Real.hasDerivAt_sin x).sub
          ((((hasDerivAt_id x).sub (hasDerivAt_poly_term 2 6 x)).add
            (hasDerivAt_poly_term 4 120 x)).sub (hasDerivAt_poly_term 6 5040 x))
      convert hd using 1; push_cast; ring)
    (fun x hx => by linarith only [cos_ge_deg6 hx]) t ht
  linarith only [h]

private lemma cos_le_deg8 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
    (f' := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) (by norm_num)
    (fun x => by
      have hd : HasDerivAt
          (fun x : ℝ => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
          ((((0 - ((2 : ℕ) : ℝ) * x ^ 1 / 2 + ((4 : ℕ) : ℝ) * x ^ 3 / 24) -
            ((6 : ℕ) : ℝ) * x ^ 5 / 720) + ((8 : ℕ) : ℝ) * x ^ 7 / 40320) - -Real.sin x) x :=
        (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_poly_term 1 2 x)).add
          (hasDerivAt_poly_term 3 24 x)).sub (hasDerivAt_poly_term 5 720 x)).add
          (hasDerivAt_poly_term 7 40320 x)).sub (Real.hasDerivAt_cos x)
      convert hd using 1; push_cast; ring)
    (fun x hx => by linarith only [sin_ge_deg7 hx]) t ht
  linarith only [h]

private lemma sin_le_deg9 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x)
    (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
    (by norm_num)
    (fun x => by
      have hd : HasDerivAt
          (fun x : ℝ => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x)
          ((((1 - ((3 : ℕ) : ℝ) * x ^ 2 / 6 + ((5 : ℕ) : ℝ) * x ^ 4 / 120) -
            ((7 : ℕ) : ℝ) * x ^ 6 / 5040) + ((9 : ℕ) : ℝ) * x ^ 8 / 362880) - Real.cos x) x :=
        (((((hasDerivAt_id x).sub (hasDerivAt_poly_term 2 6 x)).add
          (hasDerivAt_poly_term 4 120 x)).sub (hasDerivAt_poly_term 6 5040 x)).add
          (hasDerivAt_poly_term 8 362880 x)).sub (Real.hasDerivAt_sin x)
      convert hd using 1; push_cast; ring)
    (fun x hx => by linarith only [cos_le_deg8 hx]) t ht
  linarith only [h]

/- ### Part 2: Rational bounds on `π`, `c = 1 / √2`, and `α = c * cos c / sin c` -/

private lemma pi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
  have h := Real.pi_gt_d6; linarith only [h]

private lemma pi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
  have h := Real.pi_lt_d6; linarith only [h]

private lemma c_sq : c ^ 2 = 1 / 2 := by
  unfold c
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma c_pos : 0 < c := by
  unfold c; positivity

private lemma c_lo : (7071067 / 10000000 : ℝ) < c := by
  have hpos : 0 < c := c_pos
  have hsq : (7071067 / 10000000 : ℝ) ^ 2 < c ^ 2 := by rw [c_sq]; norm_num
  nlinarith only [hpos, hsq]

private lemma c_hi : c < (7071068 / 10000000 : ℝ) := by
  have hpos : 0 < c := c_pos
  have hsq : c ^ 2 < (7071068 / 10000000 : ℝ) ^ 2 := by rw [c_sq]; norm_num
  nlinarith only [hpos, hsq]

private lemma sin_c_pos : 0 < Real.sin c :=
  Real.sin_pos_of_pos_of_lt_pi c_pos (by linarith only [c_hi, pi_lo])

private lemma sin_c_bounds :
    (6496367 / 10000000 : ℝ) ≤ Real.sin c ∧ Real.sin c ≤ (6496370 / 10000000 : ℝ) := by
  have hlo : (7071067 / 10000000 : ℝ) ≤ c := c_lo.le
  have hhi : c ≤ (7071068 / 10000000 : ℝ) := c_hi.le
  have hpi2 : (7071068 / 10000000 : ℝ) ≤ Real.pi / 2 := by linarith only [pi_lo]
  constructor
  · have hm : Real.sin (7071067 / 10000000 : ℝ) ≤ Real.sin c :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_lo]) (hhi.trans hpi2) hlo
    have ht := sin_ge_deg7 (t := (7071067 / 10000000 : ℝ)) (by norm_num)
    norm_num at ht
    linarith only [hm, ht]
  · have hm : Real.sin c ≤ Real.sin (7071068 / 10000000 : ℝ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [c_pos, pi_lo]) hpi2 hhi
    have ht := sin_le_deg9 (t := (7071068 / 10000000 : ℝ)) (by norm_num)
    norm_num at ht
    linarith only [hm, ht]

private lemma cos_c_bounds :
    (7602430 / 10000000 : ℝ) ≤ Real.cos c ∧ Real.cos c ≤ (7602447 / 10000000 : ℝ) := by
  have hlo : (7071067 / 10000000 : ℝ) ≤ c := c_lo.le
  have hhi : c ≤ (7071068 / 10000000 : ℝ) := c_hi.le
  have hpi : (7071068 / 10000000 : ℝ) ≤ Real.pi := by linarith only [pi_lo]
  constructor
  · have hm : Real.cos (7071068 / 10000000 : ℝ) ≤ Real.cos c :=
      Real.cos_le_cos_of_nonneg_of_le_pi c_pos.le hpi hhi
    have ht := cos_ge_deg6 (t := (7071068 / 10000000 : ℝ)) (by norm_num)
    norm_num at ht
    linarith only [hm, ht]
  · have hm : Real.cos c ≤ Real.cos (7071067 / 10000000 : ℝ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (hhi.trans hpi) hlo
    have ht := cos_le_deg8 (t := (7071067 / 10000000 : ℝ)) (by norm_num)
    norm_num at ht
    linarith only [hm, ht]

private lemma alpha_bounds :
    (827497 / 1000000 : ℝ) ≤ α ∧ α ≤ (827500 / 1000000 : ℝ) := by
  unfold α
  obtain ⟨hs1, hs2⟩ := sin_c_bounds
  obtain ⟨hc1, hc2⟩ := cos_c_bounds
  have hspos := sin_c_pos
  have hcl := c_lo
  have hch := c_hi
  constructor
  · rw [le_div_iff₀ hspos]
    have h1 : (7071067 / 10000000 : ℝ) * (7602430 / 10000000) ≤ c * Real.cos c :=
      mul_le_mul hcl.le hc1 (by norm_num) c_pos.le
    linarith only [hs2, h1]
  · rw [div_le_iff₀ hspos]
    have h1 : c * Real.cos c ≤ (7071068 / 10000000 : ℝ) * (7602447 / 10000000) :=
      mul_le_mul hch.le hc2 (by linarith only [hc1]) (by norm_num)
    linarith only [hs1, h1]

/- ### Part 3: Algebraic simplification of `g x` -/

private lemma den_pos {x : ℝ} (hx : 1 / 3 < x) : 0 < (Real.pi * x) ^ 2 - 1 / 2 := by
  have hpi := pi_lo
  have h1 : (1 : ℝ) < Real.pi * x := by nlinarith only [hx, hpi]
  nlinarith only [h1]

private lemma g_eq {x : ℝ} (hx : 1 / 3 < x) :
    g x = (α * (Real.pi * x) * Real.sin (Real.pi * x) - (1 / 2) * Real.cos (Real.pi * x)) /
      ((Real.pi * x) ^ 2 - 1 / 2) := by
  have hpi := pi_lo
  have hch := c_hi
  have hcp := c_pos
  have h1 : (1 : ℝ) < Real.pi * x := by nlinarith only [hx, hpi]
  have humc : Real.pi * x - c ≠ 0 := by linarith only [h1, hch]
  have hupc : Real.pi * x + c ≠ 0 := by linarith only [h1, hcp]
  have hc0 : c ≠ 0 := hcp.ne'
  have hsc0 : Real.sin c ≠ 0 := sin_c_pos.ne'
  have hden_eq : (Real.pi * x) ^ 2 - 1 / 2 = (Real.pi * x - c) * (Real.pi * x + c) := by
    have := c_sq
    linarith only [this, show (Real.pi * x - c) * (Real.pi * x + c) = (Real.pi * x) ^ 2 - c ^ 2 by ring]
  unfold g α
  change (Real.sinc (Real.pi * x - c) + Real.sinc (Real.pi * x + c)) / (2 * Real.sinc c) = _
  rw [Real.sinc_of_ne_zero humc, Real.sinc_of_ne_zero hupc, Real.sinc_of_ne_zero hc0,
    Real.sin_sub, Real.sin_add, hden_eq]
  have hcsq : c ^ 2 = 1 / 2 := c_sq
  field_simp [humc, hupc, hc0, hsc0]
  ring_nf
  rw [hcsq]
  ring

private lemma g_eq_shift {x : ℝ} (hx : 1 / 3 < x) (k : ℕ) :
    (-1 : ℝ) ^ k * g x =
      (α * (Real.pi * x) * Real.sin (Real.pi * (x - k)) -
        (1 / 2) * Real.cos (Real.pi * (x - k))) /
      ((Real.pi * x) ^ 2 - 1 / 2) := by
  rw [g_eq hx]
  have harg : Real.pi * x = Real.pi * (x - k) + k * Real.pi := by ring
  rw [harg, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have h1 : (-1 : ℝ) ^ k *
      (α * (Real.pi * (x - k) + k * Real.pi) * ((-1) ^ k * Real.sin (Real.pi * (x - k))) -
        1 / 2 * ((-1) ^ k * Real.cos (Real.pi * (x - k)))) =
      ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
        (α * (Real.pi * (x - k) + k * Real.pi) * Real.sin (Real.pi * (x - k)) -
          1 / 2 * Real.cos (Real.pi * (x - k))) := by ring
  rw [mul_div_assoc', h1, hsq, one_mul, ← harg]

/- ### Part 4: Reusable monotonicity bounds for good intervals `G0, G1, G2` -/

private lemma mono_left_bound {k : ℕ} {a b x L : ℝ}
    (hx3 : 1 / 3 < x) (ha0 : 0 ≤ a) (hak : (k : ℝ) ≤ a) (_hab : a ≤ b) (hb : b ≤ k + 1 / 2)
    (hxa : a ≤ x) (hxb : x ≤ b)
    (hnum : L * ((3141593 / 1000000 * b) ^ 2 - 1 / 2) ≤
      (827497 / 1000000) * (3141592 / 1000000 * a) *
        (let t := 3141592 / 1000000 * (a - k)
         t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) -
      (1 / 2) * (let t := 3141592 / 1000000 * (a - k)
        1 - t ^ 2 / 2 + t ^ 4 / 24))
    (hL : 0 ≤ L) :
    L ≤ (-1 : ℝ) ^ k * g x := by
  rw [g_eq_shift hx3 k, le_div_iff₀ (den_pos hx3)]
  have hpi_l := pi_lo
  have hpi_h := pi_hi
  have hal := alpha_bounds.1
  set t0 : ℝ := 3141592 / 1000000 * (a - k)
  have ht0_nn : 0 ≤ t0 := by dsimp [t0]; linarith only [hak]
  have ht_le : t0 ≤ Real.pi * (x - k) := by
    have h1 : 0 ≤ x - k := by linarith only [hak, hxa]
    have h2 : a - k ≤ x - k := by linarith only [hxa]
    dsimp [t0]
    nlinarith only [hpi_l, h1, h2, hak]
  have ht_pi2 : Real.pi * (x - k) ≤ Real.pi / 2 := by
    have h1 : x - k ≤ 1 / 2 := by linarith only [hxb, hb]
    nlinarith only [hpi_l, h1]
  have hsin_m : Real.sin t0 ≤ Real.sin (Real.pi * (x - k)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht0_nn, hpi_l]) ht_pi2 ht_le
  have hsin_t : t0 - t0 ^ 3 / 6 + t0 ^ 5 / 120 - t0 ^ 7 / 5040 ≤ Real.sin t0 :=
    sin_ge_deg7 ht0_nn
  have hcos_m : Real.cos (Real.pi * (x - k)) ≤ Real.cos t0 :=
    Real.cos_le_cos_of_nonneg_of_le_pi ht0_nn (by linarith only [ht_pi2, hpi_l]) ht_le
  have hcos_t : Real.cos t0 ≤ 1 - t0 ^ 2 / 2 + t0 ^ 4 / 24 := cos_le_deg4 ht0_nn
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (x - k)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [ht0_nn, ht_le]) (by linarith only [ht_pi2, hpi_l])
  have hpx_ub : Real.pi * x ≤ 3141593 / 1000000 * b := by
    have hx0 : 0 ≤ x := by linarith only [ha0, hxa]
    nlinarith only [hpi_h, hxb, hx0]
  have hpx_nn : 0 ≤ Real.pi * x := by nlinarith only [hpi_l, ha0, hxa]
  have hden_ub : (Real.pi * x) ^ 2 - 1 / 2 ≤ (3141593 / 1000000 * b) ^ 2 - 1 / 2 := by
    have := pow_le_pow_left₀ hpx_nn hpx_ub 2
    linarith only [this]
  have hpx_lb : 3141592 / 1000000 * a ≤ Real.pi * x := by nlinarith only [hpi_l, ha0, hxa]
  have h1 : (827497 / 1000000) * (3141592 / 1000000 * a) ≤ α * (Real.pi * x) :=
    mul_le_mul hal hpx_lb (by linarith only [ha0]) (by linarith only [hal])
  have h2 : t0 - t0 ^ 3 / 6 + t0 ^ 5 / 120 - t0 ^ 7 / 5040 ≤ Real.sin (Real.pi * (x - k)) :=
    hsin_t.trans hsin_m
  have hprod : (827497 / 1000000) * (3141592 / 1000000 * a) *
      (t0 - t0 ^ 3 / 6 + t0 ^ 5 / 120 - t0 ^ 7 / 5040) ≤
      α * (Real.pi * x) * Real.sin (Real.pi * (x - k)) :=
    (mul_le_mul_of_nonneg_left h2 (by linarith only [ha0])).trans
      (mul_le_mul_of_nonneg_right h1 hsin_nn)
  have hLden := mul_le_mul_of_nonneg_left hden_ub hL
  dsimp only at hnum
  linarith only [hnum, hprod, hLden, hcos_m, hcos_t]

private lemma mono_right_bound {k : ℕ} {a b x L cosLB : ℝ}
    (ha3 : 1 / 3 < a) (ha : (k : ℝ) + 1 / 2 ≤ a) (_hab : a ≤ b) (hb : b ≤ k + 1)
    (hxa : a ≤ x) (hxb : x ≤ b)
    (hcosLB : cosLB ≤ Real.cos (Real.pi * ((k : ℝ) + 1 - x)))
    (hnum : L * ((3141593 / 1000000 * b) ^ 2 - 1 / 2) ≤
      (827497 / 1000000) * (3141592 / 1000000 * a) *
        (let w := 3141592 / 1000000 * ((k : ℝ) + 1 - b)
         w - w ^ 3 / 6 + w ^ 5 / 120 - w ^ 7 / 5040) +
      (1 / 2) * cosLB)
    (hL : 0 ≤ L) :
    L ≤ (-1 : ℝ) ^ k * g x := by
  have hx3 : 1 / 3 < x := lt_of_lt_of_le ha3 hxa
  rw [g_eq_shift hx3 k, le_div_iff₀ (den_pos hx3)]
  have hpi_l := pi_lo
  have hpi_h := pi_hi
  have hal := alpha_bounds.1
  set w : ℝ := Real.pi * ((k : ℝ) + 1 - x)
  have hsin_eq : Real.sin (Real.pi * (x - k)) = Real.sin w := by
    have : Real.pi * (x - k) = Real.pi - w := by dsimp [w]; ring
    rw [this, Real.sin_pi_sub]
  have hcos_eq : Real.cos (Real.pi * (x - k)) = -Real.cos w := by
    have : Real.pi * (x - k) = Real.pi - w := by dsimp [w]; ring
    rw [this, Real.cos_pi_sub]
  rw [hsin_eq, hcos_eq]
  set w0 : ℝ := 3141592 / 1000000 * ((k : ℝ) + 1 - b)
  have hw0_nn : 0 ≤ w0 := by dsimp [w0]; linarith only [hb]
  have hw_ge : w0 ≤ w := by
    have h1 : 0 ≤ (k : ℝ) + 1 - b := by linarith only [hb]
    have h2 : (k : ℝ) + 1 - b ≤ (k : ℝ) + 1 - x := by linarith only [hxb]
    dsimp [w0, w]
    nlinarith only [hpi_l, h1, h2]
  have hw_pi2 : w ≤ Real.pi / 2 := by
    have h1 : (k : ℝ) + 1 - x ≤ 1 / 2 := by linarith only [ha, hxa]
    dsimp [w]
    nlinarith only [hpi_l, h1]
  have hsin_m : Real.sin w0 ≤ Real.sin w :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hw0_nn, hpi_l]) hw_pi2 hw_ge
  have hsin_t : w0 - w0 ^ 3 / 6 + w0 ^ 5 / 120 - w0 ^ 7 / 5040 ≤ Real.sin w0 :=
    sin_ge_deg7 hw0_nn
  have hsin_nn : 0 ≤ Real.sin w :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hw0_nn, hw_ge]) (by linarith only [hw_pi2, hpi_l])
  have hpx_ub : Real.pi * x ≤ 3141593 / 1000000 * b := by
    have hx0 : 0 ≤ x := by linarith only [ha3, hxa]
    nlinarith only [hpi_h, hxb, hx0]
  have hpx_nn : 0 ≤ Real.pi * x := by nlinarith only [hpi_l, ha3, hxa]
  have hden_ub : (Real.pi * x) ^ 2 - 1 / 2 ≤ (3141593 / 1000000 * b) ^ 2 - 1 / 2 := by
    have := pow_le_pow_left₀ hpx_nn hpx_ub 2
    linarith only [this]
  have hpx_lb : 3141592 / 1000000 * a ≤ Real.pi * x := by nlinarith only [hpi_l, ha3, hxa]
  have h1 : (827497 / 1000000) * (3141592 / 1000000 * a) ≤ α * (Real.pi * x) :=
    mul_le_mul hal hpx_lb (by linarith only [ha3]) (by linarith only [hal])
  have h2 : w0 - w0 ^ 3 / 6 + w0 ^ 5 / 120 - w0 ^ 7 / 5040 ≤ Real.sin w :=
    hsin_t.trans hsin_m
  have hprod : (827497 / 1000000) * (3141592 / 1000000 * a) *
      (w0 - w0 ^ 3 / 6 + w0 ^ 5 / 120 - w0 ^ 7 / 5040) ≤
      α * (Real.pi * x) * Real.sin w :=
    (mul_le_mul_of_nonneg_left h2 (by linarith only [ha3])).trans
      (mul_le_mul_of_nonneg_right h1 hsin_nn)
  have hLden := mul_le_mul_of_nonneg_left hden_ub hL
  dsimp only at hnum
  linarith only [hnum, hprod, hLden, hcosLB]

private lemma cos_right_lb {k : ℕ} {a x : ℝ} (ha : (k : ℝ) + 1 / 2 ≤ a) (hxa : a ≤ x)
    (hx : x ≤ k + 1) :
    (let w1 := 3141593 / 1000000 * ((k : ℝ) + 1 - a)
     1 - w1 ^ 2 / 2 + w1 ^ 4 / 24 - w1 ^ 6 / 720) ≤
      Real.cos (Real.pi * ((k : ℝ) + 1 - x)) := by
  have hpi_l := pi_lo
  have hpi_h := pi_hi
  set w1 : ℝ := 3141593 / 1000000 * ((k : ℝ) + 1 - a)
  have hw_nn : 0 ≤ Real.pi * ((k : ℝ) + 1 - x) := by nlinarith only [hpi_l, hx]
  have hw_le : Real.pi * ((k : ℝ) + 1 - x) ≤ w1 := by
    have h1 : 0 ≤ (k : ℝ) + 1 - x := by linarith only [hx]
    have h2 : (k : ℝ) + 1 - x ≤ (k : ℝ) + 1 - a := by linarith only [hxa]
    dsimp [w1]; nlinarith only [hpi_h, h1, h2]
  have hw1_pi : w1 ≤ Real.pi := by
    have : (k : ℝ) + 1 - a ≤ 1 / 2 := by linarith only [ha]
    dsimp [w1]; nlinarith only [hpi_l, this]
  have hm : Real.cos w1 ≤ Real.cos (Real.pi * ((k : ℝ) + 1 - x)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hw_nn hw1_pi hw_le
  exact (cos_ge_deg6 (by dsimp [w1]; linarith only [hx, hxa])).trans hm

private lemma cos_right_nonneg {k : ℕ} {x : ℝ} (hx1 : (k : ℝ) + 1 / 2 ≤ x) (hx2 : x ≤ k + 1) :
    0 ≤ Real.cos (Real.pi * ((k : ℝ) + 1 - x)) := by
  have hpi := pi_lo
  have h1 : 0 ≤ (k : ℝ) + 1 - x := by linarith only [hx2]
  have h2 : (k : ℝ) + 1 - x ≤ 1 / 2 := by linarith only [hx1]
  exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith only [hpi, h1], by nlinarith only [hpi, h2]⟩

/- ### Part 5: Good intervals `G0 = (1/3, 1.015]`, `G1 = [1.106, 1.94]`, `G2 = [2.13, 2.88]` -/

private lemma g_sq_good_of_abs {z : ℝ} (h : (367 / 10000 : ℝ) ≤ |g z|) :
    (1345 / 1000000 : ℝ) ≤ g z ^ 2 := by
  have hsq : (367 / 10000 : ℝ) ^ 2 ≤ |g z| ^ 2 := by nlinarith only [h]
  rw [sq_abs] at hsq
  linarith only [hsq]

private lemma g_good_G0 {x : ℝ} (hx1 : 1 / 3 < x) (hx2 : x ≤ 1015 / 1000) :
    (1345 / 1000000 : ℝ) ≤ g x ^ 2 := by
  apply g_sq_good_of_abs
  have hge : (367 / 10000 : ℝ) ≤ g x := by
    by_cases h1 : x ≤ 1 / 2
    · have h0 := mono_left_bound (k := 0) (a := 1 / 3) (b := 1 / 2) (x := x)
        (L := 367 / 10000)
        hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1.le h1
        (by norm_num) (by norm_num)
      simpa using h0
    · push Not at h1
      by_cases h2 : x ≤ 85 / 100
      · simpa using mono_right_bound (k := 0) (a := 1 / 2) (b := 85 / 100) (x := x)
          (L := 367 / 10000) (cosLB := 0)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1.le h2
          (cos_right_nonneg (k := 0) (by norm_num; linarith) (by norm_num; linarith))
          (by norm_num) (by norm_num)
      · push Not at h2
        by_cases h3 : x ≤ 1
        · simpa using mono_right_bound (k := 0) (a := 85 / 100) (b := 1) (x := x)
            (L := 367 / 10000)
            (cosLB := let w1 := 3141593 / 1000000 * ((0 : ℝ) + 1 - 85 / 100)
              1 - w1 ^ 2 / 2 + w1 ^ 4 / 24 - w1 ^ 6 / 720)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2.le h3
            (by simpa using cos_right_lb (k := 0) (a := 85 / 100) (by norm_num) h2.le (by norm_num; linarith))
            (by norm_num) (by norm_num)
        · push Not at h3
          have hsh := g_eq_shift hx1 1
          simp only [pow_one, Nat.cast_one] at hsh
          have hg : g x = ((1 / 2) * Real.cos (Real.pi * (x - 1)) -
              α * (Real.pi * x) * Real.sin (Real.pi * (x - 1))) / ((Real.pi * x) ^ 2 - 1 / 2) := by
            have hneg : g x = -((α * (Real.pi * x) * Real.sin (Real.pi * (x - 1)) -
                1 / 2 * Real.cos (Real.pi * (x - 1))) / ((Real.pi * x) ^ 2 - 1 / 2)) := by
              linarith only [hsh]
            rw [hneg, ← neg_div]; ring
          rw [hg, le_div_iff₀ (den_pos hx1)]
          have hpi_l := pi_lo
          have hpi_h := pi_hi
          have hal_h := alpha_bounds.2
          set t := Real.pi * (x - 1)
          set t1 : ℝ := 3141593 / 1000000 * (15 / 1000)
          have ht_nn : 0 ≤ t := by dsimp [t]; nlinarith only [hpi_l, h3]
          have ht_le : t ≤ t1 := by dsimp [t, t1]; nlinarith only [hpi_h, h3, hx2]
          have hsin_le : Real.sin t ≤ t1 := (Real.sin_le ht_nn).trans ht_le
          have hcos_ge : 1 - t1 ^ 2 / 2 ≤ Real.cos t := by
            have hsq : t ^ 2 ≤ t1 ^ 2 := pow_le_pow_left₀ ht_nn ht_le 2
            exact (sub_le_sub_left (div_le_div_of_nonneg_right hsq (by norm_num)) 1).trans
              (cos_ge_deg2 ht_nn)
          have hpx_ub : Real.pi * x ≤ 3141593 / 1000000 * (1015 / 1000) := by
            nlinarith only [hpi_h, h3, hx2]
          have hden_ub : (Real.pi * x) ^ 2 - 1 / 2 ≤
              (3141593 / 1000000 * (1015 / 1000)) ^ 2 - 1 / 2 := by
            have := pow_le_pow_left₀ (by nlinarith only [hpi_l, h3]) hpx_ub 2
            linarith only [this]
          have hsin_nn : 0 ≤ Real.sin t :=
            Real.sin_nonneg_of_nonneg_of_le_pi ht_nn (by dsimp [t, t1] at ht_le ⊢; linarith only [ht_le, hpi_l])
          have hprod : α * (Real.pi * x) * Real.sin t ≤
              (827500 / 1000000) * (3141593 / 1000000 * (1015 / 1000)) * t1 := by
            have h1' : α * (Real.pi * x) ≤
                (827500 / 1000000) * (3141593 / 1000000 * (1015 / 1000)) :=
              mul_le_mul hal_h hpx_ub (by nlinarith only [hpi_l, h3]) (by norm_num)
            exact mul_le_mul h1' hsin_le hsin_nn (by norm_num)
          have hnum : (367 / 10000 : ℝ) * ((3141593 / 1000000 * (1015 / 1000)) ^ 2 - 1 / 2) ≤
              (1 / 2) * (1 - t1 ^ 2 / 2) -
              (827500 / 1000000) * (3141593 / 1000000 * (1015 / 1000)) * t1 := by
            dsimp [t1]; norm_num
          linarith only [hnum, hcos_ge, hprod, hden_ub]
  exact hge.trans (le_abs_self _)

private lemma g_good_G1 {x : ℝ} (hx1 : 1106 / 1000 ≤ x) (hx2 : x ≤ 1940 / 1000) :
    (1345 / 1000000 : ℝ) ≤ g x ^ 2 := by
  apply g_sq_good_of_abs
  have hge : (367 / 10000 : ℝ) ≤ -g x := by
    by_cases h1 : x ≤ 113 / 100
    · simpa using mono_left_bound (k := 1) (a := 1106 / 1000) (b := 113 / 100) (x := x)
        (L := 367 / 10000) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 h1
        (by norm_num) (by norm_num)
    · push Not at h1
      by_cases h2 : x ≤ 122 / 100
      · simpa using mono_left_bound (k := 1) (a := 113 / 100) (b := 122 / 100) (x := x)
          (L := 367 / 10000) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1.le h2
          (by norm_num) (by norm_num)
      · push Not at h2
        by_cases h3 : x ≤ 15 / 10
        · simpa using mono_left_bound (k := 1) (a := 122 / 100) (b := 15 / 10) (x := x)
            (L := 367 / 10000) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2.le h3
            (by norm_num) (by norm_num)
        · push Not at h3
          by_cases h4 : x ≤ 185 / 100
          · simpa using mono_right_bound (k := 1) (a := 15 / 10) (b := 185 / 100) (x := x)
              (L := 367 / 10000) (cosLB := 0)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3.le h4
              (cos_right_nonneg (k := 1) (by norm_num; linarith) (by norm_num; linarith))
              (by norm_num) (by norm_num)
          · push Not at h4
            simpa using mono_right_bound (k := 1) (a := 185 / 100) (b := 1940 / 1000) (x := x)
              (L := 367 / 10000)
              (cosLB := let w1 := 3141593 / 1000000 * ((1 : ℝ) + 1 - 185 / 100)
                1 - w1 ^ 2 / 2 + w1 ^ 4 / 24 - w1 ^ 6 / 720)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4.le hx2
              (by simpa using cos_right_lb (k := 1) (a := 185 / 100) (by norm_num) h4.le (by norm_num; linarith))
              (by norm_num) (by norm_num)
  exact hge.trans (neg_le_abs _)

private lemma g_good_G2 {x : ℝ} (hx1 : 2130 / 1000 ≤ x) (hx2 : x ≤ 2880 / 1000) :
    (1345 / 1000000 : ℝ) ≤ g x ^ 2 := by
  apply g_sq_good_of_abs
  have hge : (367 / 10000 : ℝ) ≤ g x := by
    by_cases h1 : x ≤ 218 / 100
    · simpa using mono_left_bound (k := 2) (a := 2130 / 1000) (b := 218 / 100) (x := x)
        (L := 367 / 10000) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 h1
        (by norm_num) (by norm_num)
    · push Not at h1
      by_cases h2 : x ≤ 230 / 100
      · simpa using mono_left_bound (k := 2) (a := 218 / 100) (b := 230 / 100) (x := x)
          (L := 367 / 10000) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1.le h2
          (by norm_num) (by norm_num)
      · push Not at h2
        by_cases h3 : x ≤ 25 / 10
        · simpa using mono_left_bound (k := 2) (a := 230 / 100) (b := 25 / 10) (x := x)
            (L := 367 / 10000) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2.le h3
            (by norm_num) (by norm_num)
        · push Not at h3
          by_cases h4 : x ≤ 275 / 100
          · simpa using mono_right_bound (k := 2) (a := 25 / 10) (b := 275 / 100) (x := x)
              (L := 367 / 10000) (cosLB := 0)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3.le h4
              (cos_right_nonneg (k := 2) (by norm_num; linarith) (by norm_num; linarith))
              (by norm_num) (by norm_num)
          · push Not at h4
            by_cases h5 : x ≤ 283 / 100
            · simpa using mono_right_bound (k := 2) (a := 275 / 100) (b := 283 / 100) (x := x)
                (L := 367 / 10000)
                (cosLB := let w1 := 3141593 / 1000000 * ((2 : ℝ) + 1 - 275 / 100)
                  1 - w1 ^ 2 / 2 + w1 ^ 4 / 24 - w1 ^ 6 / 720)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4.le h5
                (by simpa using cos_right_lb (k := 2) (a := 275 / 100) (by norm_num) h4.le (by norm_num; linarith))
                (by norm_num) (by norm_num)
            · push Not at h5
              simpa using mono_right_bound (k := 2) (a := 283 / 100) (b := 2880 / 1000) (x := x)
                (L := 367 / 10000)
                (cosLB := let w1 := 3141593 / 1000000 * ((2 : ℝ) + 1 - 283 / 100)
                  1 - w1 ^ 2 / 2 + w1 ^ 4 / 24 - w1 ^ 6 / 720)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5.le hx2
                (by simpa using cos_right_lb (k := 2) (a := 283 / 100) (by norm_num) h5.le (by norm_num; linarith))
                (by norm_num) (by norm_num)
  exact hge.trans (le_abs_self _)

/- ### Part 6: Generic degree-2 polynomial reduction lemmas for one-sided linear bounds -/

private lemma left_pos_lin {k : ℕ} {s0 s1 sm m r x : ℝ}
    (hk : 1 ≤ k) (hs0 : 0 ≤ s0) (hs0x : (k : ℝ) + s0 ≤ x) (hxs1 : x ≤ (k : ℝ) + s1)
    (hs1_small : s1 ≤ 1 / 4) (hsm : 0 ≤ sm) (hm : 0 ≤ m) (hr : (k : ℝ) + s1 ≤ r)
    (hquad : ∀ s : ℝ, s0 ≤ s → s ≤ s1 →
      0 ≤ (1 / 2) * (1 - (3141593 / 1000000 * s) ^ 2 / 2) -
        (827500 / 1000000) * (3141593 / 1000000 * ((k : ℝ) + s)) * (3141593 / 1000000 * s) +
        ((827500 / 1000000) * (3141593 / 1000000) * (k : ℝ) *
          ((3141592 / 1000000) ^ 3 / 6 - (3141593 / 1000000) ^ 5 / 120 * s1 ^ 2) +
          m * (3141593 / 1000000) ^ 2) * (3 * sm ^ 2 * s - 2 * sm ^ 3) -
        (m * (r - (k : ℝ)) * ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
          m * ((r - (k : ℝ)) * 2 * (k : ℝ) * (3141593 / 1000000) ^ 2 -
            ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2)) * s +
          m * ((r - (k : ℝ)) * (3141593 / 1000000) ^ 2 -
            2 * (k : ℝ) * (3141593 / 1000000) ^ 2) * s ^ 2)) :
    m * (r - x) ≤ (-1 : ℝ) ^ (k + 1) * g x := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx3 : 1 / 3 < x := by linarith only [hk1, hs0, hs0x]
  have hsh := g_eq_shift hx3 k
  have hg : (-1 : ℝ) ^ (k + 1) * g x =
      ((1 / 2) * Real.cos (Real.pi * (x - k)) -
        α * (Real.pi * x) * Real.sin (Real.pi * (x - k))) /
      ((Real.pi * x) ^ 2 - 1 / 2) := by
    rw [pow_succ, mul_assoc, neg_one_mul, mul_neg, hsh]; ring
  rw [hg, le_div_iff₀ (den_pos hx3)]
  set s := x - (k : ℝ)
  have hs_lo : s0 ≤ s := by dsimp [s]; linarith only [hs0x]
  have hs_hi : s ≤ s1 := by dsimp [s]; linarith only [hxs1]
  have hs_nn : 0 ≤ s := hs0.trans hs_lo
  have hpi_l := pi_lo
  have hpi_h := pi_hi
  have hal_h := alpha_bounds.2
  set t := Real.pi * s
  have ht_nn : 0 ≤ t := by dsimp [t]; nlinarith only [hpi_l, hs_nn]
  have ht_lo : 3141592 / 1000000 * s ≤ t := by dsimp [t]; nlinarith only [hpi_l, hs_nn]
  have ht_hi : t ≤ 3141593 / 1000000 * s := by dsimp [t]; nlinarith only [hpi_h, hs_nn]
  have hcos : 1 - (3141593 / 1000000 * s) ^ 2 / 2 ≤ Real.cos t := by
    have hsq := pow_le_pow_left₀ ht_nn ht_hi 2
    linarith only [cos_ge_deg2 ht_nn, hsq]
  have hsin_ub : Real.sin t ≤ 3141593 / 1000000 * s -
      ((3141592 / 1000000) ^ 3 / 6 - (3141593 / 1000000) ^ 5 / 120 * s1 ^ 2) * s ^ 3 := by
    have h1 := sin_le_deg5 ht_nn
    have h3 : (3141592 / 1000000 * s) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by linarith only [hs_nn]) ht_lo 3
    have h5 : t ^ 5 ≤ (3141593 / 1000000 * s) ^ 5 := pow_le_pow_left₀ ht_nn ht_hi 5
    have hs53 : s ^ 5 ≤ s1 ^ 2 * s ^ 3 := by
      have : s ^ 5 = s ^ 2 * s ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs_nn hs_hi 2) (pow_nonneg hs_nn 3)
    have h5' : (3141593 / 1000000 * s) ^ 5 ≤ (3141593 / 1000000) ^ 5 * s1 ^ 2 * s ^ 3 := by
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_left hs53 (by positivity : (0 : ℝ) ≤ (3141593 / 1000000) ^ 5)
      linarith only [this]
    have h3' : (3141592 / 1000000) ^ 3 * s ^ 3 ≤ t ^ 3 := by rw [← mul_pow]; exact h3
    linarith only [h1, ht_hi, h3', h5, h5']
  have hK3 : 0 ≤ (3141592 / 1000000 : ℝ) ^ 3 / 6 - (3141593 / 1000000) ^ 5 / 120 * s1 ^ 2 := by
    have hsq : s1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (hs0.trans (hs_lo.trans hs_hi)) hs1_small 2
    have hnum : (3141593 / 1000000 : ℝ) ^ 5 / 120 * (1 / 4) ^ 2 ≤ (3141592 / 1000000) ^ 3 / 6 := by
      norm_num
    nlinarith only [hsq, hnum]
  have hsin_nn : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht_nn (by dsimp [t]; nlinarith only [hpi_l, hs_hi, hs1_small])
  have hx_eq : x = (k : ℝ) + s := by dsimp [s]; ring
  have hpx_ub : Real.pi * x ≤ 3141593 / 1000000 * ((k : ℝ) + s) := by
    rw [hx_eq]; nlinarith only [hpi_h, hk1, hs_nn]
  have hu_ub : α * (Real.pi * x) ≤ (827500 / 1000000) * (3141593 / 1000000 * ((k : ℝ) + s)) :=
    mul_le_mul hal_h hpx_ub (by rw [hx_eq]; nlinarith only [hpi_l, hk1, hs_nn]) (by norm_num)
  set K3 : ℝ := (3141592 / 1000000) ^ 3 / 6 - (3141593 / 1000000) ^ 5 / 120 * s1 ^ 2
  have hsin_prod : α * (Real.pi * x) * Real.sin t ≤
      (827500 / 1000000) * (3141593 / 1000000 * ((k : ℝ) + s)) * (3141593 / 1000000 * s) -
      (827500 / 1000000) * (3141593 / 1000000) * (k : ℝ) * K3 * s ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hu_ub hsin_nn
    have h2 := mul_le_mul_of_nonneg_left hsin_ub
      (show 0 ≤ (827500 / 1000000 : ℝ) * (3141593 / 1000000 * ((k : ℝ) + s)) by linarith only [hk1, hs_nn])
    have hs4 : 0 ≤ (827500 / 1000000 : ℝ) * (3141593 / 1000000) * K3 * (s * s ^ 3) :=
      mul_nonneg (mul_nonneg (by norm_num) hK3) (mul_nonneg hs_nn (pow_nonneg hs_nn 3))
    have hid : (827500 / 1000000) * (3141593 / 1000000 * ((k : ℝ) + s)) *
        (3141593 / 1000000 * s - K3 * s ^ 3) =
        (827500 / 1000000) * (3141593 / 1000000 * ((k : ℝ) + s)) * (3141593 / 1000000 * s) -
        (827500 / 1000000) * (3141593 / 1000000) * (k : ℝ) * K3 * s ^ 3 -
        (827500 / 1000000) * (3141593 / 1000000) * K3 * (s * s ^ 3) := by ring
    linarith only [h1, h2, hs4, hid]
  have hrhs_ub : m * (r - x) * ((Real.pi * x) ^ 2 - 1 / 2) ≤
      m * (r - (k : ℝ) - s) * ((3141593 / 1000000) ^ 2 * ((k : ℝ) + s) ^ 2 - 1 / 2) := by
    have hrx : 0 ≤ m * (r - x) := mul_nonneg hm (by linarith only [hr, hxs1])
    have hsq := pow_le_pow_left₀ (by rw [hx_eq]; nlinarith only [hpi_l, hk1, hs_nn]) hpx_ub 2
    rw [mul_pow] at hsq
    have hden : (Real.pi * x) ^ 2 - 1 / 2 ≤
        (3141593 / 1000000) ^ 2 * ((k : ℝ) + s) ^ 2 - 1 / 2 := by linarith only [hsq]
    have hmul := mul_le_mul_of_nonneg_left hden hrx
    have hrx_eq : r - x = r - (k : ℝ) - s := by dsimp [s]; ring
    exact hmul.trans_eq (by rw [hrx_eq])
  have hcub : 3 * sm ^ 2 * s - 2 * sm ^ 3 ≤ s ^ 3 := by
    have hid : s ^ 3 - (3 * sm ^ 2 * s - 2 * sm ^ 3) = (s - sm) ^ 2 * (s + 2 * sm) := by ring
    have hnn : 0 ≤ (s - sm) ^ 2 * (s + 2 * sm) := mul_nonneg (sq_nonneg _) (by linarith only [hs_nn, hsm])
    linarith only [hid, hnn]
  set C3 : ℝ := (827500 / 1000000) * (3141593 / 1000000) * (k : ℝ) * K3 +
      m * (3141593 / 1000000) ^ 2
  have hC3 : 0 ≤ C3 := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hk1])) hK3)
    (mul_nonneg hm (by norm_num))
  have hC3cub := mul_le_mul_of_nonneg_left hcub hC3
  have hq := hquad s hs_lo hs_hi
  have hexpand :
      m * (r - (k : ℝ) - s) * ((3141593 / 1000000) ^ 2 * ((k : ℝ) + s) ^ 2 - 1 / 2) =
      (m * (r - (k : ℝ)) * ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
        m * ((r - (k : ℝ)) * 2 * (k : ℝ) * (3141593 / 1000000) ^ 2 -
          ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2)) * s +
        m * ((r - (k : ℝ)) * (3141593 / 1000000) ^ 2 -
          2 * (k : ℝ) * (3141593 / 1000000) ^ 2) * s ^ 2) -
      m * (3141593 / 1000000) ^ 2 * s ^ 3 := by ring
  have hC3_expand : C3 * s ^ 3 =
      (827500 / 1000000) * (3141593 / 1000000) * (k : ℝ) * K3 * s ^ 3 +
      m * (3141593 / 1000000) ^ 2 * s ^ 3 := by dsimp [C3]; ring
  have hq' : 0 ≤ (1 / 2) * (1 - (3141593 / 1000000 * s) ^ 2 / 2) -
      (827500 / 1000000) * (3141593 / 1000000 * ((k : ℝ) + s)) * (3141593 / 1000000 * s) +
      C3 * (3 * sm ^ 2 * s - 2 * sm ^ 3) -
      (m * (r - (k : ℝ)) * ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
        m * ((r - (k : ℝ)) * 2 * (k : ℝ) * (3141593 / 1000000) ^ 2 -
          ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2)) * s +
        m * ((r - (k : ℝ)) * (3141593 / 1000000) ^ 2 -
          2 * (k : ℝ) * (3141593 / 1000000) ^ 2) * s ^ 2) := hq
  linarith only [hcos, hsin_prod, hrhs_ub, hC3cub, hexpand, hC3_expand, hq']

private lemma left_neg_lin {k : ℕ} {w0 w1 m r x : ℝ}
    (hk : 2 ≤ k) (hw0 : 0 ≤ w0) (hxlo : (k : ℝ) - w1 ≤ x) (hxhi : x ≤ (k : ℝ) - w0)
    (hw1_small : w1 ≤ 1 / 4) (hm : 0 ≤ m) (hr : (k : ℝ) - w0 ≤ r)
    (hquad : ∀ w : ℝ, w0 ≤ w → w ≤ w1 →
      0 ≤ (1 / 2) * (1 - (3141593 / 1000000 * w) ^ 2 / 2) +
        (827497 / 1000000) * (3141592 / 1000000) ^ 2 * ((k : ℝ) * w - w ^ 2) -
        ((827497 / 1000000) * (3141592 / 1000000) ^ 4 * (k : ℝ) / 6 +
          m * (3141593 / 1000000) ^ 2) * ((w0 + w1) * w ^ 2 - w0 * w1 * w) -
        (m * (r - (k : ℝ)) * ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
          m * (((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) -
            2 * (k : ℝ) * (3141593 / 1000000) ^ 2 * (r - (k : ℝ))) * w +
          m * ((r - (k : ℝ)) * (3141593 / 1000000) ^ 2 -
            2 * (k : ℝ) * (3141593 / 1000000) ^ 2) * w ^ 2)) :
    m * (r - x) ≤ (-1 : ℝ) ^ (k + 1) * g x := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx3 : 1 / 3 < x := by linarith only [hk2, hxlo, hw1_small]
  have hsh := g_eq_shift hx3 k
  have hg : (-1 : ℝ) ^ (k + 1) * g x =
      ((1 / 2) * Real.cos (Real.pi * ((k : ℝ) - x)) +
        α * (Real.pi * x) * Real.sin (Real.pi * ((k : ℝ) - x))) /
      ((Real.pi * x) ^ 2 - 1 / 2) := by
    have h1 : Real.pi * (x - k) = -(Real.pi * ((k : ℝ) - x)) := by ring
    rw [pow_succ, mul_assoc, neg_one_mul, mul_neg, hsh, h1, Real.sin_neg, Real.cos_neg]; ring
  rw [hg, le_div_iff₀ (den_pos hx3)]
  set w := (k : ℝ) - x
  have hw_lo : w0 ≤ w := by dsimp [w]; linarith only [hxhi]
  have hw_hi : w ≤ w1 := by dsimp [w]; linarith only [hxlo]
  have hw_nn : 0 ≤ w := hw0.trans hw_lo
  have hpi_l := pi_lo
  have hpi_h := pi_hi
  have hal_l := alpha_bounds.1
  set t := Real.pi * w
  have ht_nn : 0 ≤ t := by dsimp [t]; nlinarith only [hpi_l, hw_nn]
  have ht_lo : 3141592 / 1000000 * w ≤ t := by dsimp [t]; nlinarith only [hpi_l, hw_nn]
  have ht_hi : t ≤ 3141593 / 1000000 * w := by dsimp [t]; nlinarith only [hpi_h, hw_nn]
  have hcos : 1 - (3141593 / 1000000 * w) ^ 2 / 2 ≤ Real.cos t := by
    have hsq := pow_le_pow_left₀ ht_nn ht_hi 2
    linarith only [cos_ge_deg2 ht_nn, hsq]
  have hsin_lb : 3141592 / 1000000 * w - (3141592 / 1000000 * w) ^ 3 / 6 ≤ Real.sin t := by
    have h1 := sin_ge_deg3 ht_nn
    have ht1 : t ≤ 1 := by dsimp [t]; nlinarith only [hpi_l, hpi_h, hw_nn, hw_hi, hw1_small]
    have h3 : 0 ≤ (t - 3141592 / 1000000 * w) *
        (6 - (t ^ 2 + t * (3141592 / 1000000 * w) + (3141592 / 1000000 * w) ^ 2)) :=
      mul_nonneg (by linarith only [ht_lo]) (by nlinarith only [ht_nn, ht_lo, ht1, hw_nn])
    have hid : 6 * ((t - t ^ 3 / 6) - (3141592 / 1000000 * w - (3141592 / 1000000 * w) ^ 3 / 6)) =
        (t - 3141592 / 1000000 * w) *
        (6 - (t ^ 2 + t * (3141592 / 1000000 * w) + (3141592 / 1000000 * w) ^ 2)) := by ring
    linarith only [h1, h3, hid]
  have hsin_lb_nn : 0 ≤ 3141592 / 1000000 * w - (3141592 / 1000000 * w) ^ 3 / 6 := by
    have hw1 : 3141592 / 1000000 * w ≤ 1 := by linarith only [hw_hi, hw1_small]
    have ha_nn : 0 ≤ 3141592 / 1000000 * w := by linarith only [hw_nn]
    have hsq : (3141592 / 1000000 * w) ^ 2 ≤ 1 := by nlinarith only [ha_nn, hw1]
    have h3 : (3141592 / 1000000 * w) ^ 3 ≤ 3141592 / 1000000 * w := by
      have hm1 := mul_le_mul_of_nonneg_left hsq ha_nn
      linarith only [hm1, show (3141592 / 1000000 * w) * (3141592 / 1000000 * w) ^ 2 =
        (3141592 / 1000000 * w) ^ 3 by ring]
    linarith only [ha_nn, h3]
  have hx_eq : x = (k : ℝ) - w := by dsimp [w]; ring
  have hkw_nn : 0 ≤ (k : ℝ) - w := by linarith only [hk2, hw_hi, hw1_small]
  have hpx_lb : 3141592 / 1000000 * ((k : ℝ) - w) ≤ Real.pi * x := by
    rw [hx_eq]; nlinarith only [hpi_l, hkw_nn]
  have hpx_ub : Real.pi * x ≤ 3141593 / 1000000 * ((k : ℝ) - w) := by
    rw [hx_eq]; nlinarith only [hpi_h, hkw_nn]
  have hu_lb : (827497 / 1000000) * (3141592 / 1000000 * ((k : ℝ) - w)) ≤ α * (Real.pi * x) :=
    mul_le_mul hal_l hpx_lb (by linarith only [hkw_nn]) (by linarith only [hal_l])
  have hsin_prod :
      (827497 / 1000000) * (3141592 / 1000000) ^ 2 * ((k : ℝ) * w - w ^ 2) -
      (827497 / 1000000) * (3141592 / 1000000) ^ 4 * (k : ℝ) / 6 * w ^ 3 ≤
      α * (Real.pi * x) * Real.sin t := by
    have h1 := mul_le_mul hu_lb hsin_lb hsin_lb_nn
      (mul_nonneg (by linarith only [hal_l]) (by linarith only [hpx_lb, hkw_nn]))
    have hw4 : 0 ≤ (827497 / 1000000 : ℝ) * (3141592 / 1000000) ^ 4 / 6 * (w * w ^ 3) :=
      mul_nonneg (by norm_num) (mul_nonneg hw_nn (pow_nonneg hw_nn 3))
    have hid : (827497 / 1000000) * (3141592 / 1000000 * ((k : ℝ) - w)) *
        (3141592 / 1000000 * w - (3141592 / 1000000 * w) ^ 3 / 6) =
        (827497 / 1000000) * (3141592 / 1000000) ^ 2 * ((k : ℝ) * w - w ^ 2) -
        (827497 / 1000000) * (3141592 / 1000000) ^ 4 * (k : ℝ) / 6 * w ^ 3 +
        (827497 / 1000000) * (3141592 / 1000000) ^ 4 / 6 * (w * w ^ 3) := by ring
    linarith only [h1, hw4, hid]
  have hrhs_ub : m * (r - x) * ((Real.pi * x) ^ 2 - 1 / 2) ≤
      m * (r - (k : ℝ) + w) * ((3141593 / 1000000) ^ 2 * ((k : ℝ) - w) ^ 2 - 1 / 2) := by
    have hrx : 0 ≤ m * (r - x) := mul_nonneg hm (by linarith only [hr, hxhi])
    have hsq := pow_le_pow_left₀ (by linarith only [hpx_lb, hkw_nn]) hpx_ub 2
    rw [mul_pow] at hsq
    have hden : (Real.pi * x) ^ 2 - 1 / 2 ≤
        (3141593 / 1000000) ^ 2 * ((k : ℝ) - w) ^ 2 - 1 / 2 := by linarith only [hsq]
    have hmul := mul_le_mul_of_nonneg_left hden hrx
    have hrx_eq : r - x = r - (k : ℝ) + w := by dsimp [w]; ring
    exact hmul.trans_eq (by rw [hrx_eq])
  have hcub : w ^ 3 ≤ (w0 + w1) * w ^ 2 - w0 * w1 * w := by
    have hnn : 0 ≤ w * ((w - w0) * (w1 - w)) :=
      mul_nonneg hw_nn (mul_nonneg (by linarith only [hw_lo]) (by linarith only [hw_hi]))
    have hid : (w0 + w1) * w ^ 2 - w0 * w1 * w - w ^ 3 = w * ((w - w0) * (w1 - w)) := by ring
    linarith only [hnn, hid]
  set C3 : ℝ := (827497 / 1000000) * (3141592 / 1000000) ^ 4 * (k : ℝ) / 6 +
      m * (3141593 / 1000000) ^ 2
  have hC3 : 0 ≤ C3 := add_nonneg
    (by
      have hk0 : 0 ≤ (k : ℝ) := by linarith only [hk2]
      positivity)
    (mul_nonneg hm (by norm_num))
  have hC3cub := mul_le_mul_of_nonneg_left hcub hC3
  have hq := hquad w hw_lo hw_hi
  have hexpand :
      m * (r - (k : ℝ) + w) * ((3141593 / 1000000) ^ 2 * ((k : ℝ) - w) ^ 2 - 1 / 2) =
      (m * (r - (k : ℝ)) * ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
        m * (((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) -
          2 * (k : ℝ) * (3141593 / 1000000) ^ 2 * (r - (k : ℝ))) * w +
        m * ((r - (k : ℝ)) * (3141593 / 1000000) ^ 2 -
          2 * (k : ℝ) * (3141593 / 1000000) ^ 2) * w ^ 2) +
      m * (3141593 / 1000000) ^ 2 * w ^ 3 := by ring
  have hC3_expand : C3 * w ^ 3 =
      (827497 / 1000000) * (3141592 / 1000000) ^ 4 * (k : ℝ) / 6 * w ^ 3 +
      m * (3141593 / 1000000) ^ 2 * w ^ 3 := by dsimp [C3]; ring
  have hq' : 0 ≤ (1 / 2) * (1 - (3141593 / 1000000 * w) ^ 2 / 2) +
      (827497 / 1000000) * (3141592 / 1000000) ^ 2 * ((k : ℝ) * w - w ^ 2) -
      C3 * ((w0 + w1) * w ^ 2 - w0 * w1 * w) -
      (m * (r - (k : ℝ)) * ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
        m * (((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) -
          2 * (k : ℝ) * (3141593 / 1000000) ^ 2 * (r - (k : ℝ))) * w +
        m * ((r - (k : ℝ)) * (3141593 / 1000000) ^ 2 -
          2 * (k : ℝ) * (3141593 / 1000000) ^ 2) * w ^ 2) := hq
  linarith only [hcos, hsin_prod, hrhs_ub, hC3cub, hexpand, hC3_expand, hq']

private lemma right_pos_lin {k : ℕ} {s0 s1 m r x : ℝ}
    (hk : 2 ≤ k) (hs0 : 0 ≤ s0) (hs0x : (k : ℝ) + s0 ≤ x) (hxs1 : x ≤ (k : ℝ) + s1)
    (hs1_small : s1 ≤ 1 / 4) (hm : 0 ≤ m) (hr : r ≤ (k : ℝ) + s0)
    (hquad : ∀ s : ℝ, s0 ≤ s → s ≤ s1 →
      0 ≤ (827497 / 1000000) * (3141592 / 1000000) ^ 2 * ((k : ℝ) * s + s ^ 2) -
        (1 / 2) * (1 - (3141592 / 1000000 * s) ^ 2 / 2) -
        ((827497 / 1000000) * (3141592 / 1000000) ^ 4 * (k : ℝ) / 6 +
          m * (3141593 / 1000000) ^ 2) * ((s0 + s1) * s ^ 2 - s0 * s1 * s) -
        ((827497 / 1000000) * (3141592 / 1000000) ^ 4 / 6 +
          (3141593 / 1000000) ^ 4 / 48) * ((s0 ^ 2 + s1 ^ 2) * s ^ 2 - s0 ^ 2 * s1 ^ 2) -
        (m * ((k : ℝ) - r) * ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
          m * (((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
            2 * (k : ℝ) * (3141593 / 1000000) ^ 2 * ((k : ℝ) - r)) * s +
          m * (((k : ℝ) - r) * (3141593 / 1000000) ^ 2 +
            2 * (k : ℝ) * (3141593 / 1000000) ^ 2) * s ^ 2)) :
    m * (x - r) ≤ (-1 : ℝ) ^ k * g x := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx3 : 1 / 3 < x := by linarith only [hk2, hs0, hs0x]
  rw [g_eq_shift hx3 k, le_div_iff₀ (den_pos hx3)]
  set s := x - (k : ℝ)
  have hs_lo : s0 ≤ s := by dsimp [s]; linarith only [hs0x]
  have hs_hi : s ≤ s1 := by dsimp [s]; linarith only [hxs1]
  have hs_nn : 0 ≤ s := hs0.trans hs_lo
  have hpi_l := pi_lo
  have hpi_h := pi_hi
  have hal_l := alpha_bounds.1
  set t := Real.pi * s
  have ht_nn : 0 ≤ t := by dsimp [t]; nlinarith only [hpi_l, hs_nn]
  have ht_lo : 3141592 / 1000000 * s ≤ t := by dsimp [t]; nlinarith only [hpi_l, hs_nn]
  have ht_hi : t ≤ 3141593 / 1000000 * s := by dsimp [t]; nlinarith only [hpi_h, hs_nn]
  have ht1 : t ≤ 1 := by dsimp [t]; nlinarith only [hpi_l, hpi_h, hs_nn, hs_hi, hs1_small]
  have hsin_lb : 3141592 / 1000000 * s - (3141592 / 1000000 * s) ^ 3 / 6 ≤ Real.sin t := by
    have h1 := sin_ge_deg3 ht_nn
    have h3 : 0 ≤ (t - 3141592 / 1000000 * s) *
        (6 - (t ^ 2 + t * (3141592 / 1000000 * s) + (3141592 / 1000000 * s) ^ 2)) :=
      mul_nonneg (by linarith only [ht_lo]) (by nlinarith only [ht_nn, ht_lo, ht1, hs_nn])
    have hid : 6 * ((t - t ^ 3 / 6) - (3141592 / 1000000 * s - (3141592 / 1000000 * s) ^ 3 / 6)) =
        (t - 3141592 / 1000000 * s) *
        (6 - (t ^ 2 + t * (3141592 / 1000000 * s) + (3141592 / 1000000 * s) ^ 2)) := by ring
    linarith only [h1, h3, hid]
  have hsin_lb_nn : 0 ≤ 3141592 / 1000000 * s - (3141592 / 1000000 * s) ^ 3 / 6 := by
    have hs1' : 3141592 / 1000000 * s ≤ 1 := by linarith only [hs_hi, hs1_small]
    have ha_nn : 0 ≤ 3141592 / 1000000 * s := by linarith only [hs_nn]
    have hsq : (3141592 / 1000000 * s) ^ 2 ≤ 1 := by nlinarith only [ha_nn, hs1']
    have h3 : (3141592 / 1000000 * s) ^ 3 ≤ 3141592 / 1000000 * s := by
      have hm1 := mul_le_mul_of_nonneg_left hsq ha_nn
      linarith only [hm1, show (3141592 / 1000000 * s) * (3141592 / 1000000 * s) ^ 2 =
        (3141592 / 1000000 * s) ^ 3 by ring]
    linarith only [ha_nn, h3]
  have hcos_ub : Real.cos t ≤ 1 - (3141592 / 1000000 * s) ^ 2 / 2 +
      (3141593 / 1000000 * s) ^ 4 / 24 := by
    have h1 := cos_le_deg4 ht_nn
    have h2 : (3141592 / 1000000 * s) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith only [hs_nn]) ht_lo 2
    have h4 : t ^ 4 ≤ (3141593 / 1000000 * s) ^ 4 := pow_le_pow_left₀ ht_nn ht_hi 4
    linarith only [h1, h2, h4]
  have hx_eq : x = (k : ℝ) + s := by dsimp [s]; ring
  have hpx_lb : 3141592 / 1000000 * ((k : ℝ) + s) ≤ Real.pi * x := by
    rw [hx_eq]; nlinarith only [hpi_l, hk2, hs_nn]
  have hpx_ub : Real.pi * x ≤ 3141593 / 1000000 * ((k : ℝ) + s) := by
    rw [hx_eq]; nlinarith only [hpi_h, hk2, hs_nn]
  have hu_lb : (827497 / 1000000) * (3141592 / 1000000 * ((k : ℝ) + s)) ≤ α * (Real.pi * x) :=
    mul_le_mul hal_l hpx_lb (by linarith only [hk2, hs_nn]) (by linarith only [hal_l])
  have hsin_prod := mul_le_mul hu_lb hsin_lb hsin_lb_nn
    (mul_nonneg (by linarith only [hal_l]) (by linarith only [hpx_lb, hk2, hs_nn]))
  have hrhs_ub : m * (x - r) * ((Real.pi * x) ^ 2 - 1 / 2) ≤
      m * ((k : ℝ) - r + s) * ((3141593 / 1000000) ^ 2 * ((k : ℝ) + s) ^ 2 - 1 / 2) := by
    have hrx : 0 ≤ m * (x - r) := mul_nonneg hm (by linarith only [hr, hs0x])
    have hsq := pow_le_pow_left₀ (by linarith only [hpx_lb, hk2, hs_nn]) hpx_ub 2
    rw [mul_pow] at hsq
    have hden : (Real.pi * x) ^ 2 - 1 / 2 ≤
        (3141593 / 1000000) ^ 2 * ((k : ℝ) + s) ^ 2 - 1 / 2 := by linarith only [hsq]
    have hmul := mul_le_mul_of_nonneg_left hden hrx
    have hrx_eq : x - r = (k : ℝ) - r + s := by dsimp [s]; ring
    exact hmul.trans_eq (by rw [hrx_eq])
  have hcub : s ^ 3 ≤ (s0 + s1) * s ^ 2 - s0 * s1 * s := by
    have hnn : 0 ≤ s * ((s - s0) * (s1 - s)) :=
      mul_nonneg hs_nn (mul_nonneg (by linarith only [hs_lo]) (by linarith only [hs_hi]))
    have hid : (s0 + s1) * s ^ 2 - s0 * s1 * s - s ^ 3 = s * ((s - s0) * (s1 - s)) := by ring
    linarith only [hnn, hid]
  have hquart : s ^ 4 ≤ (s0 ^ 2 + s1 ^ 2) * s ^ 2 - s0 ^ 2 * s1 ^ 2 := by
    have hs0sq : s0 ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs0 hs_lo 2
    have hs1sq : s ^ 2 ≤ s1 ^ 2 := pow_le_pow_left₀ hs_nn hs_hi 2
    have hnn : 0 ≤ (s ^ 2 - s0 ^ 2) * (s1 ^ 2 - s ^ 2) :=
      mul_nonneg (by linarith only [hs0sq]) (by linarith only [hs1sq])
    have hid : (s0 ^ 2 + s1 ^ 2) * s ^ 2 - s0 ^ 2 * s1 ^ 2 - s ^ 4 =
        (s ^ 2 - s0 ^ 2) * (s1 ^ 2 - s ^ 2) := by ring
    linarith only [hnn, hid]
  set C3 : ℝ := (827497 / 1000000) * (3141592 / 1000000) ^ 4 * (k : ℝ) / 6 +
      m * (3141593 / 1000000) ^ 2
  set C4 : ℝ := (827497 / 1000000) * (3141592 / 1000000) ^ 4 / 6 +
      (3141593 / 1000000) ^ 4 / 48
  have hC3 : 0 ≤ C3 := add_nonneg
    (by
      have hk0 : 0 ≤ (k : ℝ) := by linarith only [hk2]
      positivity)
    (mul_nonneg hm (by norm_num))
  have hC4 : 0 ≤ C4 := by dsimp [C4]; norm_num
  have hC3cub := mul_le_mul_of_nonneg_left hcub hC3
  have hC4quart := mul_le_mul_of_nonneg_left hquart hC4
  have hq := hquad s hs_lo hs_hi
  have hid1 : (827497 / 1000000) * (3141592 / 1000000 * ((k : ℝ) + s)) *
      (3141592 / 1000000 * s - (3141592 / 1000000 * s) ^ 3 / 6) -
      (1 / 2) * (1 - (3141592 / 1000000 * s) ^ 2 / 2 + (3141593 / 1000000 * s) ^ 4 / 24) -
      m * ((k : ℝ) - r + s) * ((3141593 / 1000000) ^ 2 * ((k : ℝ) + s) ^ 2 - 1 / 2) =
      ((827497 / 1000000) * (3141592 / 1000000) ^ 2 * ((k : ℝ) * s + s ^ 2) -
        (1 / 2) * (1 - (3141592 / 1000000 * s) ^ 2 / 2) -
        (m * ((k : ℝ) - r) * ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
          m * (((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
            2 * (k : ℝ) * (3141593 / 1000000) ^ 2 * ((k : ℝ) - r)) * s +
          m * (((k : ℝ) - r) * (3141593 / 1000000) ^ 2 +
            2 * (k : ℝ) * (3141593 / 1000000) ^ 2) * s ^ 2)) -
      C3 * s ^ 3 - C4 * s ^ 4 := by dsimp [C3, C4]; ring
  have hq' : 0 ≤ (827497 / 1000000) * (3141592 / 1000000) ^ 2 * ((k : ℝ) * s + s ^ 2) -
      (1 / 2) * (1 - (3141592 / 1000000 * s) ^ 2 / 2) -
      C3 * ((s0 + s1) * s ^ 2 - s0 * s1 * s) -
      C4 * ((s0 ^ 2 + s1 ^ 2) * s ^ 2 - s0 ^ 2 * s1 ^ 2) -
      (m * ((k : ℝ) - r) * ((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
        m * (((3141593 / 1000000) ^ 2 * (k : ℝ) ^ 2 - 1 / 2) +
          2 * (k : ℝ) * (3141593 / 1000000) ^ 2 * ((k : ℝ) - r)) * s +
        m * (((k : ℝ) - r) * (3141593 / 1000000) ^ 2 +
          2 * (k : ℝ) * (3141593 / 1000000) ^ 2) * s ^ 2) := hq
  have hcomb1 : ∀ (a b c d e f : ℝ), 0 ≤ a - b - c - d → e ≤ b → f ≤ c → 0 ≤ a - d - e - f := by
    intro a b c d e f h1 h2 h3; linarith only [h1, h2, h3]
  have hstep1 : 0 ≤ (827497 / 1000000) * (3141592 / 1000000 * ((k : ℝ) + s)) *
      (3141592 / 1000000 * s - (3141592 / 1000000 * s) ^ 3 / 6) -
      (1 / 2) * (1 - (3141592 / 1000000 * s) ^ 2 / 2 + (3141593 / 1000000 * s) ^ 4 / 24) -
      m * ((k : ℝ) - r + s) * ((3141593 / 1000000) ^ 2 * ((k : ℝ) + s) ^ 2 - 1 / 2) := by
    rw [hid1]
    exact hcomb1 _ _ _ _ _ _ hq' hC3cub hC4quart
  have hcomb2 : ∀ (p p' c c' r r' : ℝ),
      0 ≤ p - (1 / 2) * c' - r' → p ≤ p' → c ≤ c' → r ≤ r' → r ≤ p' - (1 / 2) * c := by
    intro p p' c c' r r' h1 h2 h3 h4; linarith only [h1, h2, h3, h4]
  exact hcomb2 _ _ _ _ _ _ hstep1 hsin_prod hcos_ub hrhs_ub

/- ### Part 7: The concrete linear lower bounds on `±g x` -/

private lemma lin_L1 {x : ℝ} (h1 : 1015 / 1000 ≤ x) (h2 : x ≤ 1054 / 1000) :
    (89 / 100 : ℝ) * (10572 / 10000 - x) ≤ g x := by
  have h := left_pos_lin (k := 1) (s0 := 15 / 1000) (s1 := 54 / 1000) (sm := 48 / 1000)
    (m := 89 / 100) (r := 10572 / 10000) (x := x)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun s hs0 hs1 => by
      have hsq : 0 ≤ (s - 506 / 10000) ^ 2 := sq_nonneg _
      nlinarith only [hsq])
  norm_num at h ⊢
  exact h

private lemma lin_L2 {x : ℝ} (h1 : 1940 / 1000 ≤ x) (h2 : x ≤ 2020 / 1000) :
    (431 / 1000 : ℝ) * (202965 / 100000 - x) ≤ -g x := by
  by_cases h20 : x ≤ 2
  · have h := left_neg_lin (k := 2) (w0 := 0) (w1 := 60 / 1000)
      (m := 431 / 1000) (r := 202965 / 100000) (x := x)
      (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
      (by norm_num) (by norm_num)
      (fun w hw0 hw1 => by nlinarith only [hw0, sq_nonneg w])
    norm_num at h ⊢
    exact h
  · push Not at h20
    have h := left_pos_lin (k := 2) (s0 := 0) (s1 := 20 / 1000) (sm := 15 / 1000)
      (m := 431 / 1000) (r := 202965 / 100000) (x := x)
      (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (fun s hs0 hs1 => by nlinarith only [hs0, sq_nonneg (s - 15 / 1000)])
    norm_num at h ⊢
    exact h

private lemma lin_R2 {x : ℝ} (h1 : 2053 / 1000 ≤ x) (h2 : x ≤ 2130 / 1000) :
    (385 / 1000 : ℝ) * (x - 2031 / 1000) ≤ g x := by
  have h := right_pos_lin (k := 2) (s0 := 53 / 1000) (s1 := 130 / 1000)
    (m := 385 / 1000) (r := 2031 / 1000) (x := x)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
    (by norm_num) (by norm_num)
    (fun s hs0 hs1 => by
      have hm : 0 ≤ (s - 53 / 1000) * (130 / 1000 - s) :=
        mul_nonneg (by linarith only [hs0]) (by linarith only [hs1])
      nlinarith only [hs0, hs1, hm])
  norm_num at h ⊢
  exact h

private lemma lin_L3 {x : ℝ} (h1 : 2880 / 1000 ≤ x) (h2 : x ≤ 3001 / 1000) :
    (28 / 100 : ℝ) * (30195 / 10000 - x) ≤ g x := by
  by_cases h30 : x ≤ 3
  · have h := left_neg_lin (k := 3) (w0 := 0) (w1 := 120 / 1000)
      (m := 28 / 100) (r := 30195 / 10000) (x := x)
      (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
      (by norm_num) (by norm_num)
      (fun w hw0 hw1 => by nlinarith only [hw0, sq_nonneg w])
    norm_num at h ⊢
    exact h
  · push Not at h30
    have h := left_pos_lin (k := 3) (s0 := 0) (s1 := 1 / 1000) (sm := 5 / 10000)
      (m := 28 / 100) (r := 30195 / 10000) (x := x)
      (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (fun s hs0 hs1 => by nlinarith only [hs0, hs1, sq_nonneg s])
    norm_num at h ⊢
    exact h

private lemma lin_R3 {x : ℝ} (h1 : 30368 / 10000 ≤ x) (h2 : x ≤ 3075 / 1000) :
    (2695 / 10000 : ℝ) * (x - 301996 / 100000) ≤ -g x := by
  have h := right_pos_lin (k := 3) (s0 := 368 / 10000) (s1 := 75 / 1000)
    (m := 2695 / 10000) (r := 301996 / 100000) (x := x)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
    (by norm_num) (by norm_num)
    (fun s hs0 hs1 => by
      have hm : 0 ≤ (s - 368 / 10000) * (75 / 1000 - s) :=
        mul_nonneg (by linarith only [hs0]) (by linarith only [hs1])
      nlinarith only [hs0, hs1, hm])
  norm_num at h ⊢
  exact h

private lemma lin_R3_tail {x : ℝ} (h1 : 3075 / 1000 ≤ x) (h2 : x ≤ 3160 / 1000) :
    (255 / 1000 : ℝ) * (x - 30195 / 10000) ≤ -g x := by
  have h := right_pos_lin (k := 3) (s0 := 75 / 1000) (s1 := 160 / 1000)
    (m := 255 / 1000) (r := 30195 / 10000) (x := x)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
    (by norm_num) (by norm_num)
    (fun s hs0 hs1 => by
      have hm : 0 ≤ (s - 75 / 1000) * (160 / 1000 - s) :=
        mul_nonneg (by linarith only [hs0]) (by linarith only [hs1])
      nlinarith only [hs0, hs1, hm])
  norm_num at h ⊢
  exact h

/- ### Part 8: Exact quadratic minimum helpers and the 4 boxes -/

private lemma quad_min_left {A B m r x C : ℝ} (hB : 0 < B) (hm : m ≠ 0)
    (hC : C ≤ A * r - A ^ 2 / (4 * B * m ^ 2)) :
    C ≤ A * x + B * (m * (r - x)) ^ 2 := by
  have h : 0 ≤ B * (m * (r - x) - A / (2 * B * m)) ^ 2 :=
    mul_nonneg hB.le (sq_nonneg _)
  have hid : A * x + B * (m * (r - x)) ^ 2 - (A * r - A ^ 2 / (4 * B * m ^ 2)) =
      B * (m * (r - x) - A / (2 * B * m)) ^ 2 := by
    field_simp [hB.ne', hm]; ring
  linarith only [hC, h, hid]

private lemma quad_min_right {A B m r x C : ℝ} (hB : 0 < B) (hm : m ≠ 0)
    (hC : C ≤ A * r - A ^ 2 / (4 * B * m ^ 2)) :
    C ≤ A * x + B * (m * (x - r)) ^ 2 := by
  have h := quad_min_left (A := A) (B := B) (m := m) (r := r) (x := x) (C := C) hB hm hC
  have heq : (m * (x - r)) ^ 2 = (m * (r - x)) ^ 2 := by ring
  linarith only [h, heq]

private lemma box_I1_I1 {x y : ℝ}
    (hx1 : 1015 / 1000 ≤ x) (hx2 : x ≤ 1106 / 1000)
    (hy1 : 1015 / 1000 ≤ y) (hy2 : y ≤ 1106 / 1000) :
    (1345 / 1000000 : ℝ) ≤ (x + y) / 3000 + g x ^ 2 + g y ^ 2 + 2 * g (x + y) ^ 2 := by
  have h1 : ∀ z, 1015 / 1000 ≤ z → z ≤ 1106 / 1000 →
      (31777 / 1000000 : ℝ) ≤ (91 / 3000) * z + g z ^ 2 := by
    intro z hz1 hz2
    by_cases hcut : 1054 / 1000 ≤ z
    · nlinarith only [hcut, sq_nonneg (g z)]
    · push Not at hcut
      have hl := lin_L1 hz1 hcut.le
      have hsq : ((89 / 100 : ℝ) * (10572 / 10000 - z)) ^ 2 ≤ g z ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hcut]) hl 2
      have hq := quad_min_left (A := 91 / 3000) (B := 1) (m := 89 / 100)
        (r := 10572 / 10000) (x := z) (C := 31777 / 1000000)
        (by norm_num) (by norm_num) (by norm_num)
      linarith only [hsq, hq]
  have hx := h1 x hx1 hx2
  have hy := h1 y hy1 hy2
  have hs : (-61900 / 1000000 : ℝ) ≤ -(3 / 100) * (x + y) + 2 * g (x + y) ^ 2 := by
    set s := x + y
    by_cases hcut1 : s ≤ 2053 / 1000
    · nlinarith only [hcut1, sq_nonneg (g s)]
    · push Not at hcut1
      by_cases hcut2 : s ≤ 2130 / 1000
      · have hl := lin_R2 hcut1.le hcut2
        have hsq : ((385 / 1000 : ℝ) * (s - 2031 / 1000)) ^ 2 ≤ g s ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hcut1]) hl 2
        have hq := quad_min_right (A := -(3 / 100)) (B := 2) (m := 385 / 1000)
          (r := 2031 / 1000) (x := s) (C := -61900 / 1000000)
          (by norm_num) (by norm_num) (by norm_num)
        linarith only [hsq, hq]
      · push Not at hcut2
        by_cases hcut3 : s ≤ 2160 / 1000
        · have hl : (382 / 10000 : ℝ) ≤ g s := by
            have h := mono_left_bound (k := 2) (a := 2130 / 1000) (b := 2160 / 1000) (x := s)
              (L := 382 / 10000) (by linarith only [hcut2]) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) hcut2.le hcut3 (by norm_num) (by norm_num)
            norm_num at h ⊢; exact h
          have hsq : (382 / 10000 : ℝ) ^ 2 ≤ g s ^ 2 := pow_le_pow_left₀ (by norm_num) hl 2
          linarith only [hcut3, hsq]
        · push Not at hcut3
          have hl : (474 / 10000 : ℝ) ≤ g s := by
            have h := mono_left_bound (k := 2) (a := 2160 / 1000) (b := 2212 / 1000) (x := s)
              (L := 474 / 10000) (by linarith only [hcut3]) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) hcut3.le (by dsimp [s]; linarith only [hx2, hy2])
              (by norm_num) (by norm_num)
            norm_num at h ⊢; exact h
          have hsq : (474 / 10000 : ℝ) ^ 2 ≤ g s ^ 2 := pow_le_pow_left₀ (by norm_num) hl 2
          linarith only [hx2, hy2, hsq]
  linarith only [hx, hy, hs]

private lemma box_I1_I2 {x y : ℝ}
    (hx1 : 1015 / 1000 ≤ x) (hx2 : x ≤ 1106 / 1000)
    (hy1 : 1940 / 1000 ≤ y) (hy2 : y ≤ 2130 / 1000) :
    (1345 / 1000000 : ℝ) ≤ (x + y) / 3000 + g x ^ 2 + g y ^ 2 + 2 * g (x + y) ^ 2 := by
  have hx : (108906 / 10000000 : ℝ) ≤ (31 / 3000) * x + g x ^ 2 := by
    by_cases hcut : 1054 / 1000 ≤ x
    · nlinarith only [hcut, sq_nonneg (g x)]
    · push Not at hcut
      have hl := lin_L1 hx1 hcut.le
      have hsq : ((89 / 100 : ℝ) * (10572 / 10000 - x)) ^ 2 ≤ g x ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hcut]) hl 2
      have hq := quad_min_left (A := 31 / 3000) (B := 1) (m := 89 / 100)
        (r := 10572 / 10000) (x := x) (C := 108906 / 10000000)
        (by norm_num) (by norm_num) (by norm_num)
      linarith only [hsq, hq]
  have hy : (208292 / 10000000 : ℝ) ≤ (31 / 3000) * y + g y ^ 2 := by
    by_cases hcut : 2020 / 1000 ≤ y
    · nlinarith only [hcut, sq_nonneg (g y)]
    · push Not at hcut
      have hl := lin_L2 hy1 hcut.le
      have hsq : ((431 / 1000 : ℝ) * (202965 / 100000 - y)) ^ 2 ≤ (-g y) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hcut]) hl 2
      have hsq' : ((431 / 1000 : ℝ) * (202965 / 100000 - y)) ^ 2 ≤ g y ^ 2 := by
        simpa [neg_sq] using hsq
      have hq := quad_min_left (A := 31 / 3000) (B := 1) (m := 431 / 1000)
        (r := 202965 / 100000) (x := y) (C := 208292 / 10000000)
        (by norm_num) (by norm_num) (by norm_num)
      linarith only [hsq', hq]
  have hs : (-303720 / 10000000 : ℝ) ≤ -(1 / 100) * (x + y) + 2 * g (x + y) ^ 2 := by
    set s := x + y
    by_cases hcut1 : s ≤ 30368 / 10000
    · nlinarith only [hcut1, sq_nonneg (g s)]
    · push Not at hcut1
      by_cases hcut2 : s ≤ 3075 / 1000
      · have hl := lin_R3 hcut1.le hcut2
        have hsq : ((2695 / 10000 : ℝ) * (s - 301996 / 100000)) ^ 2 ≤ g s ^ 2 := by
          simpa [neg_sq] using pow_le_pow_left₀ (by linarith only [hcut1]) hl 2
        have hq := quad_min_right (A := -(1 / 100)) (B := 2) (m := 2695 / 10000)
          (r := 301996 / 100000) (x := s) (C := -303720 / 10000000)
          (by norm_num) (by norm_num) (by norm_num)
        linarith only [hsq, hq]
      · push Not at hcut2
        by_cases hcut3 : s ≤ 3160 / 1000
        · have hl := lin_R3_tail hcut2.le hcut3
          have hsq : ((255 / 1000 : ℝ) * (s - 30195 / 10000)) ^ 2 ≤ g s ^ 2 := by
            simpa [neg_sq] using pow_le_pow_left₀ (by linarith only [hcut2]) hl 2
          nlinarith only [hcut2, hsq, sq_nonneg (s - 3075 / 1000)]
        · push Not at hcut3
          have hl : (342 / 10000 : ℝ) ≤ -g s := by
            have h := mono_left_bound (k := 3) (a := 3160 / 1000) (b := 3236 / 1000) (x := s)
              (L := 342 / 10000) (by linarith only [hcut3]) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) hcut3.le (by dsimp [s]; linarith only [hx2, hy2])
              (by norm_num) (by norm_num)
            norm_num at h ⊢; exact h
          have hsq : (342 / 10000 : ℝ) ^ 2 ≤ g s ^ 2 := by
            simpa [neg_sq] using pow_le_pow_left₀ (by norm_num) hl 2
          linarith only [hx2, hy2, hsq]
  linarith only [hx, hy, hs]

private lemma box_I1_I3 {x y : ℝ}
    (hx1 : 1015 / 1000 ≤ x) (_hx2 : x ≤ 1106 / 1000)
    (hy1 : 2880 / 1000 ≤ y) (_hy2 : y ≤ 3020 / 1000)
    (hsum : x + y < 4035 / 1000) :
    (1345 / 1000000 : ℝ) ≤ (x + y) / 3000 + g x ^ 2 + g y ^ 2 + 2 * g (x + y) ^ 2 := by
  have hx : (66750 / 10000000 : ℝ) ≤ (19 / 3000) * x + g x ^ 2 := by
    by_cases hcut : 1054 / 1000 ≤ x
    · nlinarith only [hcut, sq_nonneg (g x)]
    · push Not at hcut
      have hl := lin_L1 hx1 hcut.le
      have hsq : ((89 / 100 : ℝ) * (10572 / 10000 - x)) ^ 2 ≤ g x ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hcut]) hl 2
      have hq := quad_min_left (A := 19 / 3000) (B := 1) (m := 89 / 100)
        (r := 10572 / 10000) (x := x) (C := 66750 / 10000000)
        (by norm_num) (by norm_num) (by norm_num)
      linarith only [hsq, hq]
  have hy : (189950 / 10000000 : ℝ) ≤ (19 / 3000) * y + g y ^ 2 := by
    by_cases hcut : 3001 / 1000 ≤ y
    · nlinarith only [hcut, sq_nonneg (g y)]
    · push Not at hcut
      have hl := lin_L3 hy1 hcut.le
      have hsq : ((28 / 100 : ℝ) * (30195 / 10000 - y)) ^ 2 ≤ g y ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hcut]) hl 2
      have hq := quad_min_left (A := 19 / 3000) (B := 1) (m := 28 / 100)
        (r := 30195 / 10000) (x := y) (C := 189950 / 10000000)
        (by norm_num) (by norm_num) (by norm_num)
      linarith only [hsq, hq]
  have hs : (-242100 / 10000000 : ℝ) ≤ -(6 / 1000) * (x + y) + 2 * g (x + y) ^ 2 := by
    nlinarith only [hsum, sq_nonneg (g (x + y))]
  linarith only [hx, hy, hs]

private lemma box_I2_I2 {x y : ℝ}
    (hx1 : 1940 / 1000 ≤ x) (hx2 : x ≤ 2130 / 1000)
    (hy1 : 1940 / 1000 ≤ y) (hy2 : y ≤ 2130 / 1000)
    (hsum : x + y < 4035 / 1000) :
    (1345 / 1000000 : ℝ) ≤ (x + y) / 3000 + g x ^ 2 + g y ^ 2 + 2 * g (x + y) ^ 2 := by
  have h1 : ∀ z, 1940 / 1000 ≤ z → z ≤ 2130 / 1000 →
      (87530 / 10000000 : ℝ) ≤ (13 / 3000) * z + g z ^ 2 := by
    intro z hz1 hz2
    by_cases hcut : 2020 / 1000 ≤ z
    · nlinarith only [hcut, sq_nonneg (g z)]
    · push Not at hcut
      have hl := lin_L2 hz1 hcut.le
      have hsq : ((431 / 1000 : ℝ) * (202965 / 100000 - z)) ^ 2 ≤ g z ^ 2 := by
        simpa [neg_sq] using pow_le_pow_left₀ (by linarith only [hcut]) hl 2
      have hq := quad_min_left (A := 13 / 3000) (B := 1) (m := 431 / 1000)
        (r := 202965 / 100000) (x := z) (C := 87530 / 10000000)
        (by norm_num) (by norm_num) (by norm_num)
      linarith only [hsq, hq]
  have hx := h1 x hx1 hx2
  have hy := h1 y hy1 hy2
  have hs : (-161400 / 10000000 : ℝ) ≤ -(4 / 1000) * (x + y) + 2 * g (x + y) ^ 2 := by
    nlinarith only [hsum, sq_nonneg (g (x + y))]
  linarith only [hx, hy, hs]

private lemma main_proof : OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hxy hsum
  change (1345 / 1000000 : ℝ) ≤ (x + y) / 3000 + g x ^ 2 + g y ^ 2 + 2 * g (x + y) ^ 2
  have hnonneg : 0 ≤ (x + y) / 3000 := by linarith only [hx, hxy]
  by_cases hx0 : x ≤ 1015 / 1000
  · linarith only [hnonneg, g_good_G0 hx hx0, sq_nonneg (g y), sq_nonneg (g (x + y))]
  push Not at hx0
  by_cases hx1 : x ≤ 1106 / 1000
  · by_cases hy1 : y ≤ 1106 / 1000
    · exact box_I1_I1 hx0.le hx1 (by linarith only [hx0, hxy]) hy1
    push Not at hy1
    by_cases hyG1 : y ≤ 1940 / 1000
    · linarith only [hnonneg, g_good_G1 hy1.le hyG1, sq_nonneg (g x), sq_nonneg (g (x + y))]
    push Not at hyG1
    by_cases hy2 : y ≤ 2130 / 1000
    · exact box_I1_I2 hx0.le hx1 hyG1.le hy2
    push Not at hy2
    by_cases hyG2 : y ≤ 2880 / 1000
    · linarith only [hnonneg, g_good_G2 hy2.le hyG2, sq_nonneg (g x), sq_nonneg (g (x + y))]
    push Not at hyG2
    exact box_I1_I3 hx0.le hx1 hyG2.le (by linarith only [hx0, hsum]) hsum
  push Not at hx1
  by_cases hxG1 : x ≤ 1940 / 1000
  · linarith only [hnonneg, g_good_G1 hx1.le hxG1, sq_nonneg (g y), sq_nonneg (g (x + y))]
  push Not at hxG1
  exact box_I2_I2 hxG1.le (by linarith only [hxy, hsum]) (by linarith only [hxG1, hxy])
    (by linarith only [hxG1, hsum]) hsum

end OMA.P_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1_H2

theorem solution : OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1.H2 :=
  OMA.P_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1_H2.main_proof
end Sol_1
theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1.H1 :=
  OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H1_R1.main Sol_0.solution Sol_1.solution
