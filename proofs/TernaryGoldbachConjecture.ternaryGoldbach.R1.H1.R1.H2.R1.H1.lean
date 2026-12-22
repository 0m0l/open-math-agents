import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1
import Mathlib

/-!
# Helfgott's Smoothing Kernel Pointwise Bound for the Ternary Goldbach Problem

Proves `OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1.H1`:
for every `t > 0`,
`|(∫ r in (0:ℝ)..2, r * (2 - r)^3 * exp (r - 1/2) * (200 / π * sinc (200 * log (t / r)))) * t * exp (-t^2 / 2)| ≤ 27 / 25`.

The proof combines two self-contained layers:
1. `HelfgottProfile`: Changes variables `r = exp u` to rewrite the integral as the sinc convolution
   of the `C²` profile `G(u) = e^{2u} (2 - e^u)^3 e^{e^u - 1/2} 1_{u ≤ log 2}`, proves `G, G', G'' ∈ L¹`,
   `G, G' → 0` at `±∞`, `∫ ‖G''‖ ≤ 30`, `|G(log t) * t e^{-t^2/2}| ≤ 1`, and `0 ≤ t e^{-t^2/2} ≤ 1`.
2. `FourierSinc`: Applies Fourier inversion, Fubini's theorem, and two integrations by parts to prove
   `|∫ G(u) (200 / π) sinc(200(x - u)) du - G(x)| ≤ (∫ ‖G''‖) / (200 π) ≤ 30 / (200 π) < 2 / 25`,
   yielding the pointwise bound `1 + 2 / 25 = 27 / 25`.
-/

/-
# Helfgott's Smoothing Kernel Profile in Log-Coordinates

Defines the globally `C²` profile
  `G(u) = e^{2u} (2 - e^u)^3 exp(e^u - 1/2)` for `u ≤ log 2`, `0` for `u > log 2`,
proves `G`, `G'`, `G''` are globally differentiable and integrable on `ℝ` with
`∫ u, ‖G'' u‖ ≤ 30`, proves the pointwise Gaussian-weighted main-term bound `≤ 1`,
and establishes the change-of-variables identity `r = e^u`.
-/

namespace HelfgottProfile

open Real Set MeasureTheory Filter
open scoped Topology

/-- The Helfgott profile in log-coordinates `u = log r`. -/
noncomputable def G (u : ℝ) : ℝ :=
  if u ≤ Real.log 2 then
    Real.exp (2 * u) * (2 - Real.exp u) ^ 3 * Real.exp (Real.exp u - 1 / 2)
  else 0

/-- First derivative of `G`. -/
noncomputable def G' (u : ℝ) : ℝ :=
  if u ≤ Real.log 2 then
    Real.exp (2 * u) * (2 - Real.exp u) ^ 2 * (4 - 3 * Real.exp u - Real.exp u ^ 2) *
      Real.exp (Real.exp u - 1 / 2)
  else 0

/-- Second derivative of `G`. -/
noncomputable def G'' (u : ℝ) : ℝ :=
  if u ≤ Real.log 2 then
    Real.exp (2 * u) * (2 - Real.exp u) *
      (16 - 26 * Real.exp u - 3 * Real.exp u ^ 2 + 7 * Real.exp u ^ 3 + Real.exp u ^ 4) *
      Real.exp (Real.exp u - 1 / 2)
  else 0

private noncomputable def G_raw (u : ℝ) : ℝ :=
  Real.exp (2 * u) * (2 - Real.exp u) ^ 3 * Real.exp (Real.exp u - 1 / 2)

private noncomputable def G'_raw (u : ℝ) : ℝ :=
  Real.exp (2 * u) * (2 - Real.exp u) ^ 2 * (4 - 3 * Real.exp u - Real.exp u ^ 2) *
    Real.exp (Real.exp u - 1 / 2)

private noncomputable def G''_raw (u : ℝ) : ℝ :=
  Real.exp (2 * u) * (2 - Real.exp u) *
    (16 - 26 * Real.exp u - 3 * Real.exp u ^ 2 + 7 * Real.exp u ^ 3 + Real.exp u ^ 4) *
    Real.exp (Real.exp u - 1 / 2)

private lemma hasDerivAt_G_raw (u : ℝ) : HasDerivAt G_raw (G'_raw u) u := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * u) * (2 * 1)) u :=
    ((hasDerivAt_id u).const_mul (2 : ℝ)).exp
  have hsub : HasDerivAt (fun x : ℝ => 2 - Real.exp x) (0 - Real.exp u) u :=
    (hasDerivAt_const u (2 : ℝ)).sub (Real.hasDerivAt_exp u)
  have h2 : HasDerivAt (fun x : ℝ => (2 - Real.exp x) ^ 3)
      ((3 : ℕ) * (2 - Real.exp u) ^ 2 * (0 - Real.exp u)) u :=
    hsub.pow 3
  have h3 : HasDerivAt (fun x : ℝ => Real.exp (Real.exp x - 1 / 2))
      (Real.exp (Real.exp u - 1 / 2) * Real.exp u) u :=
    ((Real.hasDerivAt_exp u).sub_const (1 / 2 : ℝ)).exp
  have hprod := (h1.mul h2).mul h3
  refine hprod.congr_deriv ?_
  unfold G'_raw
  simp only [Pi.mul_apply]
  push_cast
  ring

private lemma hasDerivAt_G'_raw (u : ℝ) : HasDerivAt G'_raw (G''_raw u) u := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * u) * (2 * 1)) u :=
    ((hasDerivAt_id u).const_mul (2 : ℝ)).exp
  have hsub : HasDerivAt (fun x : ℝ => 2 - Real.exp x) (0 - Real.exp u) u :=
    (hasDerivAt_const u (2 : ℝ)).sub (Real.hasDerivAt_exp u)
  have h2 : HasDerivAt (fun x : ℝ => (2 - Real.exp x) ^ 2)
      ((2 : ℕ) * (2 - Real.exp u) ^ 1 * (0 - Real.exp u)) u :=
    hsub.pow 2
  have h3a : HasDerivAt (fun x : ℝ => 4 - 3 * Real.exp x) (0 - 3 * Real.exp u) u :=
    (hasDerivAt_const u (4 : ℝ)).sub ((Real.hasDerivAt_exp u).const_mul 3)
  have h3b : HasDerivAt (fun x : ℝ => Real.exp x ^ 2)
      ((2 : ℕ) * Real.exp u ^ 1 * Real.exp u) u :=
    (Real.hasDerivAt_exp u).pow 2
  have h3 := h3a.sub h3b
  have h4 : HasDerivAt (fun x : ℝ => Real.exp (Real.exp x - 1 / 2))
      (Real.exp (Real.exp u - 1 / 2) * Real.exp u) u :=
    ((Real.hasDerivAt_exp u).sub_const (1 / 2 : ℝ)).exp
  have hprod := ((h1.mul h2).mul h3).mul h4
  refine hprod.congr_deriv ?_
  unfold G''_raw
  simp only [Pi.mul_apply, Pi.sub_apply]
  push_cast
  ring

/-- Helper for pasting a `C¹` function on `(-∞, c]` with `0` on `(c, ∞)` when `f c = 0` and `f' c = 0`. -/
private lemma hasDerivAt_ite_le {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u) (hfc : f c = 0) (hf'c : f' c = 0) (u : ℝ) :
    HasDerivAt (fun x => if x ≤ c then f x else 0) (if u ≤ c then f' u else 0) u := by
  rcases lt_trichotomy u c with hlt | rfl | hgt
  · rw [if_pos hlt.le]
    refine (hf u).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt] with x hx
    exact if_pos hx.le
  · rw [if_pos le_rfl, hf'c]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hleft : Tendsto (fun t : ℝ => t⁻¹ • ((if u + t ≤ u then f (u + t) else 0) -
        (if u ≤ u then f u else 0))) (𝓝[<] 0) (𝓝 0) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp (hf u)).mono_left
        (nhdsWithin_mono 0 fun t (ht : t < 0) => ne_of_lt ht)
      rw [hf'c] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [if_pos (by linarith), if_pos le_rfl]
    have hright : Tendsto (fun t : ℝ => t⁻¹ • ((if u + t ≤ u then f (u + t) else 0) -
        (if u ≤ u then f u else 0))) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [if_neg (by linarith), if_pos le_rfl, hfc, sub_self, smul_zero]
    rw [← nhdsLT_sup_nhdsGT]
    exact hleft.sup hright
  · rw [if_neg (not_le.mpr hgt)]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with x hx
    exact if_neg (not_le.mpr hx)

theorem hasDerivAt_G (u : ℝ) : HasDerivAt G (G' u) u := by
  refine hasDerivAt_ite_le hasDerivAt_G_raw ?_ ?_ u
  · simp [G_raw, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  · simp [G'_raw, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem hasDerivAt_G' (u : ℝ) : HasDerivAt G' (G'' u) u := by
  refine hasDerivAt_ite_le hasDerivAt_G'_raw ?_ ?_ u
  · simp [G'_raw, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  · simp [G''_raw, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Key polynomial bound: for `r ∈ [0, 2]`, `|r * (2 - r) * (16 - 26r - 3r^2 + 7r^3 + r^4)| ≤ 7`. -/
private lemma abs_G''_poly_le {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    |r * (2 - r) * (16 - 26 * r - 3 * r ^ 2 + 7 * r ^ 3 + r ^ 4)| ≤ 7 := by
  set u := r - 1
  have hu1 : -1 ≤ u := by linarith
  have hu2 : u ≤ 1 := by linarith
  have heq : r * (2 - r) * (16 - 26 * r - 3 * r ^ 2 + 7 * r ^ 3 + r ^ 4) =
      (1 - u ^ 2) * (-5 - 7 * u + 24 * u ^ 2 + 11 * u ^ 3 + u ^ 4) := by
    simp only [u]; ring
  rw [heq, abs_le]
  have h1u2_nn : 0 ≤ 1 - u ^ 2 := by nlinarith
  have h1u2_le : 1 - u ^ 2 ≤ 1 := by nlinarith
  have hu2_prod : u ^ 2 * (1 - u ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * u ^ 2 - 1)]
  rcases le_or_gt u 0 with hneg | hpos
  · set v := -u
    have hv0 : 0 ≤ v := by linarith
    have hv1 : v ≤ 1 := by linarith
    have hrew : -5 - 7 * u + 24 * u ^ 2 + 11 * u ^ 3 + u ^ 4 =
        -5 + 7 * v + 24 * v ^ 2 - 11 * v ^ 3 + v ^ 4 := by simp only [v]; ring
    rw [hrew]
    constructor
    · have hlo : -5 ≤ -5 + 7 * v + 24 * v ^ 2 - 11 * v ^ 3 + v ^ 4 := by
        have : 7 * v + 24 * v ^ 2 - 11 * v ^ 3 + v ^ 4 =
            7 * v + 13 * v ^ 2 + 11 * v ^ 2 * (1 - v) + v ^ 4 := by ring
        nlinarith [sq_nonneg v, mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv1)]
      nlinarith
    · have hhi : -5 + 7 * v + 24 * v ^ 2 - 11 * v ^ 3 + v ^ 4 ≤ 24 * v ^ 2 := by
        have hterm : 0 ≤ (v - 1 / 2) ^ 2 * (v + 1) := mul_nonneg (sq_nonneg _) (by linarith)
        have hcubic : 0 ≤ 5 - 7 * v + 10 * v ^ 3 := by
          have : 5 - 7 * v + 10 * v ^ 3 = 10 * ((v - 1 / 2) ^ 2 * (v + 1)) + 1 / 2 * v + 5 / 2 := by ring
          linarith
        have hv34 : v ^ 4 ≤ v ^ 3 := by
          have : 0 ≤ v ^ 3 * (1 - v) := mul_nonneg (pow_nonneg hv0 3) (by linarith)
          linarith
        linarith
      have hvv : 1 - u ^ 2 = 1 - v ^ 2 := by simp only [v]; ring
      have hv2_prod : v ^ 2 * (1 - v ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * v ^ 2 - 1)]
      nlinarith
  · constructor
    · have hlo : -7 ≤ -5 - 7 * u + 24 * u ^ 2 + 11 * u ^ 3 + u ^ 4 := by
        have : 2 - 7 * u + 24 * u ^ 2 + 11 * u ^ 3 + u ^ 4 =
            24 * (u - 7 / 48) ^ 2 + 143 / 96 + 11 * u ^ 3 + u ^ 4 := by ring
        nlinarith [sq_nonneg (u - 7 / 48), pow_nonneg hpos.le 3, pow_nonneg hpos.le 4]
      nlinarith
    · have hhi : -5 - 7 * u + 24 * u ^ 2 + 11 * u ^ 3 + u ^ 4 ≤ 28 * u ^ 2 := by
        have hu3 : u ^ 3 ≤ 1 := by nlinarith [sq_nonneg u]
        have hu4 : u ^ 4 ≤ u := by nlinarith [sq_nonneg u]
        have : 28 * u ^ 2 - (-5 - 7 * u + 24 * u ^ 2 + 11 * u ^ 3 + u ^ 4) =
            5 * (1 - u ^ 3) + 6 * u * (1 - u ^ 2) + (u - u ^ 4) + 4 * u ^ 2 := by ring
        nlinarith [sq_nonneg u]
      nlinarith

private lemma exp_three_halves_le : Real.exp (3 / 2) ≤ 4.5 := by
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp (3 / 2) ^ 2 < 4.5 ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h3 : (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) * (1 : ℝ) := by norm_num
    rw [h3, Real.exp_nat_mul]
    have : Real.exp 1 ^ 3 < 2.72 ^ 3 := by gcongr
    nlinarith
  nlinarith [Real.exp_pos (3 / 2)]

private lemma exp_neg_half_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hsq : (1 / 2 : ℝ) ^ 2 < Real.exp (-(1 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h1 : (2 : ℕ) * (-(1 / 2) : ℝ) = -1 := by norm_num
    rw [h1, Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 1)]
    nlinarith
  nlinarith [Real.exp_pos (-(1 / 2))]

private lemma exp_half_bound : Real.exp (3 / 2) - Real.exp (-(1 / 2)) ≤ 4 := by
  linarith [exp_three_halves_le, exp_neg_half_ge]

private lemma exp_shift_le_five {u : ℝ} (hu : u ≤ Real.log 2) :
    Real.exp (Real.exp u - 1 / 2) ≤ 5 := by
  have hr2 : Real.exp u ≤ 2 := by
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hu
  have h1 : Real.exp (Real.exp u - 1 / 2) ≤ Real.exp (3 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith [exp_three_halves_le]

private lemma integrable_exp_Iic (c : ℝ) :
    Integrable (fun u : ℝ => if u ≤ c then Real.exp u else 0) volume := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(1 : ℝ) * u)) (Ioi (-c)) volume :=
    exp_neg_integrableOn_Ioi (-c) (by norm_num : (0 : ℝ) < 1)
  rw [← integrable_indicator_iff measurableSet_Ioi] at h1
  have h2 := h1.comp_neg
  have hae : (fun u : ℝ => Set.indicator (Ioi (-c)) (fun x : ℝ => Real.exp (-(1 : ℝ) * x)) (-u)) =ᵐ[volume]
      (fun u : ℝ => if u ≤ c then Real.exp u else 0) := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ c := by
      rw [ae_iff]
      simp [measure_singleton c]
    filter_upwards [hne] with u hu
    by_cases hle : u ≤ c
    · have hlt : -c < -u := by
        have : u < c := lt_of_le_of_ne hle hu
        linarith
      simp [Set.indicator, hlt, hle]
    · have hge : ¬(-c < -u) := by linarith
      simp [Set.indicator, hge, hle]
  exact h2.congr hae

private lemma integrable_of_bound_exp_Iic {f : ℝ → ℝ} (hf_cont : Continuous f) (C : ℝ)
    (hbound : ∀ u, ‖f u‖ ≤ if u ≤ Real.log 2 then C * Real.exp u else 0) :
    Integrable f volume := by
  refine ((integrable_exp_Iic (Real.log 2)).const_mul C).mono' hf_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : u ≤ Real.log 2
  · simpa [hu] using hbound u
  · simpa [hu] using hbound u

private lemma norm_G_le {u : ℝ} (hu : u ≤ Real.log 2) : ‖G u‖ ≤ 100 * Real.exp u := by
  simp only [G, if_pos hu, Real.norm_eq_abs]
  have hr0 : 0 ≤ Real.exp u := (Real.exp_pos u).le
  have hr2 : Real.exp u ≤ 2 := by
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hu
  have hexp_le : Real.exp (Real.exp u - 1 / 2) ≤ 5 := exp_shift_le_five hu
  have he2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
  rw [he2, abs_of_nonneg (by positivity)]
  have hpow : (2 - Real.exp u) ^ 3 ≤ 8 := by nlinarith [sq_nonneg (2 - Real.exp u)]
  have h1 : Real.exp u * (2 - Real.exp u) ^ 3 ≤ 16 := by nlinarith
  have h2 : Real.exp u * (2 - Real.exp u) ^ 3 * Real.exp (Real.exp u - 1 / 2) ≤ 100 := by
    nlinarith [Real.exp_pos (Real.exp u - 1 / 2)]
  calc Real.exp u * Real.exp u * (2 - Real.exp u) ^ 3 * Real.exp (Real.exp u - 1 / 2)
      = Real.exp u * (Real.exp u * (2 - Real.exp u) ^ 3 * Real.exp (Real.exp u - 1 / 2)) := by ring
    _ ≤ Real.exp u * 100 := mul_le_mul_of_nonneg_left h2 hr0
    _ = 100 * Real.exp u := by ring

private lemma norm_G'_le {u : ℝ} (hu : u ≤ Real.log 2) : ‖G' u‖ ≤ 400 * Real.exp u := by
  simp only [G', if_pos hu, Real.norm_eq_abs]
  have hr0 : 0 ≤ Real.exp u := (Real.exp_pos u).le
  have hr2 : Real.exp u ≤ 2 := by
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hu
  have hexp_le : Real.exp (Real.exp u - 1 / 2) ≤ 5 := exp_shift_le_five hu
  have he2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
  rw [he2, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (mul_nonneg hr0 hr0),
    abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Real.exp_pos _).le]
  have hpoly : |4 - 3 * Real.exp u - Real.exp u ^ 2| ≤ 10 := by
    rw [abs_le]; constructor <;> nlinarith
  have hsq : (2 - Real.exp u) ^ 2 ≤ 4 := by nlinarith
  have h1 : Real.exp u * (2 - Real.exp u) ^ 2 ≤ 8 := by nlinarith
  have h2 : Real.exp u * (2 - Real.exp u) ^ 2 * |4 - 3 * Real.exp u - Real.exp u ^ 2| ≤ 80 := by
    nlinarith [abs_nonneg (4 - 3 * Real.exp u - Real.exp u ^ 2)]
  have h3 : Real.exp u * (2 - Real.exp u) ^ 2 * |4 - 3 * Real.exp u - Real.exp u ^ 2| *
      Real.exp (Real.exp u - 1 / 2) ≤ 400 := by
    nlinarith [Real.exp_pos (Real.exp u - 1 / 2)]
  calc Real.exp u * Real.exp u * (2 - Real.exp u) ^ 2 *
        |4 - 3 * Real.exp u - Real.exp u ^ 2| * Real.exp (Real.exp u - 1 / 2)
      = Real.exp u * (Real.exp u * (2 - Real.exp u) ^ 2 *
          |4 - 3 * Real.exp u - Real.exp u ^ 2| * Real.exp (Real.exp u - 1 / 2)) := by ring
    _ ≤ Real.exp u * 400 := mul_le_mul_of_nonneg_left h3 hr0
    _ = 400 * Real.exp u := by ring

private lemma norm_G''_le_maj {u : ℝ} (hu : u ≤ Real.log 2) :
    ‖G'' u‖ ≤ 7 * Real.exp u * Real.exp (Real.exp u - 1 / 2) := by
  simp only [G'', if_pos hu, Real.norm_eq_abs]
  have hr0 : 0 ≤ Real.exp u := (Real.exp_pos u).le
  have hr2 : Real.exp u ≤ 2 := by
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hu
  have he2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
  have hsplit : Real.exp (2 * u) * (2 - Real.exp u) *
      (16 - 26 * Real.exp u - 3 * Real.exp u ^ 2 + 7 * Real.exp u ^ 3 + Real.exp u ^ 4) *
      Real.exp (Real.exp u - 1 / 2) =
      (Real.exp u * Real.exp (Real.exp u - 1 / 2)) *
        (Real.exp u * (2 - Real.exp u) *
          (16 - 26 * Real.exp u - 3 * Real.exp u ^ 2 + 7 * Real.exp u ^ 3 + Real.exp u ^ 4)) := by
    rw [he2]; ring
  rw [hsplit, abs_mul, abs_of_nonneg (mul_nonneg hr0 (Real.exp_pos _).le)]
  have hbd := abs_G''_poly_le hr0 hr2
  calc (Real.exp u * Real.exp (Real.exp u - 1 / 2)) *
        |Real.exp u * (2 - Real.exp u) *
          (16 - 26 * Real.exp u - 3 * Real.exp u ^ 2 + 7 * Real.exp u ^ 3 + Real.exp u ^ 4)|
      ≤ (Real.exp u * Real.exp (Real.exp u - 1 / 2)) * 7 :=
        mul_le_mul_of_nonneg_left hbd (mul_nonneg hr0 (Real.exp_pos _).le)
    _ = 7 * Real.exp u * Real.exp (Real.exp u - 1 / 2) := by ring

theorem integrable_G : Integrable G volume := by
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_G u).continuousAt
  refine integrable_of_bound_exp_Iic hcont 100 fun u => ?_
  by_cases hu : u ≤ Real.log 2
  · rw [if_pos hu]; exact norm_G_le hu
  · simp [G, hu]

theorem integrable_G' : Integrable G' volume := by
  have hcont : Continuous G' := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_G' u).continuousAt
  refine integrable_of_bound_exp_Iic hcont 400 fun u => ?_
  by_cases hu : u ≤ Real.log 2
  · rw [if_pos hu]; exact norm_G'_le hu
  · simp [G', hu]

theorem integrable_G'' : Integrable G'' volume := by
  have hcont : Continuous G'' := by
    have hraw : Continuous G''_raw := by unfold G''_raw; fun_prop
    have hzero : G''_raw (Real.log 2) = 0 := by
      simp [G''_raw, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [continuous_iff_continuousAt]
    intro u
    rcases lt_trichotomy u (Real.log 2) with hlt | rfl | hgt
    · refine hraw.continuousAt.congr ?_
      filter_upwards [eventually_lt_nhds hlt] with x hx
      exact (if_pos hx.le).symm
    · have hl : Tendsto G'' (𝓝[≤] (Real.log 2)) (𝓝 0) := by
        have h1 : Tendsto G''_raw (𝓝[≤] (Real.log 2)) (𝓝 0) := by
          rw [← hzero]; exact hraw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : x ≤ Real.log 2)
        exact (if_pos hx).symm
      have hr : Tendsto G'' (𝓝[>] (Real.log 2)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : Real.log 2 < x)
        exact (if_neg (not_le.mpr hx)).symm
      have hG''_at : G'' (Real.log 2) = 0 := by
        simpa [G'', G''_raw] using hzero
      rw [ContinuousAt, hG''_at, ← nhdsLE_sup_nhdsGT]
      exact hl.sup hr
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [eventually_gt_nhds hgt] with x hx
      exact (if_neg (not_le.mpr hx)).symm
  refine integrable_of_bound_exp_Iic hcont 35 fun u => ?_
  by_cases hu : u ≤ Real.log 2
  · rw [if_pos hu]
    have h1 := norm_G''_le_maj hu
    have hexp_le : Real.exp (Real.exp u - 1 / 2) ≤ 5 := exp_shift_le_five hu
    nlinarith [Real.exp_pos u]
  · simp [G'', hu]

theorem tendsto_G_atTop : Tendsto G atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.log 2)] with u hu
  exact (if_neg (not_le.mpr hu)).symm

theorem tendsto_G'_atTop : Tendsto G' atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.log 2)] with u hu
  exact (if_neg (not_le.mpr hu)).symm

theorem tendsto_G_atBot : Tendsto G atBot (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => 100 * Real.exp u) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul (100 : ℝ)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_le_atBot (Real.log 2)] with u hu
  exact norm_G_le hu

theorem tendsto_G'_atBot : Tendsto G' atBot (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => 400 * Real.exp u) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul (400 : ℝ)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_le_atBot (Real.log 2)] with u hu
  exact norm_G'_le hu

/-- `∫ u : ℝ, ‖G'' u‖ ≤ 30` (in fact `≤ 28`). -/
theorem integral_norm_G''_le : ∫ u : ℝ, ‖G'' u‖ ≤ 30 := by
  let maj : ℝ → ℝ := fun u => if u ≤ Real.log 2 then 7 * Real.exp u * Real.exp (Real.exp u - 1 / 2) else 0
  have hind : maj = Set.indicator (Iic (Real.log 2))
      (fun u => 7 * Real.exp u * Real.exp (Real.exp u - 1 / 2)) := by
    funext u; by_cases hu : u ≤ Real.log 2 <;> simp [maj, Set.indicator, hu]
  have hmaj_int : Integrable maj volume := by
    have hcont : Continuous (fun u : ℝ => 7 * Real.exp u * Real.exp (Real.exp u - 1 / 2)) := by
      fun_prop
    refine ((integrable_exp_Iic (Real.log 2)).const_mul 35).mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
    · rw [hind]
      exact hcont.aestronglyMeasurable.indicator measurableSet_Iic
    · by_cases hu : u ≤ Real.log 2
      · simp only [maj, if_pos hu, Real.norm_eq_abs]
        have hexp_le : Real.exp (Real.exp u - 1 / 2) ≤ 5 := exp_shift_le_five hu
        rw [abs_of_nonneg (by positivity)]
        nlinarith [Real.exp_pos u]
      · simp [maj, hu]
  have hle : ∫ u : ℝ, ‖G'' u‖ ≤ ∫ u : ℝ, maj u := by
    refine integral_mono integrable_G''.norm hmaj_int fun u => ?_
    by_cases hu : u ≤ Real.log 2
    · simp only [maj, if_pos hu]; exact norm_G''_le_maj hu
    · simp [G'', maj, hu]
  have hmaj_eval : ∫ u : ℝ, maj u = 7 * (Real.exp (3 / 2) - Real.exp (-(1 / 2))) := by
    rw [hind, integral_indicator measurableSet_Iic]
    have hderiv : ∀ u ∈ Iic (Real.log 2),
        HasDerivAt (fun x => 7 * Real.exp (Real.exp x - 1 / 2))
          (7 * Real.exp u * Real.exp (Real.exp u - 1 / 2)) u := by
      intro u _
      exact (((Real.hasDerivAt_exp u).sub_const (1 / 2 : ℝ)).exp.const_mul (7 : ℝ)).congr_deriv
        (by ring)
    have htend : Tendsto (fun x : ℝ => 7 * Real.exp (Real.exp x - 1 / 2)) atBot
        (𝓝 (7 * Real.exp (-(1 / 2)))) := by
      have h1 : Tendsto (fun x : ℝ => Real.exp x - 1 / 2) atBot (𝓝 (0 - 1 / 2)) :=
        Real.tendsto_exp_atBot.sub_const (1 / 2 : ℝ)
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp h1).const_mul 7
    have hint_on : IntegrableOn (fun u => 7 * Real.exp u * Real.exp (Real.exp u - 1 / 2))
        (Iic (Real.log 2)) volume := by
      rw [← integrable_indicator_iff measurableSet_Iic, ← hind]
      exact hmaj_int
    have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint_on htend
    rw [hftc, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num]
    ring
  linarith [exp_half_bound]

/-- Pointwise main-term bound: `|G (log t) * (t * exp (-t^2/2))| ≤ 1` for all `t > 0`. -/
theorem main_term_bound {t : ℝ} (ht : 0 < t) :
    |G (Real.log t) * (t * Real.exp (-(t ^ 2) / 2))| ≤ 1 := by
  by_cases hle : Real.log t ≤ Real.log 2
  · simp only [G, if_pos hle]
    have ht2 : t ≤ 2 := by
      have := Real.exp_le_exp.mpr hle
      rwa [Real.exp_log ht, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
    have he2 : Real.exp (2 * Real.log t) = t ^ 2 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log ht]; norm_cast
    rw [he2, Real.exp_log ht]
    have hprod : t ^ 2 * (2 - t) ^ 3 * Real.exp (t - 1 / 2) * (t * Real.exp (-(t ^ 2) / 2)) =
        (1 - (t - 1) ^ 2) ^ 3 * Real.exp (-((t - 1) ^ 2 / 2)) := by
      have hexp : Real.exp (t - 1 / 2) * Real.exp (-(t ^ 2) / 2) = Real.exp (-((t - 1) ^ 2 / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc t ^ 2 * (2 - t) ^ 3 * Real.exp (t - 1 / 2) * (t * Real.exp (-(t ^ 2) / 2))
          = (t * (2 - t)) ^ 3 * (Real.exp (t - 1 / 2) * Real.exp (-(t ^ 2) / 2)) := by ring
        _ = (1 - (t - 1) ^ 2) ^ 3 * Real.exp (-((t - 1) ^ 2 / 2)) := by rw [hexp]; ring
    rw [hprod]
    have h1 : 0 ≤ 1 - (t - 1) ^ 2 := by nlinarith
    have h2 : 1 - (t - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
    have h3 : (1 - (t - 1) ^ 2) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (1 - (t - 1) ^ 2)]
    have h4 : Real.exp (-((t - 1) ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t - 1)])
    rw [abs_of_nonneg (by positivity)]
    nlinarith [Real.exp_pos (-((t - 1) ^ 2 / 2))]
  · simp [G, hle]

theorem gauss_weight_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ t * Real.exp (-(t ^ 2) / 2) :=
  mul_nonneg ht.le (Real.exp_pos _).le

theorem gauss_weight_le_one {t : ℝ} (_ht : 0 < t) : t * Real.exp (-(t ^ 2) / 2) ≤ 1 := by
  have h1 : t ^ 2 ≤ Real.exp (t ^ 2) := by
    have := Real.add_one_le_exp (t ^ 2)
    linarith
  have hsq : (t * Real.exp (-(t ^ 2) / 2)) ^ 2 ≤ 1 := by
    have : (t * Real.exp (-(t ^ 2) / 2)) ^ 2 = t ^ 2 * (Real.exp (t ^ 2))⁻¹ := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 2; ring
    rw [this, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  nlinarith

/-- Change of variables `r = e^u` rewriting the `[0, 2]` interval integral as an integral over `ℝ`. -/
theorem integral_eq_G_conv {t : ℝ} (ht : 0 < t) :
    (∫ r in (0 : ℝ)..2, r * (2 - r) ^ 3 * Real.exp (r - 1 / 2) *
        (200 / Real.pi * Real.sinc (200 * Real.log (t / r)))) =
      ∫ u : ℝ, G u * (200 / Real.pi * Real.sinc (200 * (Real.log t - u))) := by
  let K : ℝ → ℝ := fun r => r * (2 - r) ^ 3 * Real.exp (r - 1 / 2) *
      (200 / Real.pi * Real.sinc (200 * Real.log (t / r)))
  have hIoc : (∫ r in (0 : ℝ)..2, K r) = ∫ r in Ioc (0 : ℝ) 2, K r :=
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)
  have hIoo : ∫ r in Ioc (0 : ℝ) 2, K r = ∫ r in Ioo (0 : ℝ) 2, K r :=
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm
  rw [hIoc, hIoo]
  have himg : Real.exp '' (Iio (Real.log 2)) = Ioo (0 : ℝ) 2 := by
    ext r
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.exp_pos u, by simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hu⟩
    · rintro ⟨hr0, hr2⟩
      refine ⟨Real.log r, Real.log_lt_log hr0 hr2, Real.exp_log hr0⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Iio
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  have heq_Iio : ∫ u in Iio (Real.log 2), |Real.exp u| • K (Real.exp u) =
      ∫ u in Iic (Real.log 2), G u * (200 / Real.pi * Real.sinc (200 * (Real.log t - u))) := by
    rw [MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun u hu => ?_
    have hule : u ≤ Real.log 2 := Set.mem_Iic.mp hu
    simp only [K, G, if_pos hule, smul_eq_mul, abs_of_pos (Real.exp_pos u)]
    rw [Real.log_div ht.ne' (Real.exp_pos u).ne', Real.log_exp]
    have he2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
    rw [he2]; ring
  rw [heq_Iio, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : u ≤ Real.log 2
  · simp [Set.indicator, hu]
  · simp [Set.indicator, G, hu]

end HelfgottProfile

/-
# Fourier-Inversion Sinc-Convolution Error Bound

Proves `FourierSinc.sinc_conv_sub_le`: for any `C²` function `G : ℝ → ℝ` with `G, G', G''`
integrable and `G, G' → 0` at `±∞`,
`|∫ u, G u * (200 / π * sinc (200 * (x - u))) - G x| ≤ (∫ u, ‖G'' u‖) / (200 * π)`.
-/

namespace FourierSinc

open MeasureTheory Set Filter Topology Real

private lemma norm_exp_imag (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I r

private lemma ibp_fourier (f f' : ℝ → ℂ) (hf : ∀ u, HasDerivAt f (f' u) u)
    (hf_int : Integrable f) (hf'_int : Integrable f')
    (hf_bot : Tendsto f atBot (𝓝 0)) (hf_top : Tendsto f atTop (𝓝 0))
    (η : ℝ) :
    ((-(2 * Real.pi * η) : ℝ) : ℂ) * Complex.I *
        (∫ u : ℝ, Complex.exp ((-(2 * Real.pi * η * u) : ℝ) * Complex.I) * f u) =
      -(∫ u : ℝ, Complex.exp ((-(2 * Real.pi * η * u) : ℝ) * Complex.I) * f' u) := by
  set c : ℂ := ((-(2 * Real.pi * η) : ℝ) : ℂ) * Complex.I
  have hce : ∀ u : ℝ, Complex.exp ((-(2 * Real.pi * η * u) : ℝ) * Complex.I) =
      Complex.exp (c * (u : ℂ)) := by
    intro u
    congr 1
    simp only [c, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) * f t)
        (c * (Complex.exp (c * (u : ℂ)) * f u) + Complex.exp (c * (u : ℂ)) * f' u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (Complex.exp (c * (u : ℂ)) * c) u :=
      h1.cexp
    have h3 := h2.mul (hf u)
    rwa [show Complex.exp (c * (u : ℂ)) * c * f u + Complex.exp (c * (u : ℂ)) * f' u =
        c * (Complex.exp (c * (u : ℂ)) * f u) + Complex.exp (c * (u : ℂ)) * f' u by ring] at h3
  have hexp_cont : Continuous (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hnorm1 : ∀ t : ℝ, ‖Complex.exp (c * (t : ℂ))‖ = 1 := by
    intro t
    rw [← hce t]
    exact norm_exp_imag _
  have hint1 : Integrable (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) * f u) := by
    refine hf_int.norm.mono' (hexp_cont.aestronglyMeasurable.mul hf_int.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [norm_mul, hnorm1 u, one_mul]
  have hint2 : Integrable (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) * f' u) := by
    refine hf'_int.norm.mono' (hexp_cont.aestronglyMeasurable.mul hf'_int.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [norm_mul, hnorm1 u, one_mul]
  have hbot : Tendsto (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) * f t) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_zero_iff_norm_tendsto_zero.mp hf_bot
    simpa [norm_mul, hnorm1] using h
  have htop : Tendsto (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) * f t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_zero_iff_norm_tendsto_zero.mp hf_top
    simpa [norm_mul, hnorm1] using h
  have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    ((hint1.const_mul c).add hint2) hbot htop
  rw [sub_self, integral_add (hint1.const_mul c) hint2, integral_const_mul] at hzero
  have hrew1 : (∫ u : ℝ, Complex.exp ((-(2 * Real.pi * η * u) : ℝ) * Complex.I) * f u) =
      ∫ u : ℝ, Complex.exp (c * (u : ℂ)) * f u := by
    simp_rw [hce]
  have hrew2 : (∫ u : ℝ, Complex.exp ((-(2 * Real.pi * η * u) : ℝ) * Complex.I) * f' u) =
      ∫ u : ℝ, Complex.exp (c * (u : ℂ)) * f' u := by
    simp_rw [hce]
  rw [hrew1, hrew2]
  exact eq_neg_of_add_eq_zero_left hzero

private lemma fourier_eq_exp_integral (f : ℝ → ℂ) (η : ℝ) :
    FourierTransform.fourier f η =
      ∫ u : ℝ, Complex.exp ((-(2 * Real.pi * η * u) : ℝ) * Complex.I) * f u := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

private lemma fourierInv_eq_exp_integral (f : ℝ → ℂ) (x : ℝ) :
    FourierTransform.fourierInv f x =
      ∫ η : ℝ, Complex.exp (((2 * Real.pi * η * x) : ℝ) * Complex.I) * f η := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

private lemma norm_fourier_le_second_deriv (G G' G'' : ℝ → ℝ)
    (hG : ∀ u, HasDerivAt G (G' u) u)
    (hG' : ∀ u, HasDerivAt G' (G'' u) u)
    (hG_int : Integrable G) (hG'_int : Integrable G') (hG''_int : Integrable G'')
    (hG_bot : Tendsto G atBot (𝓝 0)) (hG_top : Tendsto G atTop (𝓝 0))
    (hG'_bot : Tendsto G' atBot (𝓝 0)) (hG'_top : Tendsto G' atTop (𝓝 0))
    {η : ℝ} (hη : η ≠ 0) :
    ‖FourierTransform.fourier (fun u : ℝ ↦ (G u : ℂ)) η‖ ≤
      (∫ u : ℝ, ‖G'' u‖) / (4 * Real.pi ^ 2 * η ^ 2) := by
  let g : ℝ → ℂ := fun u ↦ (G u : ℂ)
  let g' : ℝ → ℂ := fun u ↦ (G' u : ℂ)
  let g'' : ℝ → ℂ := fun u ↦ (G'' u : ℂ)
  have hg : ∀ u, HasDerivAt g (g' u) u := fun u ↦ (hG u).ofReal_comp
  have hg' : ∀ u, HasDerivAt g' (g'' u) u := fun u ↦ (hG' u).ofReal_comp
  have hg_int : Integrable g := hG_int.ofReal
  have hg'_int : Integrable g' := hG'_int.ofReal
  have hg''_int : Integrable g'' := hG''_int.ofReal
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    simpa [g, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hG_bot
  have hg_top : Tendsto g atTop (𝓝 0) := by
    simpa [g, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hG_top
  have hg'_bot : Tendsto g' atBot (𝓝 0) := by
    simpa [g', Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hG'_bot
  have hg'_top : Tendsto g' atTop (𝓝 0) := by
    simpa [g', Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hG'_top
  have hibp1 := ibp_fourier g g' hg hg_int hg'_int hg_bot hg_top η
  have hibp2 := ibp_fourier g' g'' hg' hg'_int hg''_int hg'_bot hg'_top η
  set c : ℂ := ((-(2 * Real.pi * η) : ℝ) : ℂ) * Complex.I
  have hmul : c ^ 2 * FourierTransform.fourier g η = FourierTransform.fourier g'' η := by
    rw [fourier_eq_exp_integral g η, fourier_eq_exp_integral g'' η, sq, mul_assoc, hibp1,
      mul_neg, hibp2, neg_neg]
  have hnorm_c : ‖c‖ = 2 * Real.pi * |η| := by
    simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  have hnorm_csq : ‖c ^ 2‖ = 4 * Real.pi ^ 2 * η ^ 2 := by
    rw [norm_pow, hnorm_c, mul_pow, mul_pow, sq_abs]
    ring
  have hnorm_eq : (4 * Real.pi ^ 2 * η ^ 2) * ‖FourierTransform.fourier g η‖ =
      ‖FourierTransform.fourier g'' η‖ := by
    rw [← hnorm_csq, ← norm_mul, hmul]
  have hbound_g'' : ‖FourierTransform.fourier g'' η‖ ≤ ∫ u : ℝ, ‖G'' u‖ := by
    rw [fourier_eq_exp_integral g'' η]
    calc ‖∫ u : ℝ, Complex.exp ((-(2 * Real.pi * η * u) : ℝ) * Complex.I) * g'' u‖
        ≤ ∫ u : ℝ, ‖Complex.exp ((-(2 * Real.pi * η * u) : ℝ) * Complex.I) * g'' u‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, ‖G'' u‖ := by
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only
          rw [norm_mul, norm_exp_imag, one_mul, Complex.norm_real]
  have hden_pos : 0 < 4 * Real.pi ^ 2 * η ^ 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hη2 : 0 < η ^ 2 := sq_pos_of_ne_zero hη
    positivity
  rw [le_div_iff₀ hden_pos, mul_comm]
  linarith

private lemma integrable_fourier_of_second_deriv (G G' G'' : ℝ → ℝ)
    (hG : ∀ u, HasDerivAt G (G' u) u)
    (hG' : ∀ u, HasDerivAt G' (G'' u) u)
    (hG_int : Integrable G) (hG'_int : Integrable G') (hG''_int : Integrable G'')
    (hG_bot : Tendsto G atBot (𝓝 0)) (hG_top : Tendsto G atTop (𝓝 0))
    (hG'_bot : Tendsto G' atBot (𝓝 0)) (hG'_top : Tendsto G' atTop (𝓝 0)) :
    Integrable (FourierTransform.fourier (fun u : ℝ ↦ (G u : ℂ))) := by
  let g : ℝ → ℂ := fun u ↦ (G u : ℂ)
  have hcont : Continuous (FourierTransform.fourier g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by
        change Continuous (fun p : ℝ × ℝ ↦ inner ℝ p.1 p.2)
        exact continuous_inner) hG_int.ofReal
  have hint_mid : IntegrableOn (FourierTransform.fourier g) (Icc (-1 : ℝ) 1) :=
    hcont.integrableOn_Icc
  have hinv_Ioi : IntegrableOn (fun η : ℝ ↦ ((∫ u : ℝ, ‖G'' u‖) / (4 * Real.pi ^ 2)) * η ^ (-2 : ℝ))
      (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  have hint_pos : IntegrableOn (FourierTransform.fourier g) (Ioi (1 : ℝ)) := by
    refine hinv_Ioi.mono' hcont.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun η (hη : 1 < η) ↦ ?_
    have hη_ne : η ≠ 0 := by linarith
    have hbd := norm_fourier_le_second_deriv G G' G'' hG hG' hG_int hG'_int hG''_int
      hG_bot hG_top hG'_bot hG'_top hη_ne
    have hrew : (∫ u : ℝ, ‖G'' u‖) / (4 * Real.pi ^ 2 * η ^ 2) =
        ((∫ u : ℝ, ‖G'' u‖) / (4 * Real.pi ^ 2)) * η ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by linarith : 0 ≤ η), show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
        Real.rpow_natCast]
      ring
    rwa [hrew] at hbd
  have hinv_Iio : IntegrableOn (fun η : ℝ ↦ ((∫ u : ℝ, ‖G'' u‖) / (4 * Real.pi ^ 2)) * (-η) ^ (-2 : ℝ))
      (Iio (-1 : ℝ)) := by
    have hpre : (fun η : ℝ ↦ -η) ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
      ext t; simp [lt_neg]
    rw [← hpre]
    exact hinv_Ioi.comp_neg
  have hint_neg : IntegrableOn (FourierTransform.fourier g) (Iio (-1 : ℝ)) := by
    refine hinv_Iio.mono' hcont.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Iio]
    refine Eventually.of_forall fun η (hη : η < -1) ↦ ?_
    have hη_ne : η ≠ 0 := by linarith
    have hbd := norm_fourier_le_second_deriv G G' G'' hG hG' hG_int hG'_int hG''_int
      hG_bot hG_top hG'_bot hG'_top hη_ne
    have hrew : (∫ u : ℝ, ‖G'' u‖) / (4 * Real.pi ^ 2 * η ^ 2) =
        ((∫ u : ℝ, ‖G'' u‖) / (4 * Real.pi ^ 2)) * (-η) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by linarith : 0 ≤ -η), show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
        Real.rpow_natCast, neg_sq]
      ring
    rwa [hrew] at hbd
  have hunion : Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ioi (1 : ℝ) = Set.univ := by
    ext η
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge η (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt η 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← hunion]
  exact (hint_neg.union hint_mid).union hint_pos

private lemma integral_exp_Icc_eq_sinc (y : ℝ) :
    (∫ η in Icc (-(100 / Real.pi)) (100 / Real.pi),
      Complex.exp (((2 * Real.pi * η * y) : ℝ) * Complex.I)) =
    ((200 / Real.pi * Real.sinc (200 * y) : ℝ) : ℂ) := by
  set L : ℝ := 100 / Real.pi
  have hL_pos : 0 < L := div_pos (by norm_num) Real.pi_pos
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, mul_one, Real.sinc_zero, Complex.real_smul]
    have hsub : L - -L = 200 / Real.pi := by dsimp only [L]; ring
    rw [hsub]
  · set ω : ℂ := ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I
    have hω_ne : ω ≠ 0 := by
      simp [ω, Complex.I_ne_zero, Real.pi_ne_zero, hy]
    have hderiv : ∀ η ∈ uIcc (-L) L,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (ω * (t : ℂ)) / ω)
          (Complex.exp (((2 * Real.pi * η * y) : ℝ) * Complex.I)) η := by
      intro η _
      have h1 : HasDerivAt (fun t : ℝ ↦ ω * (t : ℂ)) ω η := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := η)).const_mul ω
      have h2 := (h1.cexp).div_const ω
      rw [mul_div_cancel_right₀ _ hω_ne] at h2
      rwa [show ω * (η : ℂ) = ((2 * Real.pi * η * y : ℝ) : ℂ) * Complex.I by
        simp only [ω, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring] at h2
    have hint : IntervalIntegrable
        (fun η : ℝ ↦ Complex.exp (((2 * Real.pi * η * y) : ℝ) * Complex.I)) volume (-L) L :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).mul
          continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have harg : ω * (L : ℂ) = ((200 * y : ℝ) : ℂ) * Complex.I := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [ω, L, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hpi]
      ring
    have harg_neg : ω * ((-L : ℝ) : ℂ) = -(((200 * y : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_neg, mul_neg, harg]
    rw [harg, harg_neg, ← sub_div]
    have hsin : Complex.exp (((200 * y : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((200 * y : ℝ) : ℂ) * Complex.I)) =
        2 * Complex.I * ((Real.sin (200 * y) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [h2i]
      rw [Complex.I_sq]
      ring
    rw [hsin, Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) hy)]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    simp only [ω, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hpi, hyC, Complex.I_ne_zero]

private lemma integral_Ioi_inv_sq {L : ℝ} (hL : 0 < L) :
    ∫ η in Ioi L, (1 : ℝ) / η ^ 2 = 1 / L := by
  have hderiv : ∀ η ∈ Ioi L, HasDerivAt (fun t : ℝ ↦ -(1 / t)) (1 / η ^ 2) η := by
    intro η (hη : L < η)
    have hne : η ≠ 0 := by linarith
    have h1 := ((hasDerivAt_inv hne).fun_neg)
    simpa [one_div] using h1
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ -(1 / t)) (Ici L) L :=
    ((continuousAt_const.div continuousAt_id hL.ne').neg).continuousWithinAt
  have hint : IntegrableOn (fun η : ℝ ↦ (1 : ℝ) / η ^ 2) (Ioi L) := by
    have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hL
    refine h.congr_fun (fun η (hη : L < η) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_neg (by linarith : 0 ≤ η), show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
      Real.rpow_natCast, one_div]
  have htop : Tendsto (fun t : ℝ ↦ -(1 / t)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  simpa using h

/-- Main Fourier-inversion + 2x-IBP sinc-convolution error bound. -/
theorem sinc_conv_sub_le (G G' G'' : ℝ → ℝ)
    (hG : ∀ u, HasDerivAt G (G' u) u)
    (hG' : ∀ u, HasDerivAt G' (G'' u) u)
    (hG_int : Integrable G) (hG'_int : Integrable G') (hG''_int : Integrable G'')
    (hG_bot : Tendsto G atBot (𝓝 0)) (hG_top : Tendsto G atTop (𝓝 0))
    (hG'_bot : Tendsto G' atBot (𝓝 0)) (hG'_top : Tendsto G' atTop (𝓝 0))
    (x : ℝ) :
    |(∫ u : ℝ, G u * (200 / Real.pi * Real.sinc (200 * (x - u)))) - G x| ≤
      (∫ u : ℝ, ‖G'' u‖) / (200 * Real.pi) := by
  set L : ℝ := 100 / Real.pi
  have hL_pos : 0 < L := div_pos (by norm_num) Real.pi_pos
  let g : ℝ → ℂ := fun u ↦ (G u : ℂ)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr
    fun u ↦ (hG u).continuousAt)
  have hg_int : Integrable g := hG_int.ofReal
  have hfg_int : Integrable (FourierTransform.fourier g) :=
    integrable_fourier_of_second_deriv G G' G'' hG hG' hG_int hG'_int hG''_int
      hG_bot hG_top hG'_bot hG'_top
  have hinv : g x = ∫ η : ℝ,
      Complex.exp (((2 * Real.pi * η * x) : ℝ) * Complex.I) * FourierTransform.fourier g η := by
    have h := congrFun (hg_cont.fourierInv_fourier_eq hg_int hfg_int) x
    rw [← h, fourierInv_eq_exp_integral]
  -- Fubini swap on `Icc (-L) L × ℝ`
  have hswap :
      (∫ η in Icc (-L) L,
        Complex.exp (((2 * Real.pi * η * x) : ℝ) * Complex.I) * FourierTransform.fourier g η) =
      ((∫ u : ℝ, G u * (200 / Real.pi * Real.sinc (200 * (x - u))) : ℝ) : ℂ) := by
    let F : ℝ → ℝ → ℂ := fun η u ↦
      Complex.exp (((2 * Real.pi * η * (x - u)) : ℝ) * Complex.I) * g u
    have hF_meas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Icc (-L) L)).prod volume) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦
          Complex.exp (((2 * Real.pi * p.1 * (x - p.2)) : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_fst).mul
              (continuous_const.sub continuous_snd))).mul continuous_const)
      have h2 : Continuous (fun p : ℝ × ℝ ↦ g p.2) := hg_cont.comp continuous_snd
      exact (h1.mul h2).aestronglyMeasurable
    have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Icc (-L) L)).prod volume) := by
      have hconst1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc (-L) L)) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * ‖g p.2‖)
          ((volume.restrict (Icc (-L) L)).prod volume) :=
        hconst1.mul_prod hg_int.norm
      refine hprod_int.mono' hF_meas ?_
      filter_upwards with p
      simp only [Function.uncurry, F, norm_mul, norm_exp_imag, one_mul, le_rfl]
    have hfub := MeasureTheory.integral_integral_swap hF_int
    have hLHS : (∫ η in Icc (-L) L, ∫ u : ℝ, F η u) =
        ∫ η in Icc (-L) L,
          Complex.exp (((2 * Real.pi * η * x) : ℝ) * Complex.I) * FourierTransform.fourier g η := by
      refine setIntegral_congr_fun measurableSet_Icc fun η _ ↦ ?_
      rw [fourier_eq_exp_integral g η, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      simp only [F, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hRHS : (∫ u : ℝ, ∫ η in Icc (-L) L, F η u) =
        ((∫ u : ℝ, G u * (200 / Real.pi * Real.sinc (200 * (x - u))) : ℝ) : ℂ) := by
      have hofR : ((∫ u : ℝ, G u * (200 / Real.pi * Real.sinc (200 * (x - u))) : ℝ) : ℂ) =
          ∫ u : ℝ, ((G u * (200 / Real.pi * Real.sinc (200 * (x - u))) : ℝ) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ)).symm
      rw [hofR]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [F, g, L]
      rw [integral_mul_const, integral_exp_Icc_eq_sinc (x - u)]
      push_cast
      ring
    rw [← hLHS, hfub, hRHS]
  -- Subtract `g x` and bound the tail integral on `(Icc (-L) L)ᶜ`
  let φ : ℝ → ℂ := fun η ↦
    Complex.exp (((2 * Real.pi * η * x) : ℝ) * Complex.I) * FourierTransform.fourier g η
  have hφ_int : Integrable φ := by
    have hcont_e : Continuous (fun η : ℝ ↦
        Complex.exp (((2 * Real.pi * η * x) : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
    refine hfg_int.norm.mono' (hcont_e.aestronglyMeasurable.mul hfg_int.aestronglyMeasurable) ?_
    filter_upwards with η
    simp only [φ, norm_mul, norm_exp_imag, one_mul, le_rfl]
  have hsplit := integral_add_compl (s := Icc (-L) L) measurableSet_Icc hφ_int
  have hdiff : (((∫ u : ℝ, G u * (200 / Real.pi * Real.sinc (200 * (x - u)))) - G x : ℝ) : ℂ) =
      -(∫ η in (Icc (-L) L)ᶜ, φ η) := by
    rw [Complex.ofReal_sub, ← hswap]
    change (∫ η in Icc (-L) L, φ η) - g x = -(∫ η in (Icc (-L) L)ᶜ, φ η)
    rw [hinv]
    change (∫ η in Icc (-L) L, φ η) - (∫ η : ℝ, φ η) = -(∫ η in (Icc (-L) L)ᶜ, φ η)
    linear_combination hsplit
  have habs_eq : |(∫ u : ℝ, G u * (200 / Real.pi * Real.sinc (200 * (x - u)))) - G x| =
      ‖∫ η in (Icc (-L) L)ᶜ, φ η‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_neg]
  rw [habs_eq]
  have hcompl_eq : (Icc (-L) L)ᶜ = Iio (-L) ∪ Ioi L := by
    ext η
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hdisj : Disjoint (Iio (-L)) (Ioi L) := by
    rw [Set.disjoint_left]
    intro η h1 h2
    simp only [mem_Iio] at h1
    simp only [mem_Ioi] at h2
    linarith
  have hnorm_le : ‖∫ η in (Icc (-L) L)ᶜ, φ η‖ ≤
      (∫ η in Iio (-L), ‖FourierTransform.fourier g η‖) +
      (∫ η in Ioi L, ‖FourierTransform.fourier g η‖) := by
    calc ‖∫ η in (Icc (-L) L)ᶜ, φ η‖
        ≤ ∫ η in (Icc (-L) L)ᶜ, ‖φ η‖ := norm_integral_le_integral_norm _
      _ = ∫ η in (Icc (-L) L)ᶜ, ‖FourierTransform.fourier g η‖ := by
          refine setIntegral_congr_fun measurableSet_Icc.compl fun η _ ↦ ?_
          simp only [φ, norm_mul, norm_exp_imag, one_mul]
      _ = (∫ η in Iio (-L), ‖FourierTransform.fourier g η‖) +
          (∫ η in Ioi L, ‖FourierTransform.fourier g η‖) := by
          rw [hcompl_eq, setIntegral_union hdisj measurableSet_Ioi
            hfg_int.norm.integrableOn hfg_int.norm.integrableOn]
  set M : ℝ := (∫ u : ℝ, ‖G'' u‖) / (4 * Real.pi ^ 2)
  have hint_inv_Ioi : IntegrableOn (fun η : ℝ ↦ M * (1 / η ^ 2)) (Ioi L) := by
    have h : IntegrableOn (fun η : ℝ ↦ M * η ^ (-2 : ℝ)) (Ioi L) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hL_pos).const_mul M
    refine h.congr_fun (fun η (hη : L < η) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_neg (by linarith : 0 ≤ η), show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
      Real.rpow_natCast, one_div]
  have hpos_le : ∫ η in Ioi L, ‖FourierTransform.fourier g η‖ ≤ M * (1 / L) := by
    calc ∫ η in Ioi L, ‖FourierTransform.fourier g η‖
        ≤ ∫ η in Ioi L, M * (1 / η ^ 2) := by
          refine setIntegral_mono_on hfg_int.norm.integrableOn hint_inv_Ioi measurableSet_Ioi ?_
          intro η (hη : L < η)
          have hbd := norm_fourier_le_second_deriv G G' G'' hG hG' hG_int hG'_int hG''_int
            hG_bot hG_top hG'_bot hG'_top (by linarith : η ≠ 0)
          refine hbd.trans (le_of_eq ?_)
          dsimp only [M]; ring
      _ = M * ∫ η in Ioi L, (1 : ℝ) / η ^ 2 := integral_const_mul M _
      _ = M * (1 / L) := by rw [integral_Ioi_inv_sq hL_pos]
  have hneg_le : ∫ η in Iio (-L), ‖FourierTransform.fourier g η‖ ≤ M * (1 / L) := by
    have hchange : ∫ η in Iio (-L), ‖FourierTransform.fourier g η‖ =
        ∫ η in Ioi L, ‖FourierTransform.fourier g (-η)‖ := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      have hneg_int := integral_neg_eq_self (fun η : ℝ ↦ (Iio (-L)).indicator
        (fun t ↦ ‖FourierTransform.fourier g t‖) η) volume
      rw [← hneg_int]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      by_cases hη : L < η
      · have hneg : -η < -L := by linarith
        simp [Set.indicator_of_mem, hη, hneg]
      · have hneg : ¬(-η < -L) := by linarith
        simp [Set.indicator_of_notMem, hη, hneg]
    rw [hchange]
    calc ∫ η in Ioi L, ‖FourierTransform.fourier g (-η)‖
        ≤ ∫ η in Ioi L, M * (1 / η ^ 2) := by
          refine setIntegral_mono_on (hfg_int.norm.comp_neg.integrableOn) hint_inv_Ioi
            measurableSet_Ioi ?_
          intro η (hη : L < η)
          have hbd := norm_fourier_le_second_deriv G G' G'' hG hG' hG_int hG'_int hG''_int
            hG_bot hG_top hG'_bot hG'_top (by linarith : -η ≠ 0)
          rw [neg_sq] at hbd
          refine hbd.trans (le_of_eq ?_)
          dsimp only [M]; ring
      _ = M * ∫ η in Ioi L, (1 : ℝ) / η ^ 2 := integral_const_mul M _
      _ = M * (1 / L) := by rw [integral_Ioi_inv_sq hL_pos]
  calc ‖∫ η in (Icc (-L) L)ᶜ, φ η‖
      ≤ (∫ η in Iio (-L), ‖FourierTransform.fourier g η‖) +
        (∫ η in Ioi L, ‖FourierTransform.fourier g η‖) := hnorm_le
    _ ≤ M * (1 / L) + M * (1 / L) := add_le_add hneg_le hpos_le
    _ = (∫ u : ℝ, ‖G'' u‖) / (200 * Real.pi) := by
        dsimp only [M, L]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
        ring

end FourierSinc


theorem OMA.solution :
    OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1.H1 := by
  intro t ht
  dsimp only
  rw [mul_assoc, HelfgottProfile.integral_eq_G_conv ht]
  set I : ℝ := ∫ u : ℝ, HelfgottProfile.G u * (200 / Real.pi * Real.sinc (200 * (Real.log t - u)))
  set w : ℝ := t * Real.exp (-(t ^ 2) / 2)
  have hw0 : 0 ≤ w := HelfgottProfile.gauss_weight_nonneg ht
  have hw1 : w ≤ 1 := HelfgottProfile.gauss_weight_le_one ht
  have hmain : |HelfgottProfile.G (Real.log t) * w| ≤ 1 := HelfgottProfile.main_term_bound ht
  have herr : |I - HelfgottProfile.G (Real.log t)| ≤
      (∫ u : ℝ, ‖HelfgottProfile.G'' u‖) / (200 * Real.pi) :=
    FourierSinc.sinc_conv_sub_le HelfgottProfile.G HelfgottProfile.G' HelfgottProfile.G''
      HelfgottProfile.hasDerivAt_G HelfgottProfile.hasDerivAt_G'
      HelfgottProfile.integrable_G HelfgottProfile.integrable_G' HelfgottProfile.integrable_G''
      HelfgottProfile.tendsto_G_atBot HelfgottProfile.tendsto_G_atTop
      HelfgottProfile.tendsto_G'_atBot HelfgottProfile.tendsto_G'_atTop (Real.log t)
  have herr2 : |I - HelfgottProfile.G (Real.log t)| ≤ 2 / 25 := by
    have hG'' : ∫ u : ℝ, ‖HelfgottProfile.G'' u‖ ≤ 30 := HelfgottProfile.integral_norm_G''_le
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : (∫ u : ℝ, ‖HelfgottProfile.G'' u‖) / (200 * Real.pi) ≤ 30 / (200 * Real.pi) :=
      div_le_div_of_nonneg_right hG'' (by positivity)
    have h2 : (30 : ℝ) / (200 * Real.pi) ≤ 2 / 25 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact herr.trans (h1.trans h2)
  have hsplit : I * w =
      HelfgottProfile.G (Real.log t) * w + (I - HelfgottProfile.G (Real.log t)) * w := by
    ring
  calc |I * w|
      = |HelfgottProfile.G (Real.log t) * w + (I - HelfgottProfile.G (Real.log t)) * w| := by
        rw [hsplit]
    _ ≤ |HelfgottProfile.G (Real.log t) * w| + |(I - HelfgottProfile.G (Real.log t)) * w| :=
        abs_add_le _ _
    _ = |HelfgottProfile.G (Real.log t) * w| + |I - HelfgottProfile.G (Real.log t)| * w := by
        congr 1
        rw [abs_mul, abs_of_nonneg hw0]
    _ ≤ 1 + (2 / 25) * 1 := by
        apply add_le_add hmain
        exact mul_le_mul herr2 hw1 hw0 (by norm_num)
    _ = 27 / 25 := by norm_num
