import OMAReductions.R_Green84_green_84_variants_littlewood_R1
import Mathlib

-- Step Green84.green_84.variants.littlewood.R1.H4: hypothesis H4 of reduction Green84.green_84.variants.littlewood.R1
-- Credit: @alestolfo

/-!
# Proof of `Green84.green_84.variants.littlewood.R1.H4`

Constructs a smooth (`C^4`), 1-periodic, Hermitian-symmetric ultraflat wave `B(t) = A(t) * e(Φ(t))`
directly from the packed auxiliary data `(a, c, v, H, θ)`.
-/

noncomputable section

namespace Green84H4

open Real MeasureTheory Filter Set Finset
open scoped ExponentialSum Topology BigOperators

/- ### Section 1: Basic calculus for `e(x) = exp(2πix)` and smooth `C^5` step / `C^4` bump -/

lemma e_def (x : ℝ) : e x = Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) := rfl

lemma e_zero : e 0 = 1 := by
  simp [e_def]

lemma e_int (q : ℤ) : e (q : ℝ) = 1 := by
  rw [e_def]
  have h : ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I = (q : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I q

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  rw [e_def, e_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 :=
  OMA.R_Green84_green_84_variants_littlewood_R1.norm_additiveChar x

lemma hasDerivAt_e (x : ℝ) : HasDerivAt (fun t : ℝ => e t) (2 * Real.pi * Complex.I * e x) x := by
  have h1 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) x := by
    have h0 : HasDerivAt (fun t : ℝ => (2 * Real.pi : ℝ) * t) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    simpa [mul_assoc] using (h0.ofReal_comp).mul_const Complex.I
  have h2 := h1.cexp
  refine h2.congr_deriv ?_
  rw [e_def]
  push_cast
  ring

lemma hasDerivAt_e_comp {φ : ℝ → ℝ} {φ' x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun t : ℝ => e (φ t)) (2 * Real.pi * Complex.I * (φ' : ℂ) * e (φ x)) x := by
  refine (HasDerivAt.scomp x (hasDerivAt_e (φ x)) hφ).congr_deriv ?_
  rw [Complex.real_smul]
  ring

lemma continuous_e : Continuous (fun t : ℝ => e t) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_e x).continuousAt

lemma norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_e t)
    ((continuous_const.mul continuous_e).intervalIntegrable y x)
  rw [← hftc]
  have hbd : ∀ t ∈ uIoc y x, ‖2 * (Real.pi : ℂ) * Complex.I * e t‖ ≤ 2 * Real.pi := by
    intro t _
    rw [norm_mul, norm_mul, norm_mul, norm_e, Complex.norm_I, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa [mul_comm] using h

lemma intervalIntegral_conj {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, starRingEnd ℂ (f t)) = starRingEnd ℂ (∫ t in a..b, f t) :=
  Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf

/-- Piecewise polynomial helper: if `p` has derivative `q` everywhere and `p 0 = p 1 = q 0 = q 1 = 0`,
then the zero-extended restriction of `p` to `[0, 1]` has derivative equal to the zero-extended
restriction of `q` everywhere on `ℝ`. -/
lemma hasDerivAt_piecewise_Icc {p q : ℝ → ℝ}
    (hp : ∀ x, HasDerivAt p (q x) x)
    (hp0 : p 0 = 0) (hp1 : p 1 = 0) (hq0 : q 0 = 0) (hq1 : q 1 = 0) (x : ℝ) :
    HasDerivAt (fun u => if 0 ≤ u ∧ u ≤ 1 then p u else 0)
      (if 0 ≤ x ∧ x ≤ 1 then q x else 0) x := by
  by_cases hlt0 : x < 0
  · have hev : (fun u => if 0 ≤ u ∧ u ≤ 1 then p u else 0) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt0] with u (hu : u < 0)
      simp [not_le.mpr hu]
    have hgx : (if 0 ≤ x ∧ x ≤ 1 then q x else 0) = 0 := by simp [not_le.mpr hlt0]
    rw [hgx]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt1 : 1 < x
    · have hev : (fun u => if 0 ≤ u ∧ u ≤ 1 then p u else 0) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt1] with u (hu : 1 < u)
        simp [not_le.mpr hu]
      have hgx : (if 0 ≤ x ∧ x ≤ 1 then q x else 0) = 0 := by simp [not_le.mpr hgt1]
      rw [hgx]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases h0 : x = 0
      · subst h0
        have hgx : (if (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 then q 0 else 0) = 0 := by simp [hq0]
        rw [hgx, hasDerivAt_iff_tendsto_slope_zero]
        have h_p := hasDerivAt_iff_tendsto_slope_zero.mp (hp 0)
        rw [hp0, hq0] at h_p
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        have h_ev := Metric.tendsto_nhds.mp h_p ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev ⊢
        obtain ⟨δ, hδ, hball⟩ := h_ev
        refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht ht0 => ?_⟩
        have htd : |t| < δ := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_left _ _)
        have ht1 : |t| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_right _ _)
        simp only [zero_add, le_refl, zero_le_one, and_self, ↓reduceIte, hp0, sub_zero, smul_eq_mul]
        by_cases htl : 0 ≤ t
        · have ht1' : t ≤ 1 := by linarith [(abs_lt.mp ht1).2]
          simp only [htl, ht1', and_self, ↓reduceIte]
          have hres := hball (by simpa [Real.dist_eq] using htd) ht0
          simpa [sub_zero, smul_eq_mul] using hres
        · simp only [htl, false_and, ↓reduceIte, mul_zero, dist_self]
          exact hε
      · by_cases h1 : x = 1
        · subst h1
          have hgx : (if (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 then q 1 else 0) = 0 := by simp [hq1]
          rw [hgx, hasDerivAt_iff_tendsto_slope_zero]
          have h_p := hasDerivAt_iff_tendsto_slope_zero.mp (hp 1)
          rw [hp1, hq1] at h_p
          refine Metric.tendsto_nhds.mpr fun ε hε => ?_
          have h_ev := Metric.tendsto_nhds.mp h_p ε hε
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev ⊢
          obtain ⟨δ, hδ, hball⟩ := h_ev
          refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht ht0 => ?_⟩
          have htd : |t| < δ := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_left _ _)
          have ht1 : |t| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_right _ _)
          simp only [zero_le_one, le_refl, and_self, ↓reduceIte, hp1, sub_zero, smul_eq_mul]
          by_cases htl : 1 + t ≤ 1
          · have ht0' : 0 ≤ 1 + t := by linarith [(abs_lt.mp ht1).1]
            simp only [ht0', htl, and_self, ↓reduceIte]
            have hres := hball (by simpa [Real.dist_eq] using htd) ht0
            simpa [sub_zero, smul_eq_mul] using hres
          · simp only [htl, and_false, ↓reduceIte, mul_zero, dist_self]
            exact hε
        · have hx0 : 0 < x := lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm h0)
          have hx1 : x < 1 := lt_of_le_of_ne (not_lt.mp hgt1) h1
          have hev : (fun u => if 0 ≤ u ∧ u ≤ 1 then p u else 0) =ᶠ[𝓝 x] p := by
            filter_upwards [Ioo_mem_nhds hx0 hx1] with u hu
            simp [hu.1.le, hu.2.le]
          have hgx : (if 0 ≤ x ∧ x ≤ 1 then q x else 0) = q x := by simp [hx0.le, hx1.le]
          rw [hgx]
          exact (hp x).congr_of_eventuallyEq hev

/-- Explicit `C^4` unit-integral polynomial bump on `[0, 1]`. -/
def bumpPoly (u : ℝ) : ℝ := 2772 * u ^ 5 * (1 - u) ^ 5
def bumpPoly1 (u : ℝ) : ℝ := 13860 * u ^ 4 * (1 - u) ^ 4 * (1 - 2 * u)
def bumpPoly2 (u : ℝ) : ℝ := 27720 * u ^ 3 * (1 - u) ^ 3 * (2 - 9 * u + 9 * u ^ 2)
def bumpPoly3 (u : ℝ) : ℝ := 83160 * u ^ 2 * (1 - u) ^ 2 * (2 - 16 * u + 36 * u ^ 2 - 24 * u ^ 3)
def bumpPoly4 (u : ℝ) : ℝ :=
  166320 * u * (1 - u) * (2 - 28 * u + 112 * u ^ 2 - 168 * u ^ 3 + 84 * u ^ 4)

lemma hasDerivAt_bumpPoly (u : ℝ) : HasDerivAt bumpPoly (bumpPoly1 u) u := by
  have h1 : HasDerivAt (fun x : ℝ => 2772 * x ^ 5) (2772 * (5 * u ^ 4)) u := by
    simpa using (hasDerivAt_pow 5 u).const_mul (2772 : ℝ)
  have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 5) (5 * (1 - u) ^ 4 * (-1)) u := by
    simpa using h0.fun_pow 5
  exact (h1.fun_mul h2).congr_deriv (by unfold bumpPoly1; ring)

lemma hasDerivAt_bumpPoly1 (u : ℝ) : HasDerivAt bumpPoly1 (bumpPoly2 u) u := by
  have h1 : HasDerivAt (fun x : ℝ => 13860 * x ^ 4) (13860 * (4 * u ^ 3)) u := by
    simpa using (hasDerivAt_pow 4 u).const_mul (13860 : ℝ)
  have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 4) (4 * (1 - u) ^ 3 * (-1)) u := by
    simpa using h0.fun_pow 4
  have h3 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).const_mul (2 : ℝ))
  exact ((h1.fun_mul h2).fun_mul h3).congr_deriv (by unfold bumpPoly2; ring)

lemma hasDerivAt_bumpPoly2 (u : ℝ) : HasDerivAt bumpPoly2 (bumpPoly3 u) u := by
  have h1 : HasDerivAt (fun x : ℝ => 27720 * x ^ 3) (27720 * (3 * u ^ 2)) u := by
    simpa using (hasDerivAt_pow 3 u).const_mul (27720 : ℝ)
  have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (3 * (1 - u) ^ 2 * (-1)) u := by
    simpa using h0.fun_pow 3
  have ha : HasDerivAt (fun x : ℝ => 2 - 9 * x) (-9) u := by
    simpa using (hasDerivAt_const u (2 : ℝ)).fun_sub ((hasDerivAt_id u).const_mul (9 : ℝ))
  have hb : HasDerivAt (fun x : ℝ => 9 * x ^ 2) (18 * u) u :=
    ((hasDerivAt_pow 2 u).const_mul (9 : ℝ)).congr_deriv (by ring)
  exact ((h1.fun_mul h2).fun_mul (ha.fun_add hb)).congr_deriv (by unfold bumpPoly3; ring)

lemma hasDerivAt_bumpPoly3 (u : ℝ) : HasDerivAt bumpPoly3 (bumpPoly4 u) u := by
  have h1 : HasDerivAt (fun x : ℝ => 83160 * x ^ 2) (83160 * (2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_mul (83160 : ℝ)
  have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - u) * (-1)) u := by
    simpa using h0.fun_pow 2
  have ha : HasDerivAt (fun x : ℝ => 2 - 16 * x) (-16) u := by
    simpa using (hasDerivAt_const u (2 : ℝ)).fun_sub ((hasDerivAt_id u).const_mul (16 : ℝ))
  have hb : HasDerivAt (fun x : ℝ => 36 * x ^ 2) (72 * u) u :=
    ((hasDerivAt_pow 2 u).const_mul (36 : ℝ)).congr_deriv (by ring)
  have hc : HasDerivAt (fun x : ℝ => 24 * x ^ 3) (72 * u ^ 2) u :=
    ((hasDerivAt_pow 3 u).const_mul (24 : ℝ)).congr_deriv (by ring)
  exact ((h1.fun_mul h2).fun_mul ((ha.fun_add hb).fun_sub hc)).congr_deriv (by unfold bumpPoly4; ring)

def betaBump (u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ 1 then bumpPoly u else 0
def betaBump1 (u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ 1 then bumpPoly1 u else 0
def betaBump2 (u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ 1 then bumpPoly2 u else 0
def betaBump3 (u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ 1 then bumpPoly3 u else 0
def betaBump4 (u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ 1 then bumpPoly4 u else 0

lemma hasDerivAt_betaBump (u : ℝ) : HasDerivAt betaBump (betaBump1 u) u :=
  hasDerivAt_piecewise_Icc hasDerivAt_bumpPoly (by norm_num [bumpPoly]) (by norm_num [bumpPoly])
    (by norm_num [bumpPoly1]) (by norm_num [bumpPoly1]) u

lemma hasDerivAt_betaBump1 (u : ℝ) : HasDerivAt betaBump1 (betaBump2 u) u :=
  hasDerivAt_piecewise_Icc hasDerivAt_bumpPoly1 (by norm_num [bumpPoly1]) (by norm_num [bumpPoly1])
    (by norm_num [bumpPoly2]) (by norm_num [bumpPoly2]) u

lemma hasDerivAt_betaBump2 (u : ℝ) : HasDerivAt betaBump2 (betaBump3 u) u :=
  hasDerivAt_piecewise_Icc hasDerivAt_bumpPoly2 (by norm_num [bumpPoly2]) (by norm_num [bumpPoly2])
    (by norm_num [bumpPoly3]) (by norm_num [bumpPoly3]) u

lemma hasDerivAt_betaBump3 (u : ℝ) : HasDerivAt betaBump3 (betaBump4 u) u :=
  hasDerivAt_piecewise_Icc hasDerivAt_bumpPoly3 (by norm_num [bumpPoly3]) (by norm_num [bumpPoly3])
    (by norm_num [bumpPoly4]) (by norm_num [bumpPoly4]) u

lemma continuous_betaBump4 : Continuous betaBump4 := by
  have hp : Continuous bumpPoly4 := by unfold bumpPoly4; fun_prop
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h0 : x < 0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds h0] with u (hu : u < 0)
    simp [betaBump4, not_le.mpr hu]
  · by_cases h1 : 1 < x
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds h1] with u (hu : 1 < u)
      simp [betaBump4, not_le.mpr hu]
    · by_cases hx0 : x = 0
      · subst hx0
        refine Metric.continuousAt_iff.mpr fun ε hε => ?_
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hp.continuousAt ε hε
        refine ⟨δ, hδ, fun u hu => ?_⟩
        simp only [betaBump4, le_refl, zero_le_one, and_self, ↓reduceIte]
        have hz : bumpPoly4 0 = 0 := by norm_num [bumpPoly4]
        rw [hz]
        split_ifs
        · simpa [hz] using hball hu
        · simpa using hε
      · by_cases hx1 : x = 1
        · subst hx1
          refine Metric.continuousAt_iff.mpr fun ε hε => ?_
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hp.continuousAt ε hε
          refine ⟨δ, hδ, fun u hu => ?_⟩
          simp only [betaBump4, zero_le_one, le_refl, and_self, ↓reduceIte]
          have hz : bumpPoly4 1 = 0 := by norm_num [bumpPoly4]
          rw [hz]
          split_ifs
          · simpa [hz] using hball hu
          · simpa using hε
        · have hx0' : 0 < x := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm hx0)
          have hx1' : x < 1 := lt_of_le_of_ne (not_lt.mp h1) hx1
          refine hp.continuousAt.congr ?_
          filter_upwards [Ioo_mem_nhds hx0' hx1'] with u hu
          simp [betaBump4, hu.1.le, hu.2.le]

lemma contDiff_of_hasDerivAt_succ {f f' : ℝ → ℝ} {n : ℕ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hf' : ContDiff ℝ n f') :
    ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f := by
  rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast]
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun x => (hderiv x).differentiableAt, by simp, ?_⟩
  have heq : deriv f = f' := funext fun x => (hderiv x).deriv
  rw [heq]
  exact hf'

lemma contDiff_betaBump : ContDiff ℝ 4 betaBump := by
  have h4 : ContDiff ℝ (0 : ℕ) betaBump4 := contDiff_zero.mpr continuous_betaBump4
  have h3 : ContDiff ℝ (1 : ℕ) betaBump3 := contDiff_of_hasDerivAt_succ hasDerivAt_betaBump3 h4
  have h2 : ContDiff ℝ (2 : ℕ) betaBump2 := contDiff_of_hasDerivAt_succ hasDerivAt_betaBump2 h3
  have h1 : ContDiff ℝ (3 : ℕ) betaBump1 := contDiff_of_hasDerivAt_succ hasDerivAt_betaBump1 h2
  exact contDiff_of_hasDerivAt_succ hasDerivAt_betaBump h1

lemma betaBump_nonneg (u : ℝ) : 0 ≤ betaBump u := by
  unfold betaBump bumpPoly
  split_ifs with h
  · have h1 : 0 ≤ 1 - u := by linarith [h.2]
    have h2 : 0 ≤ u := h.1
    positivity
  · rfl

lemma betaBump_eq_zero_of_lt {u : ℝ} (hu : u < 0) : betaBump u = 0 := by
  simp [betaBump, not_le.mpr hu]

lemma betaBump_eq_zero_of_gt {u : ℝ} (hu : 1 < u) : betaBump u = 0 := by
  simp [betaBump, not_le.mpr hu]

/-- Degree-11 `C^5` step function transitioning smoothly from `0` on `(-∞, 0]` to `1` on `[1, ∞)`. -/
def chiPoly (u : ℝ) : ℝ :=
  462 * u ^ 6 - 1980 * u ^ 7 + 3465 * u ^ 8 - 3080 * u ^ 9 + 1386 * u ^ 10 - 252 * u ^ 11

lemma hasDerivAt_chiPoly (u : ℝ) : HasDerivAt chiPoly (bumpPoly u) u := by
  have h6 : HasDerivAt (fun x : ℝ => 462 * x ^ 6) (2772 * u ^ 5) u :=
    ((hasDerivAt_pow 6 u).const_mul (462 : ℝ)).congr_deriv (by ring)
  have h7 : HasDerivAt (fun x : ℝ => 1980 * x ^ 7) (13860 * u ^ 6) u :=
    ((hasDerivAt_pow 7 u).const_mul (1980 : ℝ)).congr_deriv (by ring)
  have h8 : HasDerivAt (fun x : ℝ => 3465 * x ^ 8) (27720 * u ^ 7) u :=
    ((hasDerivAt_pow 8 u).const_mul (3465 : ℝ)).congr_deriv (by ring)
  have h9 : HasDerivAt (fun x : ℝ => 3080 * x ^ 9) (27720 * u ^ 8) u :=
    ((hasDerivAt_pow 9 u).const_mul (3080 : ℝ)).congr_deriv (by ring)
  have h10 : HasDerivAt (fun x : ℝ => 1386 * x ^ 10) (13860 * u ^ 9) u :=
    ((hasDerivAt_pow 10 u).const_mul (1386 : ℝ)).congr_deriv (by ring)
  have h11 : HasDerivAt (fun x : ℝ => 252 * x ^ 11) (2772 * u ^ 10) u :=
    ((hasDerivAt_pow 11 u).const_mul (252 : ℝ)).congr_deriv (by ring)
  exact (((((h6.fun_sub h7).fun_add h8).fun_sub h9).fun_add h10).fun_sub h11).congr_deriv
    (by unfold bumpPoly; ring)

def chi (u : ℝ) : ℝ := if u ≤ 0 then 0 else if u ≤ 1 then chiPoly u else 1

lemma chi_of_le_zero {u : ℝ} (hu : u ≤ 0) : chi u = 0 := by
  simp [chi, hu]

lemma chi_of_one_le {u : ℝ} (hu : 1 ≤ u) : chi u = 1 := by
  unfold chi
  by_cases h0 : u ≤ 0
  · linarith
  · simp only [h0, ↓reduceIte]
    by_cases h1 : u ≤ 1
    · have : u = 1 := le_antisymm h1 hu
      subst this; norm_num [chiPoly]
    · simp [h1]

lemma chi_eq_chiPoly {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : chi u = chiPoly u := by
  unfold chi
  by_cases hz : u ≤ 0
  · have : u = 0 := le_antisymm hz h0
    subst this; norm_num [chiPoly]
  · simp [hz, h1]

lemma chi_symm (u : ℝ) : chi (1 - u) = 1 - chi u := by
  by_cases h0 : u ≤ 0
  · rw [chi_of_le_zero h0, chi_of_one_le (by linarith)]; ring
  · by_cases h1 : u ≤ 1
    · rw [chi_eq_chiPoly (by linarith) h1, chi_eq_chiPoly (by linarith) (by linarith)]
      unfold chiPoly; ring
    · rw [chi_of_one_le (by linarith : 1 ≤ u), chi_of_le_zero (by linarith : 1 - u ≤ 0)]; ring

lemma hasDerivAt_chi (u : ℝ) : HasDerivAt chi (betaBump u) u := by
  by_cases hlt0 : u < 0
  · have hev : chi =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt0] with t (ht : t < 0)
      exact chi_of_le_zero ht.le
    rw [betaBump_eq_zero_of_lt hlt0]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt1 : 1 < u
    · have hev : chi =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt1] with t (ht : 1 < t)
        exact chi_of_one_le ht.le
      rw [betaBump_eq_zero_of_gt hgt1]
      exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev
    · by_cases h0 : u = 0
      · subst h0
        have hb0 : betaBump 0 = 0 := by simp [betaBump, bumpPoly]
        rw [hb0, hasDerivAt_iff_tendsto_slope_zero]
        have hp := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_chiPoly 0)
        have hcp0 : chiPoly 0 = 0 := by norm_num [chiPoly]
        have hbp0 : bumpPoly 0 = 0 := by norm_num [bumpPoly]
        rw [hcp0, hbp0] at hp
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        have h_ev := Metric.tendsto_nhds.mp hp ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev ⊢
        obtain ⟨δ, hδ, hball⟩ := h_ev
        refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht ht0 => ?_⟩
        have htd : |t| < δ := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_left _ _)
        have ht1 : |t| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_right _ _)
        rw [zero_add, chi_of_le_zero le_rfl, sub_zero, smul_eq_mul]
        by_cases htl : 0 ≤ t
        · rw [chi_eq_chiPoly htl (by linarith [(abs_lt.mp ht1).2])]
          have hres := hball (by simpa [Real.dist_eq] using htd) ht0
          simpa [sub_zero, smul_eq_mul] using hres
        · rw [chi_of_le_zero (not_le.mp htl).le, mul_zero, dist_self]
          exact hε
      · by_cases h1 : u = 1
        · subst h1
          have hb1 : betaBump 1 = 0 := by simp [betaBump, bumpPoly]
          rw [hb1, hasDerivAt_iff_tendsto_slope_zero]
          have hp := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_chiPoly 1)
          have hcp1 : chiPoly 1 = 1 := by norm_num [chiPoly]
          have hbp1 : bumpPoly 1 = 0 := by norm_num [bumpPoly]
          rw [hcp1, hbp1] at hp
          refine Metric.tendsto_nhds.mpr fun ε hε => ?_
          have h_ev := Metric.tendsto_nhds.mp hp ε hε
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev ⊢
          obtain ⟨δ, hδ, hball⟩ := h_ev
          refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht ht0 => ?_⟩
          have htd : |t| < δ := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_left _ _)
          have ht1 : |t| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_right _ _)
          rw [chi_of_one_le le_rfl, smul_eq_mul]
          by_cases htl : 1 + t ≤ 1
          · rw [chi_eq_chiPoly (by linarith [(abs_lt.mp ht1).1]) htl]
            have hres := hball (by simpa [Real.dist_eq] using htd) ht0
            simpa [smul_eq_mul] using hres
          · rw [chi_of_one_le (not_le.mp htl).le, sub_self, mul_zero, dist_self]
            exact hε
        · have hu0 : 0 < u := lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm h0)
          have hu1 : u < 1 := lt_of_le_of_ne (not_lt.mp hgt1) h1
          have hev : chi =ᶠ[𝓝 u] chiPoly := by
            filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht
            exact chi_eq_chiPoly ht.1.le ht.2.le
          have hb : betaBump u = bumpPoly u := by simp [betaBump, hu0.le, hu1.le]
          rw [hb]
          exact (hasDerivAt_chiPoly u).congr_of_eventuallyEq hev

lemma contDiff_chi : ContDiff ℝ 5 chi :=
  contDiff_of_hasDerivAt_succ hasDerivAt_chi contDiff_betaBump

lemma chi_mono : Monotone chi :=
  monotone_of_deriv_nonneg (fun u => (hasDerivAt_chi u).differentiableAt)
    (fun u => by rw [(hasDerivAt_chi u).deriv]; exact betaBump_nonneg u)

lemma chi_mem_Icc (u : ℝ) : 0 ≤ chi u ∧ chi u ≤ 1 := by
  constructor
  · by_cases h : u ≤ 0
    · rw [chi_of_le_zero h]
    · rw [← chi_of_le_zero le_rfl]; exact chi_mono (not_le.mp h).le
  · by_cases h : 1 ≤ u
    · rw [chi_of_one_le h]
    · rw [← chi_of_one_le le_rfl]; exact chi_mono (not_le.mp h).le

lemma integral_betaBump : ∫ u in (0 : ℝ)..1, betaBump u = 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_chi u)
    (contDiff_betaBump.continuous.intervalIntegrable 0 1)
  rw [chi_of_one_le le_rfl, chi_of_le_zero le_rfl, sub_zero] at h
  exact h

/- ### Section 2: Elementary oscillatory integral and IBP bounds -/

/-- First-derivative oscillatory bound for `C^2` phases with monotone derivative bounded away from 0. -/
lemma norm_integral_e_le_of_deriv_ge {a b M : ℝ} (hab : a ≤ b) (hM : 0 < M)
    {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ : ∀ t ∈ uIcc a b, HasDerivAt ψ (ψ' t) t)
    (hψ' : ∀ t ∈ uIcc a b, HasDerivAt ψ' (ψ'' t) t)
    (hψ''c : ContinuousOn ψ'' (uIcc a b))
    (hsign : (∀ t ∈ Icc a b, 0 ≤ ψ'' t) ∨ (∀ t ∈ Icc a b, ψ'' t ≤ 0))
    (hbd : ∀ t ∈ Icc a b, M ≤ |ψ' t|) :
    ‖∫ t in a..b, e (ψ t)‖ ≤ 2 / (Real.pi * M) := by
  have hne : ∀ t ∈ uIcc a b, ψ' t ≠ 0 := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have := hbd t ht
    intro h0; rw [h0, abs_zero] at this; linarith
  have hneC : ∀ t ∈ uIcc a b, (2 * Real.pi * Complex.I * (ψ' t : ℂ)) ≠ 0 := by
    intro t ht
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (hne t ht)
  let F : ℝ → ℂ := fun t => e (ψ t) / (2 * Real.pi * Complex.I * (ψ' t : ℂ))
  let R : ℝ → ℂ := fun t =>
    e (ψ t) * ((ψ'' t : ℂ) / (2 * Real.pi * Complex.I * (ψ' t : ℂ) ^ 2))
  have hF_deriv : ∀ t ∈ uIcc a b, HasDerivAt F (e (ψ t) - R t) t := by
    intro t ht
    have hnum : HasDerivAt (fun s => e (ψ s)) (2 * Real.pi * Complex.I * (ψ' t : ℂ) * e (ψ t)) t :=
      hasDerivAt_e_comp (hψ t ht)
    have hden : HasDerivAt (fun s => 2 * Real.pi * Complex.I * (ψ' s : ℂ))
        (2 * Real.pi * Complex.I * (ψ'' t : ℂ)) t := by
      simpa using ((hψ' t ht).ofReal_comp).const_mul (2 * Real.pi * Complex.I)
    have hq := hnum.fun_div hden (hneC t ht)
    refine hq.congr_deriv ?_
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hpt : (ψ' t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne t ht)
    dsimp only [R]
    field_simp [hpi, hpt]
  have hψc : ContinuousOn ψ (uIcc a b) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hψ'c : ContinuousOn ψ' (uIcc a b) := fun t ht => (hψ' t ht).continuousAt.continuousWithinAt
  have he_int : IntervalIntegrable (fun t => e (ψ t)) volume a b :=
    (continuous_e.comp_continuousOn hψc).intervalIntegrable
  have hR_cont : ContinuousOn R (uIcc a b) := by
    refine (continuous_e.comp_continuousOn hψc).mul ?_
    refine (Complex.continuous_ofReal.comp_continuousOn hψ''c).div ?_ ?_
    · exact continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hψ'c).pow 2)
    · intro t ht
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hne t ht)))
  have hR_int : IntervalIntegrable R volume a b := hR_cont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (he_int.sub hR_int)
  rw [intervalIntegral.integral_sub he_int hR_int] at hFTC
  have heq : ∫ t in a..b, e (ψ t) = (F b - F a) + ∫ t in a..b, R t := by
    linear_combination hFTC
  have hF_bd : ∀ t ∈ Icc a b, ‖F t‖ ≤ 1 / (2 * Real.pi * M) := by
    intro t ht
    dsimp [F]
    rw [norm_div, norm_e, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Real.norm_eq_abs]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have hM' := hbd t ht
    have hden_pos : 0 < 2 * Real.pi * M := by positivity
    exact one_div_le_one_div_of_le hden_pos (by nlinarith [Real.pi_pos])
  have hR_norm : ∀ t ∈ Icc a b, ‖R t‖ = |ψ'' t| / (2 * Real.pi * (ψ' t) ^ 2) := by
    intro t ht
    dsimp [R]
    rw [norm_mul, norm_e, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Real.norm_eq_abs, sq_abs]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
  have hinv_int : ∫ t in a..b, |ψ'' t| / (ψ' t) ^ 2 ≤ 2 / M := by
    have hderiv_inv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s => -(ψ' s)⁻¹) (ψ'' t / (ψ' t) ^ 2) t := by
      intro t ht
      exact ((hψ' t ht).inv (hne t ht)).neg.congr_deriv (by ring)
    have hcont_q : ContinuousOn (fun t => ψ'' t / (ψ' t) ^ 2) (uIcc a b) :=
      hψ''c.div (hψ'c.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht))
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hcont_q.intervalIntegrable
    rcases hsign with hpos | hneg
    · have hcongr : ∫ t in a..b, |ψ'' t| / (ψ' t) ^ 2 = ∫ t in a..b, ψ'' t / (ψ' t) ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hab] at ht
        rw [abs_of_nonneg (hpos t ht)]
      rw [hcongr, hftc2]
      have ha : |(ψ' a)⁻¹| ≤ M⁻¹ := by
        rw [abs_inv]; exact inv_anti₀ hM (hbd a ⟨le_rfl, hab⟩)
      have hb : |(ψ' b)⁻¹| ≤ M⁻¹ := by
        rw [abs_inv]; exact inv_anti₀ hM (hbd b ⟨hab, le_rfl⟩)
      have h1 : -(ψ' b)⁻¹ - -(ψ' a)⁻¹ ≤ |-(ψ' b)⁻¹| + |(ψ' a)⁻¹| := by
        have := le_abs_self (-(ψ' b)⁻¹)
        have := le_abs_self (ψ' a)⁻¹
        linarith
      rw [abs_neg] at h1
      have h2 : M⁻¹ + M⁻¹ = 2 / M := by ring
      linarith
    · have hcongr : ∫ t in a..b, |ψ'' t| / (ψ' t) ^ 2 = -(∫ t in a..b, ψ'' t / (ψ' t) ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hab] at ht
        rw [abs_of_nonpos (hneg t ht), neg_div]
      rw [hcongr, hftc2]
      have ha : |(ψ' a)⁻¹| ≤ M⁻¹ := by
        rw [abs_inv]; exact inv_anti₀ hM (hbd a ⟨le_rfl, hab⟩)
      have hb : |(ψ' b)⁻¹| ≤ M⁻¹ := by
        rw [abs_inv]; exact inv_anti₀ hM (hbd b ⟨hab, le_rfl⟩)
      have h1 : -(-(ψ' b)⁻¹ - -(ψ' a)⁻¹) ≤ |(ψ' b)⁻¹| + |-(ψ' a)⁻¹| := by
        have := le_abs_self (ψ' b)⁻¹
        have := le_abs_self (-(ψ' a)⁻¹)
        linarith
      rw [abs_neg] at h1
      have h2 : M⁻¹ + M⁻¹ = 2 / M := by ring
      linarith
  have hR_le : ‖∫ t in a..b, R t‖ ≤ 1 / (Real.pi * M) := by
    calc ‖∫ t in a..b, R t‖
        ≤ ∫ t in a..b, ‖R t‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ t in a..b, |ψ'' t| / (2 * Real.pi * (ψ' t) ^ 2) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hab] at ht
          exact hR_norm t ht
      _ = (1 / (2 * Real.pi)) * ∫ t in a..b, |ψ'' t| / (ψ' t) ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => by ring
      _ ≤ (1 / (2 * Real.pi)) * (2 / M) := by
          exact mul_le_mul_of_nonneg_left hinv_int (by positivity)
      _ = 1 / (Real.pi * M) := by field_simp [Real.pi_ne_zero, hM.ne']
  calc ‖∫ t in a..b, e (ψ t)‖
      = ‖(F b - F a) + ∫ t in a..b, R t‖ := by rw [heq]
    _ ≤ ‖F b - F a‖ + ‖∫ t in a..b, R t‖ := norm_add_le _ _
    _ ≤ (‖F b‖ + ‖F a‖) + 1 / (Real.pi * M) := by
        have := norm_sub_le (F b) (F a); linarith
    _ ≤ (1 / (2 * Real.pi * M) + 1 / (2 * Real.pi * M)) + 1 / (Real.pi * M) := by
        linarith [hF_bd b ⟨hab, le_rfl⟩, hF_bd a ⟨le_rfl, hab⟩]
    _ = 2 / (Real.pi * M) := by field_simp [Real.pi_ne_zero, hM.ne']; ring

/-- Van der Corput second-derivative lemma: if `|ψ''| ≥ λ > 0` with constant sign on `[a, b]`,
then `‖∫_a^b e(ψ(t)) dt‖ ≤ 4 / √λ`. -/
lemma van_der_corput_second {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    {ψ ψ' ψ'' : ℝ → ℝ}
    (hψ : ∀ t ∈ uIcc a b, HasDerivAt ψ (ψ' t) t)
    (hψ' : ∀ t ∈ uIcc a b, HasDerivAt ψ' (ψ'' t) t)
    (hψ''c : ContinuousOn ψ'' (uIcc a b))
    (hbd : (∀ t ∈ Icc a b, lam ≤ ψ'' t) ∨ (∀ t ∈ Icc a b, ψ'' t ≤ -lam)) :
    ‖∫ t in a..b, e (ψ t)‖ ≤ 4 / Real.sqrt lam := by
  suffices hpos : ∀ {ψ ψ' ψ'' : ℝ → ℝ},
      (∀ t ∈ uIcc a b, HasDerivAt ψ (ψ' t) t) →
      (∀ t ∈ uIcc a b, HasDerivAt ψ' (ψ'' t) t) →
      ContinuousOn ψ'' (uIcc a b) →
      (∀ t ∈ Icc a b, lam ≤ ψ'' t) →
      ‖∫ t in a..b, e (ψ t)‖ ≤ 4 / Real.sqrt lam by
    rcases hbd with h | h
    · exact hpos hψ hψ' hψ''c h
    · have hconj : ‖∫ t in a..b, e (ψ t)‖ = ‖∫ t in a..b, e (-ψ t)‖ := by
        have heq : (∫ t in a..b, e (-ψ t)) = starRingEnd ℂ (∫ t in a..b, e (ψ t)) := by
          simp_rw [e_neg]
          have hψc0 : ContinuousOn ψ (uIcc a b) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
          exact intervalIntegral_conj (continuous_e.comp_continuousOn hψc0).intervalIntegrable
        rw [heq, RCLike.norm_conj]
      rw [hconj]
      exact hpos (fun t ht => (hψ t ht).neg) (fun t ht => (hψ' t ht).neg) hψ''c.neg
        (fun t ht => by linarith [h t ht])
  intro ψ ψ' ψ'' hψ hψ' hψ''c hge
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hψc : ContinuousOn ψ (uIcc a b) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hψ'c : ContinuousOn ψ' (uIcc a b) := fun t ht => (hψ' t ht).continuousAt.continuousWithinAt
  have he_int : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → IntervalIntegrable (fun t => e (ψ t)) volume x y := by
    intro x y hx hy
    refine (continuous_e.comp_continuousOn (hψc.mono ?_)).intervalIntegrable
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hx hy
  have hstrict : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → lam * (y - x) ≤ ψ' y - ψ' x := by
    intro x hx y hy hxy
    have hsub : uIcc x y ⊆ uIcc a b := by
      rw [uIcc_of_le hxy, uIcc_of_le hab]; exact Icc_subset_Icc hx.1 hy.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hψ' t (hsub ht)) ((hψ''c.mono hsub).intervalIntegrable)
    rw [← hftc]
    calc lam * (y - x) = ∫ _ in x..y, lam := by simp [mul_comm]
      _ ≤ ∫ t in x..y, ψ'' t := by
          refine intervalIntegral.integral_mono_on hxy intervalIntegrable_const
            ((hψ''c.mono hsub).intervalIntegrable) fun t ht => ?_
          exact hge t ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
  have hpi_gt : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hconst_le : 2 / (Real.pi * Real.sqrt lam) ≤ 1 / Real.sqrt lam := by
    have h1 : 2 / (Real.pi * Real.sqrt lam) = (2 / Real.pi) / Real.sqrt lam := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right ((div_le_one Real.pi_pos).mpr (by linarith)) hsq_pos.le
  have hone_le_four : 1 / Real.sqrt lam ≤ 4 / Real.sqrt lam :=
    div_le_div_of_nonneg_right (by norm_num) hsq_pos.le
  by_cases ha_hi : Real.sqrt lam ≤ ψ' a
  · have hbd' : ∀ t ∈ Icc a b, Real.sqrt lam ≤ |ψ' t| := by
      intro t ht
      have h1 := hstrict a ⟨le_rfl, hab⟩ t ht ht.1
      have h2 : 0 ≤ lam * (t - a) := mul_nonneg hlam.le (sub_nonneg.mpr ht.1)
      have h3 : Real.sqrt lam ≤ ψ' t := by linarith
      exact h3.trans (le_abs_self _)
    have h := norm_integral_e_le_of_deriv_ge hab hsq_pos hψ hψ' hψ''c
      (Or.inl fun t ht => le_trans hlam.le (hge t ht)) hbd'
    linarith
  by_cases hb_lo : ψ' b ≤ -Real.sqrt lam
  · have hbd' : ∀ t ∈ Icc a b, Real.sqrt lam ≤ |ψ' t| := by
      intro t ht
      have h1 := hstrict t ht b ⟨hab, le_rfl⟩ ht.2
      have h2 : 0 ≤ lam * (b - t) := mul_nonneg hlam.le (sub_nonneg.mpr ht.2)
      have h3 : ψ' t ≤ -Real.sqrt lam := by linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h := norm_integral_e_le_of_deriv_ge hab hsq_pos hψ hψ' hψ''c
      (Or.inl fun t ht => le_trans hlam.le (hge t ht)) hbd'
    linarith
  push Not at ha_hi hb_lo
  have hψ'c_Icc : ContinuousOn ψ' (Icc a b) := by rwa [← uIcc_of_le hab]
  have hex_c1 : ∃ c₁ ∈ Icc a b,
      (c₁ = a ∨ ∀ t ∈ Icc a c₁, ψ' t ≤ -Real.sqrt lam) ∧ -Real.sqrt lam ≤ ψ' c₁ := by
    by_cases ha_lo : ψ' a ≤ -Real.sqrt lam
    · have hmem : -Real.sqrt lam ∈ Icc (ψ' a) (ψ' b) := ⟨ha_lo, hb_lo.le⟩
      obtain ⟨c₁, hc₁, hval⟩ := intermediate_value_Icc hab hψ'c_Icc hmem
      refine ⟨c₁, hc₁, Or.inr fun t ht => ?_, by linarith⟩
      have := hstrict t ⟨ht.1, le_trans ht.2 hc₁.2⟩ c₁ hc₁ ht.2
      have : 0 ≤ lam * (c₁ - t) := mul_nonneg hlam.le (sub_nonneg.mpr ht.2)
      linarith
    · push Not at ha_lo
      exact ⟨a, ⟨le_rfl, hab⟩, Or.inl rfl, ha_lo.le⟩
  have hex_c2 : ∃ c₂ ∈ Icc a b,
      (c₂ = b ∨ ∀ t ∈ Icc c₂ b, Real.sqrt lam ≤ ψ' t) ∧ ψ' c₂ ≤ Real.sqrt lam := by
    by_cases hb_hi : Real.sqrt lam ≤ ψ' b
    · have hmem : Real.sqrt lam ∈ Icc (ψ' a) (ψ' b) := ⟨ha_hi.le, hb_hi⟩
      obtain ⟨c₂, hc₂, hval⟩ := intermediate_value_Icc hab hψ'c_Icc hmem
      refine ⟨c₂, hc₂, Or.inr fun t ht => ?_, by linarith⟩
      have := hstrict c₂ hc₂ t ⟨le_trans hc₂.1 ht.1, ht.2⟩ ht.1
      have : 0 ≤ lam * (t - c₂) := mul_nonneg hlam.le (sub_nonneg.mpr ht.1)
      linarith
    · push Not at hb_hi
      exact ⟨b, ⟨hab, le_rfl⟩, Or.inl rfl, hb_hi.le⟩
  obtain ⟨c₁, hc₁, hc₁_le, hc₁_ge⟩ := hex_c1
  obtain ⟨c₂, hc₂, hc₂_ge, hc₂_le⟩ := hex_c2
  have hc12 : c₁ ≤ c₂ := by
    rcases hc₁_le with rfl | hc₁_le'
    · exact hc₂.1
    · rcases hc₂_ge with rfl | hc₂_ge'
      · exact hc₁.2
      · by_contra hgt
        push Not at hgt
        have h1 := hstrict c₂ hc₂ c₁ hc₁ hgt.le
        have h2 : 0 < lam * (c₁ - c₂) := mul_pos hlam (sub_pos.mpr hgt)
        have h3 : ψ' c₁ ≤ -Real.sqrt lam := hc₁_le' c₁ ⟨hc₁.1, le_rfl⟩
        have h4 : Real.sqrt lam ≤ ψ' c₂ := hc₂_ge' c₂ ⟨le_rfl, hc₂.2⟩
        linarith
  have hmid_len : c₂ - c₁ ≤ 2 / Real.sqrt lam := by
    have h1 := hstrict c₁ hc₁ c₂ hc₂ hc12
    have h2 : lam * (c₂ - c₁) ≤ 2 * Real.sqrt lam := by linarith
    have h3 : c₂ - c₁ ≤ 2 * Real.sqrt lam / lam := (le_div_iff₀' hlam).mpr h2
    have h4 : 2 * Real.sqrt lam / lam = 2 / Real.sqrt lam := by
      have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
      rw [div_eq_div_iff hlam.ne' hsq_pos.ne']
      linarith [hsq]
    linarith
  have hsplit : ∫ t in a..b, e (ψ t) =
      ((∫ t in a..c₁, e (ψ t)) + (∫ t in c₁..c₂, e (ψ t))) + (∫ t in c₂..b, e (ψ t)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (he_int a c₁ ⟨le_rfl, hab⟩ hc₁) (he_int c₁ c₂ hc₁ hc₂),
      intervalIntegral.integral_add_adjacent_intervals
      (he_int a c₂ ⟨le_rfl, hab⟩ hc₂) (he_int c₂ b hc₂ ⟨hab, le_rfl⟩)]
  have hI1 : ‖∫ t in a..c₁, e (ψ t)‖ ≤ 1 / Real.sqrt lam := by
    rcases hc₁_le with rfl | hc₁_le'
    · rw [intervalIntegral.integral_same, norm_zero]; positivity
    · have hsub : uIcc a c₁ ⊆ uIcc a b := by
        rw [uIcc_of_le hc₁.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hc₁.2
      have h := norm_integral_e_le_of_deriv_ge hc₁.1 hsq_pos
        (fun t ht => hψ t (hsub ht)) (fun t ht => hψ' t (hsub ht)) (hψ''c.mono hsub)
        (Or.inl fun t ht => le_trans hlam.le (hge t ⟨ht.1, le_trans ht.2 hc₁.2⟩))
        (fun t ht => by
          have hle := hc₁_le' t ht
          rw [abs_of_nonpos (by linarith)]; linarith)
      linarith
  have hI2 : ‖∫ t in c₁..c₂, e (ψ t)‖ ≤ 2 / Real.sqrt lam := by
    calc ‖∫ t in c₁..c₂, e (ψ t)‖
        ≤ ∫ t in c₁..c₂, ‖e (ψ t)‖ := intervalIntegral.norm_integral_le_integral_norm hc12
      _ = c₂ - c₁ := by simp [norm_e]
      _ ≤ 2 / Real.sqrt lam := hmid_len
  have hI3 : ‖∫ t in c₂..b, e (ψ t)‖ ≤ 1 / Real.sqrt lam := by
    rcases hc₂_ge with rfl | hc₂_ge'
    · rw [intervalIntegral.integral_same, norm_zero]; positivity
    · have hsub : uIcc c₂ b ⊆ uIcc a b := by
        rw [uIcc_of_le hc₂.2, uIcc_of_le hab]; exact Icc_subset_Icc hc₂.1 le_rfl
      have h := norm_integral_e_le_of_deriv_ge hc₂.2 hsq_pos
        (fun t ht => hψ t (hsub ht)) (fun t ht => hψ' t (hsub ht)) (hψ''c.mono hsub)
        (Or.inl fun t ht => le_trans hlam.le (hge t ⟨le_trans hc₂.1 ht.1, ht.2⟩))
        (fun t ht => (hc₂_ge' t ht).trans (le_abs_self _))
      linarith
  calc ‖∫ t in a..b, e (ψ t)‖
      = ‖((∫ t in a..c₁, e (ψ t)) + (∫ t in c₁..c₂, e (ψ t))) + (∫ t in c₂..b, e (ψ t))‖ := by
          rw [hsplit]
    _ ≤ ‖(∫ t in a..c₁, e (ψ t)) + (∫ t in c₁..c₂, e (ψ t))‖ + ‖∫ t in c₂..b, e (ψ t)‖ :=
          norm_add_le _ _
    _ ≤ ‖∫ t in a..c₁, e (ψ t)‖ + ‖∫ t in c₁..c₂, e (ψ t)‖ + ‖∫ t in c₂..b, e (ψ t)‖ := by
          linarith [norm_add_le (∫ t in a..c₁, e (ψ t)) (∫ t in c₁..c₂, e (ψ t))]
    _ ≤ 1 / Real.sqrt lam + 2 / Real.sqrt lam + 1 / Real.sqrt lam := by linarith
    _ = 4 / Real.sqrt lam := by ring

/-- Integration by parts with an antiderivative: extends oscillatory bounds to `C^1` real amplitudes. -/
lemma norm_integral_mul_le_of_primitive {a b E : ℝ} (hab : a ≤ b) (_hE : 0 ≤ E)
    {A A' : ℝ → ℝ} {g : ℝ → ℂ}
    (hA : ∀ t ∈ uIcc a b, HasDerivAt A (A' t) t)
    (hA'c : ContinuousOn A' (uIcc a b))
    (hg : Continuous g)
    (hgE : ∀ x ∈ Icc a b, ‖∫ t in a..x, g t‖ ≤ E) :
    ‖∫ t in a..b, (A t : ℂ) * g t‖ ≤ (|A b| + ∫ t in a..b, |A' t|) * E := by
  let G : ℝ → ℂ := fun x => ∫ t in a..x, g t
  have hG_deriv : ∀ t, HasDerivAt G (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  have hAc : ContinuousOn A (uIcc a b) := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  have hprod : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => (A s : ℂ) * G s) ((A' t : ℂ) * G t + (A t : ℂ) * g t) t :=
    fun t ht => ((hA t ht).ofReal_comp).mul (hG_deriv t)
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG_deriv t).continuousAt
  have hint1 : IntervalIntegrable (fun t => (A' t : ℂ) * G t) volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn hA'c).mul hGc.continuousOn).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t => (A t : ℂ) * g t) volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn hAc).mul hg.continuousOn).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hFTC
  have hGa : G a = 0 := intervalIntegral.integral_same
  have heq : ∫ t in a..b, (A t : ℂ) * g t = (A b : ℂ) * G b - ∫ t in a..b, (A' t : ℂ) * G t := by
    rw [hGa, mul_zero, sub_zero] at hFTC
    linear_combination hFTC
  rw [heq]
  have hterm1 : ‖(A b : ℂ) * G b‖ ≤ |A b| * E := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hgE b ⟨hab, le_rfl⟩) (abs_nonneg _)
  have hterm2 : ‖∫ t in a..b, (A' t : ℂ) * G t‖ ≤ (∫ t in a..b, |A' t|) * E := by
    calc ‖∫ t in a..b, (A' t : ℂ) * G t‖
        ≤ ∫ t in a..b, ‖(A' t : ℂ) * G t‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, |A' t| * E := by
          refine intervalIntegral.integral_mono_on hab hint1.norm
            ((hA'c.abs.mul continuousOn_const).intervalIntegrable) fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hgE t ht) (abs_nonneg _)
      _ = (∫ t in a..b, |A' t|) * E := intervalIntegral.integral_mul_const E _
  calc ‖(A b : ℂ) * G b - ∫ t in a..b, (A' t : ℂ) * G t‖
      ≤ ‖(A b : ℂ) * G b‖ + ‖∫ t in a..b, (A' t : ℂ) * G t‖ := norm_sub_le _ _
    _ ≤ |A b| * E + (∫ t in a..b, |A' t|) * E := add_le_add hterm1 hterm2
    _ = (|A b| + ∫ t in a..b, |A' t|) * E := by ring

/-- One step of periodic oscillatory integration by parts on `[0, 1]`. -/
lemma periodic_ibp_osc {f : ℝ → ℂ} {ψ : ℝ → ℝ}
    (hf1 : ContDiff ℝ 1 f) (hf_per : Function.Periodic f 1)
    (hψ2 : ContDiff ℝ 2 ψ) (hψ'_per : Function.Periodic (deriv ψ) 1)
    (he_per : Function.Periodic (fun t => e (ψ t)) 1)
    (hne : ∀ t, deriv ψ t ≠ 0) :
    ∫ t in (0 : ℝ)..1, f t * e (ψ t) =
      -∫ t in (0 : ℝ)..1,
        deriv (fun s => f s * ((2 * Real.pi * Complex.I)⁻¹ * (((deriv ψ s)⁻¹ : ℝ) : ℂ))) t *
          e (ψ t) := by
  let g : ℝ → ℂ := fun s => f s * ((2 * Real.pi * Complex.I)⁻¹ * (((deriv ψ s)⁻¹ : ℝ) : ℂ))
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hψ'1 : ContDiff ℝ 1 (deriv ψ) := by
    have h2' : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) ψ := by simpa using hψ2
    rw [show ((1 + 1 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast] at h2'
    simpa using (contDiff_succ_iff_deriv.mp h2').2.2
  have hinv1 : ContDiff ℝ 1 (fun s : ℝ => (deriv ψ s)⁻¹) := hψ'1.inv hne
  have hg1 : ContDiff ℝ 1 g :=
    hf1.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hinv1))
  have hprod : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => g s * e (ψ s))
        (deriv g t * e (ψ t) + f t * e (ψ t)) t := by
    intro t _
    have hgd : HasDerivAt g (deriv g t) t := (hg1.differentiable (by norm_num) t).hasDerivAt
    have hψd : HasDerivAt ψ (deriv ψ t) t := (hψ2.differentiable (by norm_num) t).hasDerivAt
    have hed : HasDerivAt (fun s => e (ψ s))
        (2 * Real.pi * Complex.I * ((deriv ψ t : ℝ) : ℂ) * e (ψ t)) t :=
      hasDerivAt_e_comp hψd
    have hm := hgd.fun_mul hed
    have hmul_eq : g t * (2 * Real.pi * Complex.I * ((deriv ψ t : ℝ) : ℂ) * e (ψ t)) = f t * e (ψ t) := by
      have hpt : ((deriv ψ t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne t)
      have hinv_cancel : (((deriv ψ t)⁻¹ : ℝ) : ℂ) * ((deriv ψ t : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hne t), Complex.ofReal_one]
      calc g t * (2 * Real.pi * Complex.I * ((deriv ψ t : ℝ) : ℂ) * e (ψ t))
          = f t * ((2 * Real.pi * Complex.I)⁻¹ * (2 * Real.pi * Complex.I)) *
              ((((deriv ψ t)⁻¹ : ℝ) : ℂ) * ((deriv ψ t : ℝ) : ℂ)) * e (ψ t) := by
            dsimp only [g]; ring
        _ = f t * 1 * 1 * e (ψ t) := by rw [inv_mul_cancel₀ hpi, hinv_cancel]
        _ = f t * e (ψ t) := by ring
    exact hm.congr_deriv (by rw [hmul_eq])
  have hint1 : IntervalIntegrable (fun t => deriv g t * e (ψ t)) volume 0 1 := by
    have hcont : Continuous (fun t => deriv g t * e (ψ t)) :=
      (hg1.continuous_deriv (by norm_num)).mul (continuous_e.comp hψ2.continuous)
    exact hcont.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t => f t * e (ψ t)) volume 0 1 :=
    (hf1.continuous.mul (continuous_e.comp hψ2.continuous)).intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hFTC
  have hper_g : g 1 = g 0 := by
    dsimp [g]
    have h1 : f 1 = f 0 := by simpa using hf_per 0
    have h2 : deriv ψ 1 = deriv ψ 0 := by simpa using hψ'_per 0
    rw [h1, h2]
  have hper_e : e (ψ 1) = e (ψ 0) := by simpa using he_per 0
  rw [hper_g, hper_e, sub_self] at hFTC
  linear_combination hFTC

/-- Real periodic oscillatory IBP operator: `T_ψ(g) = (g / ψ')'`. -/
def realIbpStep (ψ g : ℝ → ℝ) : ℝ → ℝ := fun t => deriv (fun s => g s * (deriv ψ s)⁻¹) t

lemma periodic_deriv {f : ℝ → ℝ} (hf : Function.Periodic f 1) : Function.Periodic (deriv f) 1 := by
  intro t
  have hcomp : deriv (fun s => f (s + 1)) t = deriv f (t + 1) := by
    have := deriv_comp_add_const (f := f) (1 : ℝ) t
    simpa using this
  rw [← hcomp]
  congr 1
  ext s
  exact hf s

lemma periodic_realIbpStep {ψ g : ℝ → ℝ} (hg : Function.Periodic g 1)
    (hψ' : Function.Periodic (deriv ψ) 1) : Function.Periodic (realIbpStep ψ g) 1 := by
  refine periodic_deriv fun s => ?_
  rw [hg s, hψ' s]

lemma contDiff_realIbpStep {ψ g : ℝ → ℝ} {k : ℕ}
    (hg : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g)
    (hψ : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) ψ)
    (hne : ∀ t, deriv ψ t ≠ 0) :
    ContDiff ℝ (k : WithTop ℕ∞) (realIbpStep ψ g) := by
  have hψ' : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv ψ) := by
    have h' : ContDiff ℝ (((k + 1 : ℕ) : WithTop ℕ∞) + 1) ψ := by
      convert hψ using 1; norm_cast
    exact (contDiff_succ_iff_deriv.mp h').2.2
  have hprod : ContDiff ℝ (((k : ℕ) : WithTop ℕ∞) + 1) (fun s => g s * (deriv ψ s)⁻¹) := by
    have h1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun s => g s * (deriv ψ s)⁻¹) :=
      hg.mul (hψ'.inv hne)
    convert h1 using 1; norm_cast
  exact (contDiff_succ_iff_deriv.mp hprod).2.2

lemma periodic_ibp_real_step {g ψ : ℝ → ℝ}
    (hg1 : ContDiff ℝ 1 g) (hg_per : Function.Periodic g 1)
    (hψ2 : ContDiff ℝ 2 ψ) (hψ'_per : Function.Periodic (deriv ψ) 1)
    (he_per : Function.Periodic (fun t => e (ψ t)) 1)
    (hne : ∀ t, deriv ψ t ≠ 0) :
    ∫ t in (0 : ℝ)..1, (g t : ℂ) * e (ψ t) =
      -(2 * Real.pi * Complex.I)⁻¹ * ∫ t in (0 : ℝ)..1, (realIbpStep ψ g t : ℂ) * e (ψ t) := by
  have hfc : ContDiff ℝ 1 (fun t : ℝ => (g t : ℂ)) := Complex.ofRealCLM.contDiff.comp hg1
  have hf_per : Function.Periodic (fun t : ℝ => (g t : ℂ)) 1 := fun t => by simp [hg_per t]
  have h := periodic_ibp_osc hfc hf_per hψ2 hψ'_per he_per hne
  rw [h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hψ'1 : ContDiff ℝ 1 (deriv ψ) := by
    have h2' : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) ψ := by simpa using hψ2
    rw [show ((1 + 1 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast] at h2'
    simpa using (contDiff_succ_iff_deriv.mp h2').2.2
  have hreal_diff : HasDerivAt (fun s => g s * (deriv ψ s)⁻¹) (realIbpStep ψ g t) t :=
    ((hg1.mul (hψ'1.inv hne)).differentiable (by norm_num) t).hasDerivAt
  have hcmul : HasDerivAt (fun s : ℝ => (g s : ℂ) * ((2 * Real.pi * Complex.I)⁻¹ * (((deriv ψ s)⁻¹ : ℝ) : ℂ)))
      ((2 * Real.pi * Complex.I)⁻¹ * (realIbpStep ψ g t : ℂ)) t := by
    have h0 := (hreal_diff.ofReal_comp).const_mul (2 * Real.pi * Complex.I)⁻¹
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    push_cast; ring
  rw [hcmul.deriv]
  ring

/-- Four-fold real periodic IBP bound: `‖∫_0^1 A(t) e(ψ(t)) dt‖ ≤ ∫_0^1 |T_ψ^4 A(t)| dt`. -/
lemma periodic_ibp_four_le {A ψ : ℝ → ℝ}
    (hA4 : ContDiff ℝ 4 A) (hA_per : Function.Periodic A 1)
    (hψ5 : ContDiff ℝ 5 ψ) (hψ'_per : Function.Periodic (deriv ψ) 1)
    (he_per : Function.Periodic (fun t => e (ψ t)) 1)
    (hne : ∀ t, deriv ψ t ≠ 0) :
    ‖∫ t in (0 : ℝ)..1, (A t : ℂ) * e (ψ t)‖ ≤
      ∫ t in (0 : ℝ)..1, |(realIbpStep ψ)^[4] A t| := by
  let g1 := realIbpStep ψ A
  let g2 := realIbpStep ψ g1
  let g3 := realIbpStep ψ g2
  let g4 := realIbpStep ψ g3
  have hg1_cd : ContDiff ℝ 3 g1 :=
    contDiff_realIbpStep (k := 3) (by simpa using hA4) (by simpa using hψ5) hne
  have hg2_cd : ContDiff ℝ 2 g2 :=
    contDiff_realIbpStep (k := 2) (by simpa using hg1_cd) (hψ5.of_le (by norm_num)) hne
  have hg3_cd : ContDiff ℝ 1 g3 :=
    contDiff_realIbpStep (k := 1) (by simpa using hg2_cd) (hψ5.of_le (by norm_num)) hne
  have hg4_cd : ContDiff ℝ 0 g4 :=
    contDiff_realIbpStep (k := 0) (by simpa using hg3_cd) (hψ5.of_le (by norm_num)) hne
  have hg1_per : Function.Periodic g1 1 := periodic_realIbpStep hA_per hψ'_per
  have hg2_per : Function.Periodic g2 1 := periodic_realIbpStep hg1_per hψ'_per
  have hg3_per : Function.Periodic g3 1 := periodic_realIbpStep hg2_per hψ'_per
  have hψ2 : ContDiff ℝ 2 ψ := hψ5.of_le (by norm_num)
  have hs1 := periodic_ibp_real_step (hA4.of_le (by norm_num)) hA_per hψ2 hψ'_per he_per hne
  have hs2 := periodic_ibp_real_step (hg1_cd.of_le (by norm_num)) hg1_per hψ2 hψ'_per he_per hne
  have hs3 := periodic_ibp_real_step (hg2_cd.of_le (by norm_num)) hg2_per hψ2 hψ'_per he_per hne
  have hs4 := periodic_ibp_real_step hg3_cd hg3_per hψ2 hψ'_per he_per hne
  have hrew : ∫ t in (0 : ℝ)..1, (A t : ℂ) * e (ψ t) =
      (-(2 * Real.pi * Complex.I)⁻¹) ^ 4 * ∫ t in (0 : ℝ)..1, (g4 t : ℂ) * e (ψ t) := by
    rw [hs1, hs2, hs3, hs4]; ring
  rw [hrew, norm_mul, norm_pow, norm_neg, norm_inv, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have hfac : ((2 * Real.pi)⁻¹) ^ 4 ≤ 1 := by
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hinv : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
    exact pow_le_one₀ (by positivity) hinv
  have hint_le : ‖∫ t in (0 : ℝ)..1, (g4 t : ℂ) * e (ψ t)‖ ≤ ∫ t in (0 : ℝ)..1, |g4 t| := by
    calc ‖∫ t in (0 : ℝ)..1, (g4 t : ℂ) * e (ψ t)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖(g4 t : ℂ) * e (ψ t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ t in (0 : ℝ)..1, |g4 t| := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, |g4 t| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have hstep : ((2 * Real.pi)⁻¹) ^ 4 * ‖∫ t in (0 : ℝ)..1, (g4 t : ℂ) * e (ψ t)‖ ≤
      1 * ∫ t in (0 : ℝ)..1, |g4 t| :=
    mul_le_mul hfac hint_le (norm_nonneg _) zero_le_one
  simpa [g4, g3, g2, g1] using hstep

lemma contDiff_iteratedDeriv_of_contDiff {f : ℝ → ℝ} :
    ∀ (k m : ℕ), ContDiff ℝ (((k + m : ℕ) : WithTop ℕ∞)) f →
      ContDiff ℝ (m : WithTop ℕ∞) (iteratedDeriv k f)
  | 0, m, hf => by simpa using hf
  | k + 1, m, hf => by
    have h1 : ContDiff ℝ (((k + (m + 1) : ℕ) : WithTop ℕ∞)) f := by
      convert hf using 1; norm_cast; omega
    have h2 : ContDiff ℝ (((m + 1 : ℕ) : WithTop ℕ∞)) (iteratedDeriv k f) :=
      contDiff_iteratedDeriv_of_contDiff k (m + 1) h1
    have h3 : ContDiff ℝ ((m : WithTop ℕ∞) + 1) (iteratedDeriv k f) := by
      convert h2 using 1; norm_cast
    have h4 := (contDiff_succ_iff_deriv.mp h3).2.2
    rw [iteratedDeriv_succ]
    exact h4

/-- Leibniz rule for `iteratedDeriv` of a product of smooth real functions. -/
lemma iteratedDeriv_fun_mul (n : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (n : WithTop ℕ∞) f) (hg : ContDiff ℝ (n : WithTop ℕ∞) g) :
    ∀ t : ℝ, iteratedDeriv n (fun s => f s * g s) t =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv k f t * iteratedDeriv (n - k) g t := by
  induction n with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    have hfn : ContDiff ℝ (n : WithTop ℕ∞) f := hf.of_le (by norm_cast; omega)
    have hgn : ContDiff ℝ (n : WithTop ℕ∞) g := hg.of_le (by norm_cast; omega)
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun s => f s * g s) =
        fun s => ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * iteratedDeriv k f s * iteratedDeriv (n - k) g s :=
      funext (ih hfn hgn)
    rw [hfun]
    have hterm_deriv : ∀ k ∈ Finset.range (n + 1),
        HasDerivAt (fun s => (n.choose k : ℝ) * iteratedDeriv k f s * iteratedDeriv (n - k) g s)
          ((n.choose k : ℝ) * (iteratedDeriv (k + 1) f t * iteratedDeriv (n - k) g t +
            iteratedDeriv k f t * iteratedDeriv (n - k + 1) g t)) t := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfk : DifferentiableAt ℝ (iteratedDeriv k f) t := by
        have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k f) :=
          contDiff_iteratedDeriv_of_contDiff k 1 (hf.of_le (by norm_cast; omega))
        exact hcd.differentiable (by norm_num) t
      have hgk : DifferentiableAt ℝ (iteratedDeriv (n - k) g) t := by
        have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (iteratedDeriv (n - k) g) :=
          contDiff_iteratedDeriv_of_contDiff (n - k) 1 (hg.of_le (by norm_cast; omega))
        exact hcd.differentiable (by norm_num) t
      have h1 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
        rw [iteratedDeriv_succ]; exact hfk.hasDerivAt
      have h2 : HasDerivAt (iteratedDeriv (n - k) g) (iteratedDeriv (n - k + 1) g t) t := by
        rw [iteratedDeriv_succ]; exact hgk.hasDerivAt
      have h3 := (h1.fun_mul h2).const_mul (n.choose k : ℝ)
      exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by ring)
    have hsum_deriv : HasDerivAt
        (fun s => ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * iteratedDeriv k f s * iteratedDeriv (n - k) g s)
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (iteratedDeriv (k + 1) f t * iteratedDeriv (n - k) g t +
            iteratedDeriv k f t * iteratedDeriv (n - k + 1) g t)) t :=
      HasDerivAt.fun_sum hterm_deriv
    rw [hsum_deriv.deriv]
    -- Split the sum into two parts and reindex via Pascal's identity.
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (iteratedDeriv (k + 1) f t * iteratedDeriv (n - k) g t +
          iteratedDeriv k f t * iteratedDeriv (n - k + 1) g t)) =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv (n - k) g t) +
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv k f t * iteratedDeriv (n - k + 1) g t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    have hA : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv (n - k) g t =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv ((n + 1) - (k + 1)) g t := by
      refine Finset.sum_congr rfl fun k _ => by rw [Nat.succ_sub_succ]
    rw [hA, Finset.sum_range_succ' (fun k => ((n + 1).choose k : ℝ) * iteratedDeriv k f t *
      iteratedDeriv (n + 1 - k) g t) (n + 1)]
    rw [Finset.sum_range_succ (fun k => (n.choose k : ℝ) * iteratedDeriv (k + 1) f t *
      iteratedDeriv (n + 1 - (k + 1)) g t) n]
    rw [Finset.sum_range_succ' (fun k => (n.choose k : ℝ) * iteratedDeriv k f t *
      iteratedDeriv (n - k + 1) g t) n]
    rw [Finset.sum_range_succ (fun k => ((n + 1).choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f t *
      iteratedDeriv (n + 1 - (k + 1)) g t) n]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
      one_mul]
    have hmid : (∑ k ∈ Finset.range n,
        (n.choose k : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv (n + 1 - (k + 1)) g t) +
      (∑ k ∈ Finset.range n,
        (n.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f t * iteratedDeriv (n - (k + 1) + 1) g t) =
      ∑ k ∈ Finset.range n,
        ((n + 1).choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f t *
          iteratedDeriv (n + 1 - (k + 1)) g t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub : n - (k + 1) + 1 = n + 1 - (k + 1) := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
      ring
    linarith

/-- Pointwise inductive bound on `iteratedDeriv j (fun s => (p s)⁻¹) t`. -/
lemma iteratedDeriv_inv_bound {p : ℝ → ℝ} {t M C B : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hp : ContDiff ℝ 4 p) (hne : ∀ s, p s ≠ 0)
    (hlo : M ≤ |p t|)
    (hhi : ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j p t| ≤ C * M * B ^ j) :
    ∀ j ≤ 4, |iteratedDeriv j (fun s => (p s)⁻¹) t| ≤ (16 * (C + 1)) ^ j * B ^ j / M := by
  let K : ℕ → ℝ := fun j => (16 * (C + 1)) ^ j
  have hinv_cd : ContDiff ℝ 4 (fun s => (p s)⁻¹) := hp.inv hne
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj4
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero, abs_inv, pow_zero, mul_one, one_div]
      exact inv_anti₀ hM hlo
    | succ m =>
      have hcd_h : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fun s => (p s)⁻¹) :=
        hinv_cd.of_le (by norm_cast)
      have hcd_p : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) p :=
        hp.of_le (by norm_cast)
      have hprod1 : (fun s => (p s)⁻¹ * p s) = fun _ => (1 : ℝ) := funext fun s => inv_mul_cancel₀ (hne s)
      have hzero : iteratedDeriv (m + 1) (fun s => (p s)⁻¹ * p s) t = 0 := by
        have hcz : ∀ (r : ℕ) (c : ℝ), iteratedDeriv (r + 1) (fun _ : ℝ => c) = fun _ => 0 := by
          intro r
          induction r with
          | zero => intro c; ext x; simp [iteratedDeriv_succ]
          | succ r ih => intro c; ext x; rw [iteratedDeriv_succ, ih c]; simp
        rw [hprod1, hcz m 1]
      have hleib := iteratedDeriv_fun_mul (m + 1) hcd_h hcd_p t
      rw [hzero, Finset.sum_range_succ] at hleib
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at hleib
      have hiso : iteratedDeriv (m + 1) (fun s => (p s)⁻¹) t * p t =
          -(∑ k ∈ Finset.range (m + 1),
            ((m + 1).choose k : ℝ) * iteratedDeriv k (fun s => (p s)⁻¹) t *
              iteratedDeriv (m + 1 - k) p t) := by linarith
      have habs := congrArg abs hiso
      rw [abs_mul, abs_neg] at habs
      have hsum_bd : |∑ k ∈ Finset.range (m + 1),
          ((m + 1).choose k : ℝ) * iteratedDeriv k (fun s => (p s)⁻¹) t *
            iteratedDeriv (m + 1 - k) p t| ≤
          K (m + 1) * B ^ (m + 1) := by
        calc |∑ k ∈ Finset.range (m + 1),
              ((m + 1).choose k : ℝ) * iteratedDeriv k (fun s => (p s)⁻¹) t *
                iteratedDeriv (m + 1 - k) p t|
            ≤ ∑ k ∈ Finset.range (m + 1),
              |((m + 1).choose k : ℝ) * iteratedDeriv k (fun s => (p s)⁻¹) t *
                iteratedDeriv (m + 1 - k) p t| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (m + 1),
              ((m + 1).choose k : ℝ) * (K k * B ^ k / M) * (C * M * B ^ (m + 1 - k)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkm : k < m + 1 := Finset.mem_range.mp hk
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have hk_bd := ih k hkm (by omega)
              have hp_bd := hhi (m + 1 - k) (by omega) (by omega)
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left hk_bd (Nat.cast_nonneg _))
                hp_bd (abs_nonneg _) (by positivity)
          _ = (∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℝ) * K k * C) * B ^ (m + 1) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hpow : B ^ k * B ^ (m + 1 - k) = B ^ (m + 1) := by
                rw [← pow_add]; congr 1; omega
              calc ((m + 1).choose k : ℝ) * (K k * B ^ k / M) * (C * M * B ^ (m + 1 - k))
                  = ((m + 1).choose k : ℝ) * K k * C * (B ^ k * B ^ (m + 1 - k)) := by
                    field_simp [hM.ne']
                _ = ((m + 1).choose k : ℝ) * K k * C * B ^ (m + 1) := by rw [hpow]
          _ ≤ K (m + 1) * B ^ (m + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB _)
              have hchoose_sum : (∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℝ)) ≤ 16 := by
                have hnat : ∑ k ∈ Finset.range (m + 1), (m + 1).choose k ≤ 2 ^ (m + 1) := by
                  have hfull := Nat.sum_range_choose (m + 1)
                  rw [Finset.sum_range_succ] at hfull
                  omega
                have h2pow : 2 ^ (m + 1) ≤ 16 := by
                  have : m + 1 ≤ 4 := hj4
                  have hpow := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) this
                  norm_num at hpow
                  exact hpow
                have hle : ∑ k ∈ Finset.range (m + 1), (m + 1).choose k ≤ 16 := le_trans hnat h2pow
                exact_mod_cast hle
              have hK_mono : ∀ k ∈ Finset.range (m + 1), K k ≤ K m := by
                intro k hk
                exact pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
              calc ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℝ) * K k * C
                  ≤ ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℝ) * (K m * C) := by
                    refine Finset.sum_le_sum fun k hk => ?_
                    rw [mul_assoc]
                    exact mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right (hK_mono k hk) hC) (Nat.cast_nonneg _)
                _ = (∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℝ)) * (K m * C) := by
                    rw [← Finset.sum_mul]
                _ ≤ 16 * (K m * (C + 1)) := by
                    refine mul_le_mul hchoose_sum
                      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
                      (by positivity) (by norm_num)
                _ = K (m + 1) := by dsimp only [K]; rw [pow_succ]; ring
      have hdiv : |iteratedDeriv (m + 1) (fun s => (p s)⁻¹) t| * M ≤ K (m + 1) * B ^ (m + 1) := by
        calc |iteratedDeriv (m + 1) (fun s => (p s)⁻¹) t| * M
            ≤ |iteratedDeriv (m + 1) (fun s => (p s)⁻¹) t| * |p t| :=
              mul_le_mul_of_nonneg_left hlo (abs_nonneg _)
          _ ≤ K (m + 1) * B ^ (m + 1) := by linarith [habs]
      exact (le_div_iff₀ hM).mpr hdiv

/-- Pointwise bound on one real IBP step `realIbpStep ψ g` up to order `k`. -/
lemma iteratedDeriv_realIbpStep_bound {ψ g : ℝ → ℝ} {t M C_g C_inv B : ℝ} {k : ℕ}
    (hk : k ≤ 3) (hM : 0 < M) (hCg : 0 ≤ C_g) (hCi : 0 ≤ C_inv) (hB : 0 ≤ B)
    (hg : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g)
    (hψ : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) ψ)
    (hne : ∀ s, deriv ψ s ≠ 0)
    (hgb : ∀ j ≤ k + 1, |iteratedDeriv j g t| ≤ C_g * B ^ j)
    (hinv : ∀ j ≤ k + 1, |iteratedDeriv j (fun s => (deriv ψ s)⁻¹) t| ≤ C_inv * B ^ j / M) :
    ∀ j ≤ k, |iteratedDeriv j (realIbpStep ψ g) t| ≤
      (16 * C_g * C_inv * B / M) * B ^ j := by
  have hψ' : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv ψ) := by
    have h' : ContDiff ℝ (((k + 1 : ℕ) : WithTop ℕ∞) + 1) ψ := by
      convert hψ using 1; norm_cast
    exact (contDiff_succ_iff_deriv.mp h').2.2
  have hinv_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun s => (deriv ψ s)⁻¹) := hψ'.inv hne
  intro j hj
  have hrew : iteratedDeriv j (realIbpStep ψ g) t =
      iteratedDeriv (j + 1) (fun s => g s * (deriv ψ s)⁻¹) t := by
    rw [iteratedDeriv_succ']
    rfl
  rw [hrew, iteratedDeriv_fun_mul (j + 1) (hg.of_le (by norm_cast; omega))
    (hinv_cd.of_le (by norm_cast; omega)) t]
  have hchoose_sum : (∑ r ∈ Finset.range (j + 2), ((j + 1).choose r : ℝ)) ≤ 16 := by
    have hfull := Nat.sum_range_choose (j + 1)
    have h2pow : 2 ^ (j + 1) ≤ 16 := by
      have : j + 1 ≤ 4 := by omega
      have hpow := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) this
      norm_num at hpow
      exact hpow
    have : ∑ r ∈ Finset.range (j + 2), (j + 1).choose r ≤ 16 := by
      rw [show j + 2 = (j + 1) + 1 by omega, hfull]
      exact h2pow
    exact_mod_cast this
  calc |∑ r ∈ Finset.range (j + 2),
        ((j + 1).choose r : ℝ) * iteratedDeriv r g t *
          iteratedDeriv (j + 1 - r) (fun s => (deriv ψ s)⁻¹) t|
      ≤ ∑ r ∈ Finset.range (j + 2),
        |((j + 1).choose r : ℝ) * iteratedDeriv r g t *
          iteratedDeriv (j + 1 - r) (fun s => (deriv ψ s)⁻¹) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range (j + 2),
        ((j + 1).choose r : ℝ) * (C_g * B ^ r) * (C_inv * B ^ (j + 1 - r) / M) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrle : r ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hgb r (by omega)) (Nat.cast_nonneg _))
          (hinv (j + 1 - r) (by omega)) (abs_nonneg _) (by positivity)
    _ = (∑ r ∈ Finset.range (j + 2), ((j + 1).choose r : ℝ)) * (C_g * C_inv * B / M * B ^ j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrle : r ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hpow : B ^ r * B ^ (j + 1 - r) = B * B ^ j := by
          rw [← pow_add, ← pow_succ']
          congr 1; omega
        calc ((j + 1).choose r : ℝ) * (C_g * B ^ r) * (C_inv * B ^ (j + 1 - r) / M)
            = ((j + 1).choose r : ℝ) * (C_g * C_inv * (B ^ r * B ^ (j + 1 - r)) / M) := by ring
          _ = ((j + 1).choose r : ℝ) * (C_g * C_inv * (B * B ^ j) / M) := by rw [hpow]
          _ = ((j + 1).choose r : ℝ) * (C_g * C_inv * B / M * B ^ j) := by ring
    _ ≤ 16 * (C_g * C_inv * B / M * B ^ j) :=
        mul_le_mul_of_nonneg_right hchoose_sum (by positivity)
    _ = (16 * C_g * C_inv * B / M) * B ^ j := by ring

/-- Pointwise bound on `|(realIbpStep ψ)^[4] A t|` in terms of local scale `B ≥ 1` and `M > 0`. -/
lemma realIbpStep_four_bound {ψ A : ℝ → ℝ} {t M C_A C_ψ B : ℝ}
    (hM : 0 < M) (hCA : 0 ≤ C_A) (hCψ : 0 ≤ C_ψ) (hB : 0 ≤ B)
    (hA : ContDiff ℝ 4 A) (hψ : ContDiff ℝ 5 ψ) (hne : ∀ s, deriv ψ s ≠ 0)
    (hlo : M ≤ |deriv ψ t|)
    (hψhi : ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j (deriv ψ) t| ≤ C_ψ * M * B ^ j)
    (hAhi : ∀ j ≤ 4, |iteratedDeriv j A t| ≤ C_A * B ^ j) :
    |(realIbpStep ψ)^[4] A t| ≤
      65536 * C_A * (16 * (C_ψ + 1)) ^ 16 * B ^ 4 / M ^ 4 := by
  have hψ'4 : ContDiff ℝ 4 (deriv ψ) := by
    have h5' : ContDiff ℝ ((4 + 1 : ℕ) : WithTop ℕ∞) ψ := by simpa using hψ
    rw [show ((4 + 1 : ℕ) : WithTop ℕ∞) = ((4 : ℕ) : WithTop ℕ∞) + 1 by norm_cast] at h5'
    simpa using (contDiff_succ_iff_deriv.mp h5').2.2
  have hinv_raw := iteratedDeriv_inv_bound hM hCψ hB hψ'4 hne hlo hψhi
  set C_inv : ℝ := (16 * (C_ψ + 1)) ^ 4
  have hCi_nn : 0 ≤ C_inv := by positivity
  have hinv : ∀ j ≤ 4, |iteratedDeriv j (fun s => (deriv ψ s)⁻¹) t| ≤ C_inv * B ^ j / M := by
    intro j hj
    refine (hinv_raw j hj).trans ?_
    refine div_le_div_of_nonneg_right ?_ hM.le
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB j)
    exact pow_le_pow_right₀ (by linarith) hj
  let g1 := realIbpStep ψ A
  let g2 := realIbpStep ψ g1
  let g3 := realIbpStep ψ g2
  have hg1_cd : ContDiff ℝ 3 g1 :=
    contDiff_realIbpStep (k := 3) (by simpa using hA) (by simpa using hψ) hne
  have hg2_cd : ContDiff ℝ 2 g2 :=
    contDiff_realIbpStep (k := 2) (by simpa using hg1_cd) (hψ.of_le (by norm_num)) hne
  have hg3_cd : ContDiff ℝ 1 g3 :=
    contDiff_realIbpStep (k := 1) (by simpa using hg2_cd) (hψ.of_le (by norm_num)) hne
  have h1 := iteratedDeriv_realIbpStep_bound (k := 3) (by omega) hM hCA hCi_nn hB
    (by simpa using hA) (by simpa using hψ) hne hAhi hinv
  have h2 := iteratedDeriv_realIbpStep_bound (k := 2) (by omega) hM (by positivity) hCi_nn hB
    (by simpa using hg1_cd) (hψ.of_le (by norm_num)) hne h1 (fun j hj => hinv j (by omega))
  have h3 := iteratedDeriv_realIbpStep_bound (k := 1) (by omega) hM (by positivity) hCi_nn hB
    (by simpa using hg2_cd) (hψ.of_le (by norm_num)) hne h2 (fun j hj => hinv j (by omega))
  have h4 := iteratedDeriv_realIbpStep_bound (k := 0) (by omega) hM (by positivity) hCi_nn hB
    (by simpa using hg3_cd) (hψ.of_le (by norm_num)) hne h3 (fun j hj => hinv j (by omega))
  have h0 := h4 0 le_rfl
  simp only [iteratedDeriv_zero, pow_zero, mul_one] at h0
  refine h0.trans_eq ?_
  dsimp only [C_inv]
  field_simp [hM.ne']
  ring

/-- Telescoping bound: `∑' d : ℕ, 1 / (M₀ + d)^4 ≤ 2 / M₀^3` for `M₀ ≥ 1`. -/
lemma summable_inv_add_pow_four {M₀ : ℝ} (hM : 1 ≤ M₀) :
    Summable (fun d : ℕ => 1 / (M₀ + (d : ℝ)) ^ 4) ∧
      (∑' d : ℕ, 1 / (M₀ + (d : ℝ)) ^ 4) ≤ 2 / M₀ ^ 3 := by
  have hpos : ∀ d : ℕ, 0 < M₀ + (d : ℝ) := fun d => by positivity
  have hstep : ∀ d : ℕ, 1 / (M₀ + ((d + 1 : ℕ) : ℝ)) ^ 4 ≤
      (1 / 3 : ℝ) * (1 / (M₀ + (d : ℝ)) ^ 3 - 1 / (M₀ + ((d + 1 : ℕ) : ℝ)) ^ 3) := by
    intro d
    set x := M₀ + (d : ℝ)
    have hx : 0 < x := hpos d
    have hx1 : M₀ + ((d + 1 : ℕ) : ℝ) = x + 1 := by push_cast; ring
    rw [hx1]
    have h1 : 0 < x ^ 3 := by positivity
    have h2 : 0 < (x + 1) ^ 4 := by positivity
    have h3 : 0 < (x + 1) ^ 3 := by positivity
    rw [div_sub_div _ _ h1.ne' h3.ne']
    have hnum : 3 * x ^ 3 ≤ ((x + 1) ^ 3 - x ^ 3) * (x + 1) := by nlinarith
    have hkey : 1 / (x + 1) ^ 4 ≤ ((x + 1) ^ 3 - x ^ 3) / (3 * x ^ 3 * (x + 1) ^ 3) := by
      rw [div_le_div_iff₀ h2 (by positivity)]
      nlinarith
    have heq : ((x + 1) ^ 3 - x ^ 3) / (3 * x ^ 3 * (x + 1) ^ 3) =
        (1 / 3 : ℝ) * ((1 * (x + 1) ^ 3 - x ^ 3 * 1) / (x ^ 3 * (x + 1) ^ 3)) := by
      field_simp [h1.ne', h3.ne']
    linarith
  have hpsum : ∀ n : ℕ, ∑ d ∈ Finset.range n, 1 / (M₀ + (d : ℝ)) ^ 4 ≤ 2 / M₀ ^ 3 := by
    intro n
    cases n with
    | zero => simp; positivity
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, add_zero]
      have htel : ∑ d ∈ Finset.range m, 1 / (M₀ + ((d + 1 : ℕ) : ℝ)) ^ 4 ≤
          (1 / 3 : ℝ) * (1 / M₀ ^ 3 - 1 / (M₀ + (m : ℝ)) ^ 3) := by
        calc ∑ d ∈ Finset.range m, 1 / (M₀ + ((d + 1 : ℕ) : ℝ)) ^ 4
            ≤ ∑ d ∈ Finset.range m,
                (1 / 3 : ℝ) * (1 / (M₀ + (d : ℝ)) ^ 3 - 1 / (M₀ + ((d + 1 : ℕ) : ℝ)) ^ 3) :=
              Finset.sum_le_sum fun d _ => hstep d
          _ = (1 / 3 : ℝ) * ∑ d ∈ Finset.range m,
                (1 / (M₀ + (d : ℝ)) ^ 3 - 1 / (M₀ + ((d + 1 : ℕ) : ℝ)) ^ 3) := by
              rw [← Finset.mul_sum]
          _ = (1 / 3 : ℝ) * (1 / M₀ ^ 3 - 1 / (M₀ + (m : ℝ)) ^ 3) := by
              congr 1
              have h := Finset.sum_range_sub' (fun d : ℕ => 1 / (M₀ + (d : ℝ)) ^ 3) m
              simpa using h
      have hnonneg : 0 ≤ 1 / (M₀ + (m : ℝ)) ^ 3 := by positivity
      have hM3_pos : 0 ≤ 1 / M₀ ^ 3 := by positivity
      have hM4 : 1 / M₀ ^ 4 ≤ 1 / M₀ ^ 3 := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : M₀ ^ 3 * 1 ≤ M₀ ^ 3 * M₀ := mul_le_mul_of_nonneg_left hM (by positivity)
        simpa [pow_succ] using this
      have hsum_le : ∑ d ∈ Finset.range m, 1 / (M₀ + ((d + 1 : ℕ) : ℝ)) ^ 4 + 1 / M₀ ^ 4 ≤
          (1 / 3 : ℝ) * (1 / M₀ ^ 3) + 1 / M₀ ^ 3 := by linarith
      have h43 : (1 / 3 : ℝ) * (1 / M₀ ^ 3) + 1 / M₀ ^ 3 ≤ 2 / M₀ ^ 3 := by
        have : (1 / 3 : ℝ) * (1 / M₀ ^ 3) + 1 / M₀ ^ 3 = (4 / 3 : ℝ) * (1 / M₀ ^ 3) := by ring
        have : 2 / M₀ ^ 3 = 2 * (1 / M₀ ^ 3) := by ring
        linarith
      linarith
  have hsum : Summable (fun d : ℕ => 1 / (M₀ + (d : ℝ)) ^ 4) :=
    summable_of_sum_range_le (fun d => by positivity) hpsum
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpsum⟩

/-- Fourier series convergence bridge for continuous 1-periodic Hermitian-symmetric functions. -/
lemma fourier_bridge {B : ℝ → ℂ} (hBc : Continuous B) (hBper : Function.Periodic B 1)
    (hBherm : ∀ t : ℝ, B (1 - t) = starRingEnd ℂ (B t))
    (hsum : Summable (fun k : ℤ => ‖∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t)‖)) :
    let b : ℤ → ℝ := fun k => (∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t)).re
    (∀ k : ℤ, (b k : ℂ) = ∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t)) ∧
    Summable (fun k : ℤ => |b k|) ∧
    (∀ t : ℝ, HasSum (fun k : ℤ => (b k : ℂ) * e ((k : ℝ) * t)) (B t)) := by
  intro b
  have hreal : ∀ k : ℤ, (b k : ℂ) = ∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t) := by
    intro k
    have hconj : starRingEnd ℂ (∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t)) =
        ∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t) := by
      have hci : IntervalIntegrable (fun t : ℝ => B t * e (-(k : ℝ) * t)) volume 0 1 :=
        (hBc.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      rw [← intervalIntegral_conj hci]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun t => starRingEnd ℂ (B t * e (-(k : ℝ) * t))) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [sub_zero, sub_self] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [map_mul, hBherm t, RingHomCompTriple.comp_apply, RingHom.id_apply]
      congr 1
      rw [← e_neg]
      have h1 : -(-(k : ℝ) * (1 - t)) = (k : ℝ) + (-(k : ℝ) * t) := by ring
      rw [h1, OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add, e_int, one_mul]
    exact Complex.conj_eq_iff_re.mp hconj
  have hsum_abs : Summable (fun k : ℤ => |b k|) := by
    refine hsum.congr fun k => ?_
    rw [← hreal k, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨hreal, hsum_abs, fun t => ?_⟩
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let f : C(AddCircle (1 : ℝ), ℂ) := ⟨hBper.lift, continuous_quot_lift _ hBc⟩
  have hfc : ∀ k : ℤ, fourierCoeff f k = (b k : ℂ) := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral (f := f) k 0, div_one, one_smul, zero_add, hreal k]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [smul_eq_mul, fourier_coe_apply]
    have hfval : f (x : AddCircle (1 : ℝ)) = B x := rfl
    rw [hfval, mul_comm]
    congr 1
    rw [e_def]
    congr 1
    push_cast
    ring
  have hsum_fc : Summable (fourierCoeff f) := by
    have hnorm : Summable (fun k : ℤ => ‖fourierCoeff f k‖) := by
      refine hsum.congr fun k => ?_
      rw [hfc k, hreal k]
    exact hnorm.of_norm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_fc (t : AddCircle (1 : ℝ))
  have hfval : f (t : AddCircle (1 : ℝ)) = B t := rfl
  rw [hfval] at hpt
  refine hpt.congr_fun fun k => ?_
  rw [hfc k, smul_eq_mul, fourier_coe_apply]
  congr 1
  rw [e_def]
  congr 1
  push_cast
  ring

/- ### Section 3: Truncated Fresnel integral and interior stationary phase -/

/-- Exact value of `I ^ (1/2) = e(1/8)`. -/
lemma I_cpow_half_eq_e : (Complex.I : ℂ) ^ (1 / 2 : ℂ) = e (1 / 8) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero]
  have hlog : Complex.log Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      simp
    conv_lhs => rw [hI]
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero]
      linarith [Real.pi_pos]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero]
      linarith [Real.pi_pos]
  rw [hlog, e_def]
  congr 1
  push_cast
  ring

/-- Uniform tail bound for `∫_L^∞ exp(-b x^2) dx` with `b = ε - I * π`, `ε > 0`. -/
lemma norm_integral_gaussian_tail_le {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    ‖∫ x in Ioi L, Complex.exp (-((ε : ℂ) - Complex.I * (Real.pi : ℂ)) * (x : ℂ) ^ 2)‖ ≤
      1 / (Real.pi * L) := by
  set b : ℂ := (ε : ℂ) - Complex.I * (Real.pi : ℂ)
  have hb_re : 0 < b.re := by simp [b, hε]
  have hb_norm : Real.pi ≤ ‖b‖ := by
    have h1 : |b.im| ≤ ‖b‖ := Complex.abs_im_le_norm b
    have h2 : b.im = -Real.pi := by simp [b]
    rw [h2, abs_neg, abs_of_pos Real.pi_pos] at h1
    exact h1
  have hb_ne : b ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hb_norm; linarith [Real.pi_pos]
  have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (-b * (x : ℂ) ^ 2)‖ ≤ 1 := by
    intro x
    rw [Complex.norm_exp]
    have hre : (-b * (x : ℂ) ^ 2).re = -(ε * x ^ 2) := by
      simp [b, sq]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hfin : ∀ R : ℝ, L ≤ R →
      ‖∫ x in L..R, Complex.exp (-b * (x : ℂ) ^ 2)‖ ≤ 1 / (Real.pi * L) := by
    intro R hLR
    let F : ℝ → ℂ := fun x => Complex.exp (-b * (x : ℂ) ^ 2) / (-2 * b * (x : ℂ))
    let G : ℝ → ℂ := fun x => Complex.exp (-b * (x : ℂ) ^ 2) / (2 * b * (x : ℂ) ^ 2)
    have hpos : ∀ x ∈ uIcc L R, 0 < x := fun x hx => by
      rw [uIcc_of_le hLR] at hx; linarith [hx.1]
    have hF_deriv : ∀ x ∈ uIcc L R, HasDerivAt F (Complex.exp (-b * (x : ℂ) ^ 2) + G x) x := by
      intro x hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos x hx).ne'
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-b * (t : ℂ) ^ 2))
          (-2 * b * (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2)) x := by
        have harg : HasDerivAt (fun t : ℝ => -b * (t : ℂ) ^ 2) (-2 * b * (x : ℂ)) x := by
          have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
            have := ((hasDerivAt_id x).ofReal_comp).fun_pow 2
            simpa using this
          exact (hp.const_mul (-b)).congr_deriv (by ring)
        exact harg.cexp.congr_deriv (by ring)
      have hden : HasDerivAt (fun t : ℝ => -2 * b * (t : ℂ)) (-2 * b) x := by
        have := ((hasDerivAt_id x).ofReal_comp).const_mul (-2 * b)
        simpa using this
      have hden_ne : (-2 * b * (x : ℂ)) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hb_ne) hx0
      refine (hexp.fun_div hden hden_ne).congr_deriv ?_
      dsimp only [G]
      field_simp [hb_ne, hx0]
      ring
    have hG_cont : ContinuousOn G (uIcc L R) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
      exact mul_ne_zero (mul_ne_zero (by norm_num) hb_ne)
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hpos x hx).ne'))
    have hE_int : IntervalIntegrable (fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2)) volume L R :=
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2)).intervalIntegrable L R
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hE_int.add hG_cont.intervalIntegrable)
    rw [intervalIntegral.integral_add hE_int hG_cont.intervalIntegrable] at hFTC
    have heq : ∫ x in L..R, Complex.exp (-b * (x : ℂ) ^ 2) =
        (F R - F L) - ∫ x in L..R, G x := by linear_combination hFTC
    have hF_bd : ∀ x : ℝ, L ≤ x → ‖F x‖ ≤ 1 / (2 * Real.pi * x) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hL hx
      dsimp only [F]
      rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx_pos]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      calc ‖Complex.exp (-b * (x : ℂ) ^ 2)‖ / (2 * ‖b‖ * x)
          ≤ 1 / (2 * ‖b‖ * x) := div_le_div_of_nonneg_right (hnorm_exp x) (by positivity)
        _ ≤ 1 / (2 * Real.pi * x) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith [hx_pos])
    have hG_bd : ‖∫ x in L..R, G x‖ ≤ 1 / (2 * Real.pi * L) - 1 / (2 * Real.pi * R) := by
      have hinv_int : ∫ x in L..R, (x ^ 2)⁻¹ = L⁻¹ - R⁻¹ := by
        have hd : ∀ x ∈ uIcc L R, HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := by
          intro x hx
          have hx0 : x ≠ 0 := (hpos x hx).ne'
          exact ((hasDerivAt_id x).inv hx0).neg.congr_deriv (by simp [id]; field_simp [hx0])
        have hc : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (uIcc L R) :=
          ContinuousOn.inv₀ (by fun_prop) (fun x hx => pow_ne_zero 2 (hpos x hx).ne')
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
        linarith
      calc ‖∫ x in L..R, G x‖
          ≤ ∫ x in L..R, ‖G x‖ := intervalIntegral.norm_integral_le_integral_norm hLR
        _ ≤ ∫ x in L..R, (1 / (2 * Real.pi)) * (x ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on hLR hG_cont.intervalIntegrable.norm
              ((continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
                (fun x hx => pow_ne_zero 2 (hpos x hx).ne'))).intervalIntegrable) fun x hx => ?_
            dsimp only [G]
            have hx_pos : 0 < x := lt_of_lt_of_le hL hx.1
            rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hx_pos]
            have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
            rw [h2]
            calc ‖Complex.exp (-b * (x : ℂ) ^ 2)‖ / (2 * ‖b‖ * x ^ 2)
                ≤ 1 / (2 * ‖b‖ * x ^ 2) := div_le_div_of_nonneg_right (hnorm_exp x) (by positivity)
              _ ≤ 1 / (2 * Real.pi * x ^ 2) :=
                  one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_pos_of_pos hx_pos])
              _ = (1 / (2 * Real.pi)) * (x ^ 2)⁻¹ := by ring
        _ = (1 / (2 * Real.pi)) * (L⁻¹ - R⁻¹) := by
            rw [intervalIntegral.integral_const_mul, hinv_int]
        _ = 1 / (2 * Real.pi * L) - 1 / (2 * Real.pi * R) := by
            have hR_pos : 0 < R := lt_of_lt_of_le hL hLR
            field_simp [Real.pi_ne_zero, hL.ne', hR_pos.ne']
    have hFL := hF_bd L le_rfl
    have hFR := hF_bd R hLR
    calc ‖∫ x in L..R, Complex.exp (-b * (x : ℂ) ^ 2)‖
        = ‖(F R - F L) - ∫ x in L..R, G x‖ := by rw [heq]
      _ ≤ ‖F R - F L‖ + ‖∫ x in L..R, G x‖ := norm_sub_le _ _
      _ ≤ (‖F R‖ + ‖F L‖) + (1 / (2 * Real.pi * L) - 1 / (2 * Real.pi * R)) := by
          linarith [norm_sub_le (F R) (F L)]
      _ ≤ (1 / (2 * Real.pi * R) + 1 / (2 * Real.pi * L)) +
            (1 / (2 * Real.pi * L) - 1 / (2 * Real.pi * R)) := by linarith
      _ = 1 / (Real.pi * L) := by field_simp [Real.pi_ne_zero, hL.ne']; ring
  have hint_full : Integrable (fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2)) volume :=
    integrable_cexp_neg_mul_sq hb_re
  have htend : Tendsto (fun R : ℝ => ∫ x in L..R, Complex.exp (-b * (x : ℂ) ^ 2)) atTop
      (𝓝 (∫ x in Ioi L, Complex.exp (-b * (x : ℂ) ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi L hint_full.integrableOn tendsto_id
  exact le_of_tendsto htend.norm (Filter.eventually_atTop.mpr ⟨L, hfin⟩)

/-- Quantitative truncated unit Fresnel integral: `‖∫_{-L}^L e(u^2/2) du - e(1/8)‖ ≤ 2/(πL)`. -/
lemma fresnel_unit {L : ℝ} (hL : 0 < L) :
    ‖(∫ u in (-L)..L, e (u ^ 2 / 2)) - e (1 / 8)‖ ≤ 2 / (Real.pi * L) := by
  have hbound : ∀ ε : ℝ, 0 < ε →
      ‖(∫ u in (-L)..L, Complex.exp (-((ε : ℂ) - Complex.I * (Real.pi : ℂ)) * (u : ℂ) ^ 2)) -
        ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I * (Real.pi : ℂ))) ^ (1 / 2 : ℂ)‖ ≤
      2 / (Real.pi * L) := by
    intro ε hε
    set b : ℂ := (ε : ℂ) - Complex.I * (Real.pi : ℂ)
    have hb_re : 0 < b.re := by simp [b, hε]
    have hfull := integral_gaussian_complex hb_re
    have hint : Integrable (fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2)) volume :=
      integrable_cexp_neg_mul_sq hb_re
    have hsplit1 : ∫ x : ℝ, Complex.exp (-b * (x : ℂ) ^ 2) =
        (∫ x in Iic L, Complex.exp (-b * (x : ℂ) ^ 2)) +
        (∫ x in Ioi L, Complex.exp (-b * (x : ℂ) ^ 2)) := by
      have h := integral_add_compl (s := Iic L) measurableSet_Iic hint
      simpa [compl_Iic] using h.symm
    have hsplit2 : ∫ x in Iic L, Complex.exp (-b * (x : ℂ) ^ 2) =
        (∫ x in Iic (-L), Complex.exp (-b * (x : ℂ) ^ 2)) +
        (∫ x in Ioc (-L) L, Complex.exp (-b * (x : ℂ) ^ 2)) := by
      have hunion : Iic (-L) ∪ Ioc (-L) L = Iic L := Iic_union_Ioc_eq_Iic (by linarith)
      have hdisj : Disjoint (Iic (-L)) (Ioc (-L) L) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx1 hx2.1
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
    have hsym : ∫ x in Iic (-L), Complex.exp (-b * (x : ℂ) ^ 2) =
        ∫ x in Ioi L, Complex.exp (-b * (x : ℂ) ^ 2) := by
      have h := integral_comp_neg_Ioi L (fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2))
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp
    have hmid : ∫ x in Ioc (-L) L, Complex.exp (-b * (x : ℂ) ^ 2) =
        ∫ u in (-L)..L, Complex.exp (-b * (u : ℂ) ^ 2) :=
      (intervalIntegral.integral_of_le (by linarith)).symm
    have hdiff : (∫ u in (-L)..L, Complex.exp (-b * (u : ℂ) ^ 2)) -
        ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) =
        -(2 * ∫ x in Ioi L, Complex.exp (-b * (x : ℂ) ^ 2)) := by
      rw [← hfull, hsplit1, hsplit2, hsym, hmid]
      ring
    rw [hdiff, norm_neg, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have htail : ‖∫ x in Ioi L, Complex.exp (-b * (x : ℂ) ^ 2)‖ ≤ 1 / (Real.pi * L) :=
      norm_integral_gaussian_tail_le hε hL
    have h2eq : 2 * (1 / (Real.pi * L)) = 2 / (Real.pi * L) := by ring
    linarith
  -- Pass to the limit `ε → 0⁺`.
  have htend_int : Tendsto
      (fun ε : ℝ => ∫ u in (-L)..L,
        Complex.exp (-((ε : ℂ) - Complex.I * (Real.pi : ℂ)) * (u : ℂ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in (-L)..L, e (u ^ 2 / 2))) := by
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    have hpos_den : 0 < 2 * L ^ 3 := by positivity
    refine Filter.eventually_iff_exists_mem.mpr ⟨Ioo 0 (η / (2 * L ^ 3)),
      Ioo_mem_nhdsGT (div_pos hη hpos_den), fun ε hε => ?_⟩
    rw [dist_eq_norm]
    have hsub : (∫ u in (-L)..L, Complex.exp (-((ε : ℂ) - Complex.I * (Real.pi : ℂ)) * (u : ℂ) ^ 2)) -
        (∫ u in (-L)..L, e (u ^ 2 / 2)) =
        ∫ u in (-L)..L,
          (Complex.exp (-((ε : ℂ) - Complex.I * (Real.pi : ℂ)) * (u : ℂ) ^ 2) - e (u ^ 2 / 2)) := by
      rw [intervalIntegral.integral_sub]
      · exact (by fun_prop : Continuous _).intervalIntegrable _ _
      · exact (continuous_e.comp (by fun_prop)).intervalIntegrable _ _
    rw [hsub]
    have hpt : ∀ u ∈ uIoc (-L) L,
        ‖Complex.exp (-((ε : ℂ) - Complex.I * (Real.pi : ℂ)) * (u : ℂ) ^ 2) - e (u ^ 2 / 2)‖ ≤
          ε * L ^ 2 := by
      intro u hu
      rw [uIoc_of_le (by linarith : -L ≤ L)] at hu
      have hfactor : Complex.exp (-((ε : ℂ) - Complex.I * (Real.pi : ℂ)) * (u : ℂ) ^ 2) - e (u ^ 2 / 2) =
          e (u ^ 2 / 2) * (Complex.exp (-(ε * u ^ 2 : ℝ)) - 1) := by
        rw [mul_sub, mul_one, e_def, ← Complex.exp_add]
        congr 1
        push_cast; ring
      rw [hfactor, norm_mul, norm_e, one_mul]
      have hreal : Complex.exp (-(ε * u ^ 2 : ℝ)) - 1 = (((Real.exp (-(ε * u ^ 2)) - 1 : ℝ) : ℂ)) := by
        simp [Complex.ofReal_exp]
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      have hle1 : Real.exp (-(ε * u ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hε.1, sq_nonneg u])
      have hge : 1 - ε * u ^ 2 ≤ Real.exp (-(ε * u ^ 2)) := by
        have := Real.add_one_le_exp (-(ε * u ^ 2))
        linarith
      rw [abs_of_nonpos (by linarith)]
      have hu2 : u ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos hL]; exact abs_le.mpr ⟨hu.1.le, hu.2⟩)
      nlinarith [hε.1]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |L - -L| = 2 * L := by rw [show L - -L = 2 * L by ring, abs_of_pos (by positivity)]
    rw [hlen] at hbd
    have hlt : ε * L ^ 2 * (2 * L) < η := by
      have h1 : ε < η / (2 * L ^ 3) := hε.2
      have h2 := (lt_div_iff₀ hpos_den).mp h1
      linarith
    linarith
  have htend_rhs : Tendsto
      (fun ε : ℝ => ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I * (Real.pi : ℂ))) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (e (1 / 8))) := by
    rw [← I_cpow_half_eq_e]
    have hlim_arg : Tendsto
        (fun ε : ℝ => (Real.pi : ℂ) / ((ε : ℂ) - Complex.I * (Real.pi : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 Complex.I) := by
      have hden : Tendsto (fun ε : ℝ => (ε : ℂ) - Complex.I * (Real.pi : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 - Complex.I * (Real.pi : ℂ))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
          tendsto_const_nhds
      have hne0 : (0 : ℂ) - Complex.I * (Real.pi : ℂ) ≠ 0 := by
        simp [Complex.I_ne_zero, Real.pi_ne_zero]
      have hq := (tendsto_const_nhds (x := (Real.pi : ℂ))).div hden hne0
      have hval : (Real.pi : ℂ) / ((0 : ℂ) - Complex.I * (Real.pi : ℂ)) = Complex.I := by
        have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi0, Complex.I_ne_zero]
        linear_combination (Real.pi : ℂ) * Complex.I_sq
      rwa [hval] at hq
    have hcont : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) Complex.I :=
      continuousAt_cpow_const (Or.inr (by simp))
    exact hcont.tendsto.comp hlim_arg
  exact le_of_tendsto (htend_int.sub htend_rhs).norm
    (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)

/-- Scaled signed truncated Fresnel integral: for `σ ∈ {1, -1}`, `λ > 0`, `L > 0`,
`‖∫_{-L}^L e(σ λ u^2 / 2) du - e(σ/8) / √λ‖ ≤ 2 / (π λ L)`. -/
lemma truncated_fresnel_bound {σ lam L : ℝ} (hσ : σ = 1 ∨ σ = -1) (hlam : 0 < lam) (hL : 0 < L) :
    ‖(∫ u in (-L)..L, e (σ * lam * u ^ 2 / 2)) - e (σ / 8) / (Real.sqrt lam : ℂ)‖ ≤
      2 / (Real.pi * lam * L) := by
  have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsq_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  -- First treat `σ = 1` by substitution `v = √λ * u`.
  have hpos : ‖(∫ u in (-L)..L, e (lam * u ^ 2 / 2)) - e (1 / 8) / (Real.sqrt lam : ℂ)‖ ≤
      2 / (Real.pi * lam * L) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun v : ℝ => e (v ^ 2 / 2)) (a := -L) (b := L) (c := Real.sqrt lam)
    have hrew : (∫ u in (-L)..L, e (lam * u ^ 2 / 2)) =
        (Real.sqrt lam : ℂ)⁻¹ * ∫ v in (-(Real.sqrt lam * L))..(Real.sqrt lam * L), e (v ^ 2 / 2) := by
      have h1 : (∫ u in (-L)..L, e (lam * u ^ 2 / 2)) =
          ∫ u in (-L)..L, e ((Real.sqrt lam * u) ^ 2 / 2) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        congr 1; rw [mul_pow, hsq_sq]
      rw [h1, hcomp hsq.ne', Complex.real_smul, mul_neg]
      simp [Complex.ofReal_inv]
    rw [hrew, div_eq_inv_mul, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsq]
    have hu := fresnel_unit (mul_pos hsq hL)
    calc (Real.sqrt lam)⁻¹ * ‖(∫ v in (-(Real.sqrt lam * L))..(Real.sqrt lam * L), e (v ^ 2 / 2)) - e (1 / 8)‖
        ≤ (Real.sqrt lam)⁻¹ * (2 / (Real.pi * (Real.sqrt lam * L))) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 2 / (Real.pi * lam * L) := by
          have hsq' : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
          field_simp [Real.pi_ne_zero, hlam.ne', hsq.ne', hL.ne']
          linarith [hsq']
  rcases hσ with rfl | rfl
  · simpa using hpos
  · have hci : IntervalIntegrable (fun u : ℝ => e (lam * u ^ 2 / 2)) volume (-L) L :=
      (continuous_e.comp (by fun_prop)).intervalIntegrable (-L) L
    have hconj : (∫ u in (-L)..L, e (-1 * lam * u ^ 2 / 2)) - e (-1 / 8) / (Real.sqrt lam : ℂ) =
        starRingEnd ℂ ((∫ u in (-L)..L, e (lam * u ^ 2 / 2)) - e (1 / 8) / (Real.sqrt lam : ℂ)) := by
      rw [map_sub, map_div₀, Complex.conj_ofReal, ← e_neg, ← intervalIntegral_conj hci]
      congr 1
      · refine intervalIntegral.integral_congr fun u _ => ?_
        rw [← e_neg]; congr 1; ring
      · congr 1; ring
    rw [hconj, RCLike.norm_conj]
    exact hpos

/-- Cubic Taylor remainder bound via three integrations: for `C^3` `φ` with `|φ'''| ≤ M₃` on `[a, b]`. -/
lemma cubic_taylor_bound {a b t₀ M₃ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (_hM₃ : 0 ≤ M₃)
    {φ φ' φ'' φ''' : ℝ → ℝ}
    (h1 : ∀ t ∈ uIcc a b, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ uIcc a b, HasDerivAt φ' (φ'' t) t)
    (h3 : ∀ t ∈ uIcc a b, HasDerivAt φ'' (φ''' t) t)
    (h3c : ContinuousOn φ''' (uIcc a b))
    (hbd : ∀ t ∈ Icc a b, |φ''' t| ≤ M₃) :
    ∀ t ∈ Icc a b,
      |φ t - (φ t₀ + φ' t₀ * (t - t₀) + φ'' t₀ / 2 * (t - t₀) ^ 2)| ≤ M₃ / 6 * |t - t₀| ^ 3 := by
  have h2c : ContinuousOn φ'' (uIcc a b) := fun t ht => (h3 t ht).continuousAt.continuousWithinAt
  have h1c : ContinuousOn φ' (uIcc a b) := fun t ht => (h2 t ht).continuousAt.continuousWithinAt
  have h0c : ContinuousOn φ (uIcc a b) := fun t ht => (h1 t ht).continuousAt.continuousWithinAt
  -- Step 1: `|φ''(x) - φ''(t₀)| ≤ M₃ * |x - t₀|`.
  have hstep1 : ∀ x ∈ Icc a b, |φ'' x - φ'' t₀| ≤ M₃ * |x - t₀| := by
    intro x hx
    have hsub : uIcc t₀ x ⊆ uIcc a b := by rw [uIcc_of_le hab]; exact uIcc_subset_Icc ht₀ hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => h3 u (hsub hu)) (h3c.mono hsub).intervalIntegrable
    rw [← hftc, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := φ''') (C := M₃) fun u hu => by
      have hu' : u ∈ Icc a b := by
        rw [← Set.uIcc_of_le hab]; exact hsub (Set.uIoc_subset_uIcc hu)
      rw [Real.norm_eq_abs]
      exact hbd u hu'
    simpa [mul_comm] using hle
  -- Step 2: `|φ'(x) - φ'(t₀) - φ''(t₀)*(x - t₀)| ≤ M₃ / 2 * (x - t₀)^2`.
  have hstep2 : ∀ x ∈ Icc a b, |φ' x - φ' t₀ - φ'' t₀ * (x - t₀)| ≤ M₃ / 2 * (x - t₀) ^ 2 := by
    intro x hx
    have hsub : uIcc t₀ x ⊆ uIcc a b := by rw [Set.uIcc_of_le hab]; exact uIcc_subset_Icc ht₀ hx
    let r1 : ℝ → ℝ := fun u => φ' u - φ' t₀ - φ'' t₀ * (u - t₀)
    have hr1 : ∀ u ∈ uIcc t₀ x, HasDerivAt r1 (φ'' u - φ'' t₀) u := by
      intro u hu
      have hd1 := h2 u (hsub hu)
      have hd2 : HasDerivAt (fun s : ℝ => φ' t₀) 0 u := hasDerivAt_const u _
      have hd3 : HasDerivAt (fun s : ℝ => φ'' t₀ * (s - t₀)) (φ'' t₀) u := by
        have := ((hasDerivAt_id u).fun_sub (hasDerivAt_const u t₀)).const_mul (φ'' t₀)
        simpa using this
      exact ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv (by ring)
    have hrc : ContinuousOn (fun u => φ'' u - φ'' t₀) (uIcc t₀ x) :=
      (h2c.mono hsub).sub continuousOn_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hr1 hrc.intervalIntegrable
    have hr10 : r1 t₀ = 0 := by simp [r1]
    rw [hr10, sub_zero] at hftc
    change |r1 x| ≤ _
    rw [← hftc]
    rcases le_total t₀ x with htx | hxt
    · have hmono : |∫ u in t₀..x, (φ'' u - φ'' t₀)| ≤ ∫ u in t₀..x, M₃ * (u - t₀) := by
        calc |∫ u in t₀..x, (φ'' u - φ'' t₀)|
            ≤ ∫ u in t₀..x, |φ'' u - φ'' t₀| :=
              intervalIntegral.abs_integral_le_integral_abs htx
          _ ≤ ∫ u in t₀..x, M₃ * (u - t₀) := by
              refine intervalIntegral.integral_mono_on htx hrc.abs.intervalIntegrable
                ((by fun_prop : Continuous _).intervalIntegrable t₀ x) fun u hu => ?_
              have hu' : u ∈ Icc a b := ⟨le_trans ht₀.1 hu.1, le_trans hu.2 hx.2⟩
              have h1' := hstep1 u hu'
              rwa [abs_of_nonneg (sub_nonneg.mpr hu.1)] at h1'
      have hint_val : ∫ u in t₀..x, M₃ * (u - t₀) = M₃ / 2 * (x - t₀) ^ 2 := by
        have hd : ∀ u ∈ uIcc t₀ x, HasDerivAt (fun s : ℝ => M₃ / 2 * (s - t₀) ^ 2) (M₃ * (u - t₀)) u := by
          intro u _
          have := (((hasDerivAt_id u).fun_sub (hasDerivAt_const u t₀)).fun_pow 2).const_mul (M₃ / 2)
          exact this.congr_deriv (by simp [id]; ring)
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous _).intervalIntegrable t₀ x)
        simpa using h
      linarith
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hmono : |∫ u in x..t₀, (φ'' u - φ'' t₀)| ≤ ∫ u in x..t₀, M₃ * (t₀ - u) := by
        calc |∫ u in x..t₀, (φ'' u - φ'' t₀)|
            ≤ ∫ u in x..t₀, |φ'' u - φ'' t₀| :=
              intervalIntegral.abs_integral_le_integral_abs hxt
          _ ≤ ∫ u in x..t₀, M₃ * (t₀ - u) := by
              refine intervalIntegral.integral_mono_on hxt
                ((h2c.mono (by rw [Set.uIcc_comm]; exact hsub)).sub continuousOn_const).abs.intervalIntegrable
                ((by fun_prop : Continuous _).intervalIntegrable x t₀) fun u hu => ?_
              have hu' : u ∈ Icc a b := ⟨le_trans hx.1 hu.1, le_trans hu.2 ht₀.2⟩
              have h1' := hstep1 u hu'
              rw [abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub] at h1'
              exact h1'
      have hint_val : ∫ u in x..t₀, M₃ * (t₀ - u) = M₃ / 2 * (x - t₀) ^ 2 := by
        have hd : ∀ u ∈ uIcc x t₀, HasDerivAt (fun s : ℝ => -(M₃ / 2 * (t₀ - s) ^ 2)) (M₃ * (t₀ - u)) u := by
          intro u _
          have := ((((hasDerivAt_const u t₀).fun_sub (hasDerivAt_id u)).fun_pow 2).const_mul (M₃ / 2)).neg
          exact this.congr_deriv (by simp [id]; ring)
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous _).intervalIntegrable x t₀)
        have hring : -(M₃ / 2 * (t₀ - t₀) ^ 2) - -(M₃ / 2 * (t₀ - x) ^ 2) = M₃ / 2 * (x - t₀) ^ 2 := by ring
        linarith
      linarith
  -- Step 3: integrate once more.
  intro t ht
  have hsub : uIcc t₀ t ⊆ uIcc a b := by rw [Set.uIcc_of_le hab]; exact uIcc_subset_Icc ht₀ ht
  let r2 : ℝ → ℝ := fun u => φ u - (φ t₀ + φ' t₀ * (u - t₀) + φ'' t₀ / 2 * (u - t₀) ^ 2)
  have hr2 : ∀ u ∈ uIcc t₀ t, HasDerivAt r2 (φ' u - φ' t₀ - φ'' t₀ * (u - t₀)) u := by
    intro u hu
    have hd0 := h1 u (hsub hu)
    have hd1 : HasDerivAt (fun _ : ℝ => φ t₀) 0 u := hasDerivAt_const u _
    have hd2 : HasDerivAt (fun s : ℝ => φ' t₀ * (s - t₀)) (φ' t₀) u := by
      have := ((hasDerivAt_id u).fun_sub (hasDerivAt_const u t₀)).const_mul (φ' t₀)
      simpa using this
    have hd3 : HasDerivAt (fun s : ℝ => φ'' t₀ / 2 * (s - t₀) ^ 2) (φ'' t₀ * (u - t₀)) u := by
      have := (((hasDerivAt_id u).fun_sub (hasDerivAt_const u t₀)).fun_pow 2).const_mul (φ'' t₀ / 2)
      exact this.congr_deriv (by simp [id]; ring)
    exact (hd0.fun_sub ((hd1.fun_add hd2).fun_add hd3)).congr_deriv (by ring)
  have hrc : ContinuousOn (fun u => φ' u - φ' t₀ - φ'' t₀ * (u - t₀)) (uIcc t₀ t) :=
    ((h1c.mono hsub).sub continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hr2 hrc.intervalIntegrable
  have hr20 : r2 t₀ = 0 := by simp [r2]
  rw [hr20, sub_zero] at hftc
  change |r2 t| ≤ _
  rw [← hftc]
  rcases le_total t₀ t with htt | htt
  · rw [abs_of_nonneg (sub_nonneg.mpr htt)]
    have hmono : |∫ u in t₀..t, (φ' u - φ' t₀ - φ'' t₀ * (u - t₀))| ≤
        ∫ u in t₀..t, M₃ / 2 * (u - t₀) ^ 2 := by
      calc |∫ u in t₀..t, (φ' u - φ' t₀ - φ'' t₀ * (u - t₀))|
          ≤ ∫ u in t₀..t, |φ' u - φ' t₀ - φ'' t₀ * (u - t₀)| :=
            intervalIntegral.abs_integral_le_integral_abs htt
        _ ≤ ∫ u in t₀..t, M₃ / 2 * (u - t₀) ^ 2 := by
            refine intervalIntegral.integral_mono_on htt hrc.abs.intervalIntegrable
              ((by fun_prop : Continuous _).intervalIntegrable t₀ t) fun u hu => ?_
            exact hstep2 u ⟨le_trans ht₀.1 hu.1, le_trans hu.2 ht.2⟩
    have hint_val : ∫ u in t₀..t, M₃ / 2 * (u - t₀) ^ 2 = M₃ / 6 * (t - t₀) ^ 3 := by
      have hd : ∀ u ∈ uIcc t₀ t, HasDerivAt (fun s : ℝ => M₃ / 6 * (s - t₀) ^ 3)
          (M₃ / 2 * (u - t₀) ^ 2) u := by
        intro u _
        have := (((hasDerivAt_id u).fun_sub (hasDerivAt_const u t₀)).fun_pow 3).const_mul (M₃ / 6)
        exact this.congr_deriv (by simp [id]; ring)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable t₀ t)
      simpa using h
    linarith
  · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos (sub_nonpos.mpr htt), neg_sub]
    have hmono : |∫ u in t..t₀, (φ' u - φ' t₀ - φ'' t₀ * (u - t₀))| ≤
        ∫ u in t..t₀, M₃ / 2 * (t₀ - u) ^ 2 := by
      calc |∫ u in t..t₀, (φ' u - φ' t₀ - φ'' t₀ * (u - t₀))|
          ≤ ∫ u in t..t₀, |φ' u - φ' t₀ - φ'' t₀ * (u - t₀)| :=
            intervalIntegral.abs_integral_le_integral_abs htt
        _ ≤ ∫ u in t..t₀, M₃ / 2 * (t₀ - u) ^ 2 := by
            refine intervalIntegral.integral_mono_on htt
              (((h1c.mono (by rw [Set.uIcc_comm]; exact hsub)).sub continuousOn_const).sub
                (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).abs.intervalIntegrable
              ((by fun_prop : Continuous _).intervalIntegrable t t₀) fun u hu => ?_
            have h2' := hstep2 u ⟨le_trans ht.1 hu.1, le_trans hu.2 ht₀.2⟩
            have hsq : (u - t₀) ^ 2 = (t₀ - u) ^ 2 := by ring
            rwa [hsq] at h2'
    have hint_val : ∫ u in t..t₀, M₃ / 2 * (t₀ - u) ^ 2 = M₃ / 6 * (t₀ - t) ^ 3 := by
      have hd : ∀ u ∈ uIcc t t₀, HasDerivAt (fun s : ℝ => -(M₃ / 6 * (t₀ - s) ^ 3))
          (M₃ / 2 * (t₀ - u) ^ 2) u := by
        intro u _
        have := ((((hasDerivAt_const u t₀).fun_sub (hasDerivAt_id u)).fun_pow 3).const_mul (M₃ / 6)).neg
        exact this.congr_deriv (by simp [id]; ring)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable t t₀)
      have hring : -(M₃ / 6 * (t₀ - t₀) ^ 3) - -(M₃ / 6 * (t₀ - t) ^ 3) = M₃ / 6 * (t₀ - t) ^ 3 := by ring
      linarith
    linarith

/-- Quantitative interior stationary phase approximation on `[a, b]` around `t_* ∈ [a + L, b - L]`. -/
lemma stationary_phase_interior {a b t_star s N L σ c_lo M₃ : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hc : 0 < c_lo) (hM₃ : 0 ≤ M₃)
    (hσ : σ = 1 ∨ σ = -1)
    (haL : a + L ≤ t_star) (hbL : t_star ≤ b - L)
    {φ φ' φ'' φ''' : ℝ → ℝ}
    (h1 : ∀ t ∈ uIcc a b, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ uIcc a b, HasDerivAt φ' (φ'' t) t)
    (h3 : ∀ t ∈ uIcc a b, HasDerivAt φ'' (φ''' t) t)
    (h3c : ContinuousOn φ''' (uIcc a b))
    (hcrit : φ' t_star = s)
    (hcurv : ∀ t ∈ Icc a b, c_lo ≤ σ * φ'' t)
    (hbd3 : ∀ t ∈ Icc a b, |φ''' t| ≤ M₃) :
    ‖(∫ t in a..b, e (N * φ t - N * s * t)) -
      (e (σ / 8) / (Real.sqrt (N * |φ'' t_star|) : ℂ)) * e (N * φ t_star - N * s * t_star)‖ ≤
      6 / (Real.pi * c_lo * N * L) + (2 * Real.pi * M₃ / 3) * N * L ^ 4 := by
  have hab : a ≤ b := by linarith
  have ht_mem : t_star ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hlm : t_star - L ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hrm : t_star + L ∈ Icc a b := ⟨by linarith, by linarith⟩
  have h2c : ContinuousOn φ'' (uIcc a b) := fun t ht => (h3 t ht).continuousAt.continuousWithinAt
  have h0c : ContinuousOn φ (uIcc a b) := fun t ht => (h1 t ht).continuousAt.continuousWithinAt
  let ψ : ℝ → ℝ := fun t => N * φ t - N * s * t
  let ψ' : ℝ → ℝ := fun t => N * φ' t - N * s
  let ψ'' : ℝ → ℝ := fun t => N * φ'' t
  have hψ1 : ∀ t ∈ uIcc a b, HasDerivAt ψ (ψ' t) t := fun t ht => by
    have hd1 := (h1 t ht).const_mul N
    have hd2 : HasDerivAt (fun x : ℝ => N * s * x) (N * s) t := by
      simpa using (hasDerivAt_id t).const_mul (N * s)
    exact hd1.fun_sub hd2
  have hψ2 : ∀ t ∈ uIcc a b, HasDerivAt ψ' (ψ'' t) t := fun t ht => by
    exact ((h2 t ht).const_mul N).fun_sub (hasDerivAt_const t (N * s)) |>.congr_deriv (by ring)
  have hψ2c : ContinuousOn ψ'' (uIcc a b) := continuousOn_const.mul h2c
  have hsign : (∀ t ∈ Icc a b, 0 ≤ ψ'' t) ∨ (∀ t ∈ Icc a b, ψ'' t ≤ 0) := by
    rcases hσ with rfl | rfl
    · left; intro t ht; dsimp only [ψ'']; have := hcurv t ht; nlinarith
    · right; intro t ht; dsimp only [ψ'']; have := hcurv t ht; nlinarith
  have hmon : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      N * c_lo * (y - x) ≤ σ * (ψ' y - ψ' x) := by
    intro x hx y hy hxy
    have hsub : uIcc x y ⊆ uIcc a b := by
      rw [uIcc_of_le hxy, uIcc_of_le hab]; exact Icc_subset_Icc hx.1 hy.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (hψ2 t (hsub ht)).const_mul σ)
      ((continuousOn_const.mul (hψ2c.mono hsub)).intervalIntegrable)
    have heq : σ * (ψ' y - ψ' x) = ∫ t in x..y, σ * ψ'' t := by linarith
    rw [heq]
    calc N * c_lo * (y - x) = ∫ _ in x..y, N * c_lo := by simp [mul_comm, mul_assoc]
      _ ≤ ∫ t in x..y, σ * ψ'' t := by
          refine intervalIntegral.integral_mono_on hxy intervalIntegrable_const
            ((continuousOn_const.mul (hψ2c.mono hsub)).intervalIntegrable) fun t ht => ?_
          dsimp only [ψ'']
          have h1' := hcurv t ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
          nlinarith
  have hψ'_star : ψ' t_star = 0 := by dsimp only [ψ']; rw [hcrit]; ring
  have habs_σ : ∀ z : ℝ, |σ * z| = |z| := fun z => by
    rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
  have he_int : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → IntervalIntegrable (fun t => e (ψ t)) volume x y := by
    intro x y hx hy
    have hψc : ContinuousOn ψ (uIcc a b) :=
      (continuousOn_const.mul h0c).sub (continuousOn_const.mul continuousOn_id)
    refine (continuous_e.comp_continuousOn (hψc.mono ?_)).intervalIntegrable
    rw [Set.uIcc_of_le hab]; exact uIcc_subset_Icc hx hy
  have hsplit : ∫ t in a..b, e (ψ t) =
      ((∫ t in a..(t_star - L), e (ψ t)) + (∫ t in (t_star - L)..(t_star + L), e (ψ t))) +
        (∫ t in (t_star + L)..b, e (ψ t)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (he_int a (t_star - L) ⟨le_rfl, hab⟩ hlm)
          (he_int (t_star - L) (t_star + L) hlm hrm),
        intervalIntegral.integral_add_adjacent_intervals (he_int a (t_star + L) ⟨le_rfl, hab⟩ hrm)
          (he_int (t_star + L) b hrm ⟨hab, le_rfl⟩)]
  -- Outer left integral bound.
  have hleft : ‖∫ t in a..(t_star - L), e (ψ t)‖ ≤ 2 / (Real.pi * c_lo * N * L) := by
    have hsub : uIcc a (t_star - L) ⊆ uIcc a b := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hab]; exact Icc_subset_Icc le_rfl (by linarith)
    have hbd_l : ∀ t ∈ Icc a (t_star - L), N * c_lo * L ≤ |ψ' t| := by
      intro t ht
      have hm := hmon t ⟨ht.1, le_trans ht.2 (by linarith)⟩ t_star ht_mem (by linarith [ht.2])
      rw [hψ'_star, zero_sub, mul_neg] at hm
      have hge : N * c_lo * L ≤ -(σ * ψ' t) := by
        have hnc : 0 < N * c_lo := mul_pos hN hc
        have hdist : L ≤ t_star - t := by linarith [ht.2]
        nlinarith
      calc N * c_lo * L ≤ -(σ * ψ' t) := hge
        _ ≤ |-(σ * ψ' t)| := le_abs_self _
        _ = |ψ' t| := by rw [abs_neg, habs_σ]
    have h := norm_integral_e_le_of_deriv_ge (by linarith : a ≤ t_star - L) (by positivity)
      (fun t ht => hψ1 t (hsub ht)) (fun t ht => hψ2 t (hsub ht)) (hψ2c.mono hsub)
      (hsign.imp (fun hp t ht => hp t ⟨ht.1, le_trans ht.2 (by linarith)⟩)
        (fun hn t ht => hn t ⟨ht.1, le_trans ht.2 (by linarith)⟩)) hbd_l
    refine h.trans_eq (by ring)
  -- Outer right integral bound.
  have hright : ‖∫ t in (t_star + L)..b, e (ψ t)‖ ≤ 2 / (Real.pi * c_lo * N * L) := by
    have hsub : uIcc (t_star + L) b ⊆ uIcc a b := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hab]; exact Icc_subset_Icc (by linarith) le_rfl
    have hbd_r : ∀ t ∈ Icc (t_star + L) b, N * c_lo * L ≤ |ψ' t| := by
      intro t ht
      have hm := hmon t_star ht_mem t ⟨le_trans (by linarith) ht.1, ht.2⟩ (by linarith [ht.1])
      rw [hψ'_star, sub_zero] at hm
      have hge : N * c_lo * L ≤ σ * ψ' t := by
        have hnc : 0 < N * c_lo := mul_pos hN hc
        have hdist : L ≤ t - t_star := by linarith [ht.1]
        nlinarith
      calc N * c_lo * L ≤ σ * ψ' t := hge
        _ ≤ |σ * ψ' t| := le_abs_self _
        _ = |ψ' t| := habs_σ _
    have h := norm_integral_e_le_of_deriv_ge (by linarith : t_star + L ≤ b) (by positivity)
      (fun t ht => hψ1 t (hsub ht)) (fun t ht => hψ2 t (hsub ht)) (hψ2c.mono hsub)
      (hsign.imp (fun hp t ht => hp t ⟨le_trans (by linarith) ht.1, ht.2⟩)
        (fun hn t ht => hn t ⟨le_trans (by linarith) ht.1, ht.2⟩)) hbd_r
    refine h.trans_eq (by ring)
  -- Middle integral `[t_star - L, t_star + L]`: Taylor approximation + truncated Fresnel.
  have habs_curv : |φ'' t_star| = σ * φ'' t_star := by
    have hpos_curv : 0 < σ * φ'' t_star := lt_of_lt_of_le hc (hcurv t_star ht_mem)
    rw [← habs_σ (φ'' t_star), abs_of_pos hpos_curv]
  have hcurv_eq : φ'' t_star = σ * |φ'' t_star| := by
    rw [habs_curv, ← mul_assoc]
    rcases hσ with rfl | rfl <;> ring
  have hlam_pos : 0 < N * |φ'' t_star| := by
    rw [habs_curv]; exact mul_pos hN (lt_of_lt_of_le hc (hcurv t_star ht_mem))
  have hlam_ge : N * c_lo ≤ N * |φ'' t_star| := by
    rw [habs_curv]; exact mul_le_mul_of_nonneg_left (hcurv t_star ht_mem) hN.le
  let quad : ℝ → ℝ := fun t =>
    ψ t_star + σ * (N * |φ'' t_star|) * (t - t_star) ^ 2 / 2
  have hmid_taylor :
      ‖(∫ t in (t_star - L)..(t_star + L), e (ψ t)) -
        (∫ t in (t_star - L)..(t_star + L), e (quad t))‖ ≤
      (2 * Real.pi * M₃ / 3) * N * L ^ 4 := by
    have hquad_int : IntervalIntegrable (fun t => e (quad t)) volume (t_star - L) (t_star + L) :=
      (continuous_e.comp (by unfold quad; fun_prop : Continuous quad)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (he_int _ _ hlm hrm) hquad_int]
    have hcub := cubic_taylor_bound hab ht_mem hM₃ h1 h2 h3 h3c hbd3
    have hpt : ∀ t ∈ uIoc (t_star - L) (t_star + L),
        ‖e (ψ t) - e (quad t)‖ ≤ (Real.pi * M₃ / 3) * N * L ^ 3 := by
      intro t ht
      rw [uIoc_of_le (by linarith)] at ht
      have ht_ab : t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hdiff_eq : ψ t - quad t =
          N * (φ t - (φ t_star + φ' t_star * (t - t_star) + φ'' t_star / 2 * (t - t_star) ^ 2)) := by
        dsimp only [ψ, quad]
        rw [hcrit, habs_curv]
        rcases hσ with rfl | rfl <;> ring
      have hrem := hcub t ht_ab
      have hdist : |t - t_star| ≤ L := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hdist3 : |t - t_star| ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hdist 3
      calc ‖e (ψ t) - e (quad t)‖
          ≤ 2 * Real.pi * |ψ t - quad t| := norm_e_sub_e_le _ _
        _ = 2 * Real.pi * (N * |φ t - (φ t_star + φ' t_star * (t - t_star) +
              φ'' t_star / 2 * (t - t_star) ^ 2)|) := by
            rw [hdiff_eq, abs_mul, abs_of_pos hN]
        _ ≤ 2 * Real.pi * (N * (M₃ / 6 * |t - t_star| ^ 3)) := by
            gcongr
        _ ≤ 2 * Real.pi * (N * (M₃ / 6 * L ^ 3)) := by
            gcongr
        _ = (Real.pi * M₃ / 3) * N * L ^ 3 := by ring
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(t_star + L) - (t_star - L)| = 2 * L := by
      rw [show (t_star + L) - (t_star - L) = 2 * L by ring, abs_of_pos (by positivity)]
    rw [hlen] at h
    linarith
  have hmid_fresnel :
      ‖(∫ t in (t_star - L)..(t_star + L), e (quad t)) -
        (e (σ / 8) / (Real.sqrt (N * |φ'' t_star|) : ℂ)) * e (ψ t_star)‖ ≤
      2 / (Real.pi * c_lo * N * L) := by
    have hshift : ∫ t in (t_star - L)..(t_star + L), e (quad t) =
        e (ψ t_star) * ∫ u in (-L)..L, e (σ * (N * |φ'' t_star|) * u ^ 2 / 2) := by
      have h1' : ∫ t in (t_star - L)..(t_star + L), e (quad t) =
          e (ψ t_star) * ∫ t in (t_star - L)..(t_star + L),
            e (σ * (N * |φ'' t_star|) * (t - t_star) ^ 2 / 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp only [quad]
        exact OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add _ _
      rw [h1']
      congr 1
      have hsub := intervalIntegral.integral_comp_sub_right
        (f := fun u : ℝ => e (σ * (N * |φ'' t_star|) * u ^ 2 / 2)) t_star
        (a := t_star - L) (b := t_star + L)
      simpa [sub_sub_cancel_left, add_sub_cancel_left] using hsub
    rw [hshift, mul_comm (e (σ / 8) / (Real.sqrt (N * |φ'' t_star|) : ℂ)), ← mul_sub,
      norm_mul, norm_e, one_mul]
    have hf := truncated_fresnel_bound hσ hlam_pos hL
    refine hf.trans ?_
    have hden_pos : 0 < Real.pi * (N * c_lo) * L := by positivity
    have hden_le : Real.pi * (N * c_lo) * L ≤ Real.pi * (N * |φ'' t_star|) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_ge Real.pi_pos.le) hL.le
    calc 2 / (Real.pi * (N * |φ'' t_star|) * L)
        ≤ 2 / (Real.pi * (N * c_lo) * L) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
      _ = 2 / (Real.pi * c_lo * N * L) := by ring
  -- Combine all four error terms.
  have hcombine : (∫ t in a..b, e (ψ t)) -
      (e (σ / 8) / (Real.sqrt (N * |φ'' t_star|) : ℂ)) * e (ψ t_star) =
      (∫ t in a..(t_star - L), e (ψ t)) + (∫ t in (t_star + L)..b, e (ψ t)) +
      ((∫ t in (t_star - L)..(t_star + L), e (ψ t)) -
        (∫ t in (t_star - L)..(t_star + L), e (quad t))) +
      ((∫ t in (t_star - L)..(t_star + L), e (quad t)) -
        (e (σ / 8) / (Real.sqrt (N * |φ'' t_star|) : ℂ)) * e (ψ t_star)) := by
    rw [hsplit]; ring
  change ‖(∫ t in a..b, e (ψ t)) -
      (e (σ / 8) / (Real.sqrt (N * |φ'' t_star|) : ℂ)) * e (ψ t_star)‖ ≤ _
  rw [hcombine]
  have hsum6 : 2 / (Real.pi * c_lo * N * L) + 2 / (Real.pi * c_lo * N * L) +
      2 / (Real.pi * c_lo * N * L) = 6 / (Real.pi * c_lo * N * L) := by ring
  set A₁ := ∫ t in a..(t_star - L), e (ψ t)
  set A₂ := ∫ t in (t_star + L)..b, e (ψ t)
  set A₃ := (∫ t in (t_star - L)..(t_star + L), e (ψ t)) -
      ∫ t in (t_star - L)..(t_star + L), e (quad t)
  set A₄ := (∫ t in (t_star - L)..(t_star + L), e (quad t)) -
      e (σ / 8) / (Real.sqrt (N * |φ'' t_star|) : ℂ) * e (ψ t_star)
  have ht1 : ‖A₁ + A₂ + A₃ + A₄‖ ≤ ‖A₁ + A₂ + A₃‖ + ‖A₄‖ := norm_add_le _ _
  have ht2 : ‖A₁ + A₂ + A₃‖ ≤ ‖A₁ + A₂‖ + ‖A₃‖ := norm_add_le _ _
  have ht3 : ‖A₁ + A₂‖ ≤ ‖A₁‖ + ‖A₂‖ := norm_add_le _ _
  linarith

/- ### Section 4: Telescoping `C^4` blends, even 1-periodic extension, and wave construction -/

/-- Smooth telescoping blend across ordered transition windows `[c k, c k + τ]`:
agrees with `h 0` on `(-∞, c 0]`, with `h (k + 1)` on `[c k + τ, c (k + 1)]`, and blends smoothly
via `chi ((t - c k) / τ)` on `[c k, c k + τ]`. -/
def teleBlend (P : ℕ) (h : Fin (P + 1) → ℝ → ℝ) (c : Fin P → ℝ) (τ : ℝ) (t : ℝ) : ℝ :=
  h 0 t + ∑ k : Fin P, chi ((t - c k) / τ) * (h k.succ t - h k.castSucc t)

lemma contDiff_teleBlend {P : ℕ} {n : ℕ} (hn : n ≤ 5) {h : Fin (P + 1) → ℝ → ℝ}
    {c : Fin P → ℝ} {τ : ℝ} (hh : ∀ j, ContDiff ℝ (n : WithTop ℕ∞) (h j)) :
    ContDiff ℝ (n : WithTop ℕ∞) (teleBlend P h c τ) := by
  unfold teleBlend
  refine (hh 0).add (ContDiff.sum fun k _ => ?_)
  have hchi : ContDiff ℝ (n : WithTop ℕ∞) (fun t : ℝ => chi ((t - c k) / τ)) :=
    (contDiff_chi.of_le (by norm_cast)).comp ((contDiff_id.sub contDiff_const).div_const τ)
  exact hchi.mul ((hh k.succ).sub (hh k.castSucc))

/-- Telescoping evaluation: when `c` is strictly separated by `τ`, `teleBlend` collapses to `h 0`
before `c 0`, `h j` between `c (j-1) + τ` and `c j`, and a single blend on `[c k, c k + τ]`. -/
lemma teleBlend_eq_of_split {P : ℕ} {h : Fin (P + 1) → ℝ → ℝ} {c : Fin P → ℝ} {τ t : ℝ}
    (hτ : 0 < τ) (m : ℕ) (hm : m ≤ P)
    (hlo : ∀ k : Fin P, k.val < m → c k + τ ≤ t)
    (hhi : ∀ k : Fin P, m ≤ k.val → t ≤ c k) :
    teleBlend P h c τ t = h ⟨m, Nat.lt_succ_of_le hm⟩ t := by
  unfold teleBlend
  have hterm : ∀ k : Fin P,
      chi ((t - c k) / τ) * (h k.succ t - h k.castSucc t) =
        if k.val < m then h k.succ t - h k.castSucc t else 0 := by
    intro k
    split_ifs with hk
    · have hge : 1 ≤ (t - c k) / τ := (one_le_div hτ).mpr (by linarith [hlo k hk])
      rw [chi_of_one_le hge, one_mul]
    · have hle : (t - c k) / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hhi k (not_lt.mp hk)]) hτ.le
      rw [chi_of_le_zero hle, zero_mul]
  simp_rw [hterm]
  -- Prove by induction on `m` that `h 0 t + ∑_{k < m} (h (k+1) t - h k t) = h m t`.
  have hsum_eq : ∀ q (hq : q ≤ P),
      h 0 t + ∑ k : Fin P, (if k.val < q then h k.succ t - h k.castSucc t else 0) =
        h ⟨q, Nat.lt_succ_of_le hq⟩ t := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      have hq' : q < P := hq
      have hsplit_if : ∀ k : Fin P,
          (if k.val < q + 1 then h k.succ t - h k.castSucc t else 0) =
            (if k.val < q then h k.succ t - h k.castSucc t else 0) +
            (if k = ⟨q, hq'⟩ then h k.succ t - h k.castSucc t else 0) := by
        intro k
        by_cases hk : k.val < q
        · have hne : k ≠ ⟨q, hq'⟩ := fun heq => by
            have := congrArg Fin.val heq; simp at this; omega
          have hlt : k.val < q + 1 := by omega
          simp [hk, hne, hlt]
        · by_cases heq : k = ⟨q, hq'⟩
          · subst heq; simp
          · have hnot : ¬ k.val < q + 1 := by
              intro h1
              apply heq
              exact Fin.ext (by
                have hk' : q ≤ k.val := not_lt.mp hk
                simp; omega)
            simp [hk, heq, hnot]
      simp_rw [hsplit_if, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hprev := ih (Nat.le_of_lt hq')
      change h 0 t + ((∑ k : Fin P, if k.val < q then h k.succ t - h k.castSucc t else 0) +
          (h ⟨q + 1, Nat.lt_succ_of_le hq⟩ t - h ⟨q, Nat.lt_succ_of_le (Nat.le_of_lt hq')⟩ t)) =
        h ⟨q + 1, Nat.lt_succ_of_le hq⟩ t
      linarith
  exact hsum_eq m hm

lemma teleBlend_eq_on_window {P : ℕ} {h : Fin (P + 1) → ℝ → ℝ} {c : Fin P → ℝ} {τ t : ℝ}
    (hτ : 0 < τ) (k₀ : Fin P)
    (hlo : ∀ k : Fin P, k.val < k₀.val → c k + τ ≤ t)
    (hhi : ∀ k : Fin P, k₀.val < k.val → t ≤ c k) :
    teleBlend P h c τ t =
      (1 - chi ((t - c k₀) / τ)) * h k₀.castSucc t + chi ((t - c k₀) / τ) * h k₀.succ t := by
  unfold teleBlend
  have hterm : ∀ k : Fin P,
      chi ((t - c k) / τ) * (h k.succ t - h k.castSucc t) =
        (if k.val < k₀.val then h k.succ t - h k.castSucc t else 0) +
        (if k = k₀ then chi ((t - c k₀) / τ) * (h k₀.succ t - h k₀.castSucc t) else 0) := by
    intro k
    by_cases hlt : k.val < k₀.val
    · have hne : k ≠ k₀ := fun heq => by subst heq; omega
      have hge : 1 ≤ (t - c k) / τ := (one_le_div hτ).mpr (by linarith [hlo k hlt])
      simp [hlt, hne, chi_of_one_le hge]
    · by_cases heq : k = k₀
      · subst heq; simp
      · have hgt : k₀.val < k.val := Nat.lt_of_le_of_ne (not_lt.mp hlt) (fun he => heq (Fin.ext he.symm))
        have hle : (t - c k) / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hhi k hgt]) hτ.le
        rw [if_neg hlt, if_neg heq, chi_of_le_zero hle]
        ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsum_eq : ∀ q (hq : q ≤ P),
      h 0 t + ∑ k : Fin P, (if k.val < q then h k.succ t - h k.castSucc t else 0) =
        h ⟨q, Nat.lt_succ_of_le hq⟩ t := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      have hq' : q < P := hq
      have hsplit_if : ∀ k : Fin P,
          (if k.val < q + 1 then h k.succ t - h k.castSucc t else 0) =
            (if k.val < q then h k.succ t - h k.castSucc t else 0) +
            (if k = ⟨q, hq'⟩ then h k.succ t - h k.castSucc t else 0) := by
        intro k
        by_cases hk : k.val < q
        · have hne : k ≠ ⟨q, hq'⟩ := fun heq => by
            have := congrArg Fin.val heq; simp at this; omega
          have hlt : k.val < q + 1 := by omega
          simp [hk, hne, hlt]
        · by_cases heq : k = ⟨q, hq'⟩
          · subst heq; simp
          · have hnot : ¬ k.val < q + 1 := fun h1 => heq (Fin.ext (by
              have hk' : q ≤ k.val := not_lt.mp hk; simp; omega))
            simp [hk, heq, hnot]
      simp_rw [hsplit_if, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hprev := ih (Nat.le_of_lt hq')
      change h 0 t + ((∑ k : Fin P, if k.val < q then h k.succ t - h k.castSucc t else 0) +
          (h ⟨q + 1, Nat.lt_succ_of_le hq⟩ t - h ⟨q, Nat.lt_succ_of_le (Nat.le_of_lt hq')⟩ t)) =
        h ⟨q + 1, Nat.lt_succ_of_le hq⟩ t
      linarith
  have hbase := hsum_eq k₀.val (Nat.le_of_lt k₀.isLt)
  change h 0 t + ((∑ k : Fin P, if k.val < k₀.val then h k.succ t - h k.castSucc t else 0) +
      chi ((t - c k₀) / τ) * (h k₀.succ t - h k₀.castSucc t)) = _
  have hcs : (⟨k₀.val, Nat.lt_succ_of_le (Nat.le_of_lt k₀.isLt)⟩ : Fin (P + 1)) = k₀.castSucc :=
    Fin.ext rfl
  rw [hcs] at hbase
  linarith

/-- Even 1-periodic extension of a function `g : ℝ → ℝ` from `[0, 1/2]` to all of `ℝ`. -/
def evenPeriodic (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if Int.fract t ≤ 1 / 2 then g (Int.fract t) else g (1 - Int.fract t)

lemma evenPeriodic_periodic (g : ℝ → ℝ) : Function.Periodic (evenPeriodic g) 1 := by
  intro t
  unfold evenPeriodic
  rw [Int.fract_add_one]

lemma evenPeriodic_eq_on_Icc {g : ℝ → ℝ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    evenPeriodic g t = g t := by
  unfold evenPeriodic
  have hf : Int.fract t = t := Int.fract_eq_self.mpr ⟨h0, by linarith⟩
  rw [hf, if_pos h1]

lemma evenPeriodic_eq_on_Icc_right {g : ℝ → ℝ} {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t < 1) :
    evenPeriodic g t = g (1 - t) := by
  unfold evenPeriodic
  have hf : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith, h1⟩
  rw [hf]
  by_cases heq : t ≤ 1 / 2
  · have : t = 1 / 2 := le_antisymm heq h0
    subst this; norm_num
  · rw [if_neg heq]

lemma evenPeriodic_symm (g : ℝ → ℝ) (t : ℝ) : evenPeriodic g (1 - t) = evenPeriodic g t := by
  unfold evenPeriodic
  by_cases hint : Int.fract t = 0
  · have h1 : Int.fract (1 - t) = 0 := by
      have hfloor : t = (⌊t⌋ : ℝ) := by linarith [Int.fract_add_floor t]
      rw [hfloor]
      have : (1 : ℝ) - (⌊t⌋ : ℝ) = ((1 - ⌊t⌋ : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.fract_intCast]
    rw [hint, h1]
  · have hpos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm hint)
    have hlt1 : Int.fract t < 1 := Int.fract_lt_one t
    have h1 : Int.fract (1 - t) = 1 - Int.fract t := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ?_⟩
      refine ⟨1 - ⌊t⌋ - 1, ?_⟩
      have := Int.fract_add_floor t
      push_cast; linarith
    rw [h1]
    by_cases hle : Int.fract t ≤ 1 / 2
    · by_cases heq : Int.fract t = 1 / 2
      · rw [heq]; norm_num
      · have hlt : Int.fract t < 1 / 2 := lt_of_le_of_ne hle heq
        have hgt : ¬ 1 - Int.fract t ≤ 1 / 2 := by linarith
        rw [if_pos hle, if_neg hgt]; ring_nf
    · have hle' : 1 - Int.fract t ≤ 1 / 2 := by linarith
      rw [if_neg hle, if_pos hle']

lemma evenPeriodic_neg (g : ℝ → ℝ) (t : ℝ) : evenPeriodic g (-t) = evenPeriodic g t := by
  have h1 := evenPeriodic_periodic g (-t)
  have h2 : -t + 1 = 1 - t := by ring
  rw [← h1, h2, evenPeriodic_symm]

/-- If `g` is `C^n` on `ℝ` and constant on `[0, ρ]` and `[1/2 - ρ, 1/2]` (`0 < ρ < 1/4`),
then `evenPeriodic g` is `C^n` on all of `ℝ`. -/
lemma contDiff_evenPeriodic {g : ℝ → ℝ} {n : ℕ} {ρ c0 c1 : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hg : ContDiff ℝ (n : WithTop ℕ∞) g)
    (hc0 : ∀ t ∈ Icc (0 : ℝ) ρ, g t = c0)
    (hc1 : ∀ t ∈ Icc (1 / 2 - ρ) (1 / 2), g t = c1) :
    ContDiff ℝ (n : WithTop ℕ∞) (evenPeriodic g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  set q : ℤ := ⌊x⌋
  set s : ℝ := Int.fract x
  have hs0 : 0 ≤ s := Int.fract_nonneg x
  have hs1 : s < 1 := Int.fract_lt_one x
  have hx_eq : x = (q : ℝ) + s := by linarith [Int.fract_add_floor x]
  -- Case 1: `s < ρ` or `1 - ρ < s` (near integer `q` or `q + 1`: locally constant `= c0`).
  by_cases hnear0 : s < ρ ∨ 1 - ρ < s
  · suffices hev : evenPeriodic g =ᶠ[𝓝 x] fun _ => c0 from
      (contDiffAt_const (c := c0)).congr_of_eventuallyEq hev
    rcases hnear0 with hs_lo | hs_hi
    · filter_upwards [Ioo_mem_nhds (by linarith : (q : ℝ) - ρ < x) (by linarith : x < (q : ℝ) + ρ)]
        with t ht
      have hper : evenPeriodic g t = evenPeriodic g (t - (q : ℝ)) := by
        simpa [sub_eq_add_neg] using ((evenPeriodic_periodic g).int_mul (-q) t).symm
      rw [hper]
      by_cases htq : (q : ℝ) ≤ t
      · rw [evenPeriodic_eq_on_Icc (by linarith) (by linarith [ht.2])]
        exact hc0 _ ⟨by linarith, by linarith [ht.2]⟩
      · rw [← evenPeriodic_neg, evenPeriodic_eq_on_Icc (by linarith) (by linarith [ht.1])]
        exact hc0 _ ⟨by linarith, by linarith [ht.1]⟩
    · filter_upwards [Ioo_mem_nhds (by linarith : (q : ℝ) + 1 - ρ < x) (by linarith : x < (q : ℝ) + 1 + ρ)]
        with t ht
      have hper : evenPeriodic g t = evenPeriodic g (t - ((q + 1 : ℤ) : ℝ)) := by
        simpa [sub_eq_add_neg] using ((evenPeriodic_periodic g).int_mul (-(q + 1)) t).symm
      rw [hper]
      push_cast at *
      by_cases htq : (q : ℝ) + 1 ≤ t
      · rw [evenPeriodic_eq_on_Icc (by linarith) (by linarith [ht.2])]
        exact hc0 _ ⟨by linarith, by linarith [ht.2]⟩
      · rw [← evenPeriodic_neg, evenPeriodic_eq_on_Icc (by linarith) (by linarith [ht.1])]
        exact hc0 _ ⟨by linarith, by linarith [ht.1]⟩
  · push Not at hnear0
    -- Case 2: `|s - 1/2| < ρ` (near `q + 1/2`: locally constant `= c1`).
    by_cases hnearhalf : 1 / 2 - ρ < s ∧ s < 1 / 2 + ρ
    · suffices hev : evenPeriodic g =ᶠ[𝓝 x] fun _ => c1 from
        (contDiffAt_const (c := c1)).congr_of_eventuallyEq hev
      filter_upwards [Ioo_mem_nhds (by linarith : (q : ℝ) + (1 / 2 - ρ) < x)
          (by linarith : x < (q : ℝ) + (1 / 2 + ρ))] with t ht
      have hper : evenPeriodic g t = evenPeriodic g (t - (q : ℝ)) := by
        simpa [sub_eq_add_neg] using ((evenPeriodic_periodic g).int_mul (-q) t).symm
      rw [hper]
      by_cases hth : t - (q : ℝ) ≤ 1 / 2
      · rw [evenPeriodic_eq_on_Icc (by linarith [ht.1]) hth]
        exact hc1 _ ⟨by linarith [ht.1], hth⟩
      · rw [evenPeriodic_eq_on_Icc_right (le_of_not_ge hth) (by linarith [ht.2])]
        exact hc1 _ ⟨by linarith [ht.2], by linarith [not_le.mp hth]⟩
    · -- Case 3: strictly in `(0, 1/2)` or strictly in `(1/2, 1)`.
      by_cases hleft : s < 1 / 2
      · have hs_gt : 0 < s := lt_of_lt_of_le hρ0 hnear0.1
        have hev : evenPeriodic g =ᶠ[𝓝 x] fun t => g (t - (q : ℝ)) := by
          filter_upwards [Ioo_mem_nhds (by linarith : (q : ℝ) < x) (by linarith : x < (q : ℝ) + 1 / 2)]
            with t ht
          have hper : evenPeriodic g t = evenPeriodic g (t - (q : ℝ)) := by
            simpa [sub_eq_add_neg] using ((evenPeriodic_periodic g).int_mul (-q) t).symm
          rw [hper, evenPeriodic_eq_on_Icc (by linarith [ht.1]) (by linarith [ht.2])]
        exact ((hg.contDiffAt).comp x (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq hev
      · have hs_gt : 1 / 2 < s := by
          rcases lt_or_eq_of_le (not_lt.mp hleft) with h | h
          · exact h
          · exfalso; exact hnearhalf ⟨by linarith, by linarith⟩
        have hev : evenPeriodic g =ᶠ[𝓝 x] fun t => g ((q : ℝ) + 1 - t) := by
          filter_upwards [Ioo_mem_nhds (by linarith : (q : ℝ) + 1 / 2 < x) (by linarith : x < (q : ℝ) + 1)]
            with t ht
          have hper : evenPeriodic g t = evenPeriodic g (t - (q : ℝ)) := by
            simpa [sub_eq_add_neg] using ((evenPeriodic_periodic g).int_mul (-q) t).symm
          rw [hper, evenPeriodic_eq_on_Icc_right (by linarith [ht.1]) (by linarith [ht.2])]
          congr 1; ring
        exact ((hg.contDiffAt).comp x (contDiffAt_const.sub contDiffAt_id)).congr_of_eventuallyEq hev

/-- On any open interval inside `(0, 1/2)`, `evenPeriodic g` has the same `iteratedDeriv` as `g`;
on `(1/2, 1)`, `|iteratedDeriv j (evenPeriodic g) t| = |iteratedDeriv j g (1 - t)|`. -/
lemma iteratedDeriv_evenPeriodic_left {g : ℝ → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) (j : ℕ) :
    iteratedDeriv j (evenPeriodic g) t = iteratedDeriv j g t := by
  have hev : evenPeriodic g =ᶠ[𝓝 t] g := by
    filter_upwards [Ioo_mem_nhds h0 h1] with s hs
    exact evenPeriodic_eq_on_Icc hs.1.le hs.2.le
  exact hev.iteratedDeriv_eq j

lemma abs_iteratedDeriv_evenPeriodic_right {g : ℝ → ℝ} {n : ℕ}
    (hg : ContDiff ℝ (n : WithTop ℕ∞) g) {t : ℝ} (h0 : 1 / 2 < t) (h1 : t < 1) {j : ℕ} (hj : j ≤ n) :
    |iteratedDeriv j (evenPeriodic g) t| = |iteratedDeriv j g (1 - t)| := by
  have hev : evenPeriodic g =ᶠ[𝓝 t] fun s => g (1 - s) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with s hs
    exact evenPeriodic_eq_on_Icc_right hs.1.le hs.2
  rw [hev.iteratedDeriv_eq j]
  have hcomp : ∀ (k : ℕ), k ≤ n → ∀ (x : ℝ),
      iteratedDeriv k (fun s => g (1 - s)) x = (-1 : ℝ) ^ k * iteratedDeriv k g (1 - x) := by
    intro k
    induction k with
    | zero => intro _ x; simp
    | succ k ih =>
      intro hk x
      rw [iteratedDeriv_succ, show iteratedDeriv k (fun s => g (1 - s)) =
          fun s => (-1 : ℝ) ^ k * iteratedDeriv k g (1 - s) from funext (ih (by omega))]
      rw [deriv_const_mul_field]
      have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k g) :=
        contDiff_iteratedDeriv_of_contDiff k 1 (hg.of_le (by norm_cast))
      have hd1 : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (1 - x)) (1 - x) := by
        rw [iteratedDeriv_succ]; exact (hcd.differentiable (by norm_num) (1 - x)).hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have hneg : deriv (fun s => iteratedDeriv k g (1 - s)) x = -iteratedDeriv (k + 1) g (1 - x) := by
        have h1' : HasDerivAt (fun s => iteratedDeriv k g (1 - s))
            (iteratedDeriv (k + 1) g (1 - x) * (-1)) x := hd1.comp x hd2
        rw [h1'.deriv]
        ring
      rw [hneg, pow_succ]
      ring
  rw [hcomp j hj t, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Global `C^4` inverse function theorem on `ℝ` for functions with bounded-away-from-zero derivative. -/
lemma exists_global_inv_contDiff4 {g g' : ℝ → ℝ} {c_lo σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c_lo)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ContDiff ℝ 4 g')
    (hbd : ∀ x, c_lo ≤ σ * g' x) :
    ∃ f : ℝ → ℝ,
      (∀ x, f (g x) = x) ∧
      (∀ y, g (f y) = y) ∧
      ContDiff ℝ 4 f ∧
      (∀ y, HasDerivAt f ((g' (f y))⁻¹) y) := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hg'_ne : ∀ x, g' x ≠ 0 := by
    intro x h0
    have := hbd x; rw [h0, mul_zero] at this; linarith
  have hmon : ∀ x y : ℝ, x ≤ y → c_lo * (y - x) ≤ σ * (g y - g x) := by
    intro x y hxy
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (hg u).const_mul σ)
      ((continuous_const.mul hg'.continuous).intervalIntegrable x y)
    have heq : σ * (g y - g x) = ∫ u in x..y, σ * g' u := by linarith
    rw [heq]
    calc c_lo * (y - x) = ∫ _ in x..y, c_lo := by simp [mul_comm]
      _ ≤ ∫ u in x..y, σ * g' u :=
          intervalIntegral.integral_mono_on hxy intervalIntegrable_const
            ((continuous_const.mul hg'.continuous).intervalIntegrable x y) (fun u _ => hbd u)
  have hlip_inv : ∀ x y : ℝ, c_lo * |x - y| ≤ |g x - g y| := by
    intro x y
    have habs_σ : ∀ z : ℝ, |σ * z| = |z| := fun z => by
      rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
    rcases le_total x y with hxy | hyx
    · have hm := hmon x y hxy
      rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      calc c_lo * (y - x) ≤ σ * (g y - g x) := hm
        _ ≤ |σ * (g y - g x)| := le_abs_self _
        _ = |g y - g x| := habs_σ _
        _ = |g x - g y| := abs_sub_comm _ _
    · have hm := hmon y x hyx
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      calc c_lo * (x - y) ≤ σ * (g x - g y) := hm
        _ ≤ |σ * (g x - g y)| := le_abs_self _
        _ = |g x - g y| := habs_σ _
  have hinj : Function.Injective g := by
    intro x y hxy
    have h := hlip_inv x y
    rw [hxy, sub_self, abs_zero] at h
    have h0 : |x - y| = 0 := le_antisymm (by nlinarith [abs_nonneg (x - y)]) (abs_nonneg _)
    linarith [abs_eq_zero.mp h0]
  have hsurj : Function.Surjective g := by
    intro y
    set R : ℝ := (|y - g 0| + 1) / c_lo
    have hR : 0 < R := by positivity
    have hhi : c_lo * R ≤ σ * (g R - g 0) := by simpa using hmon 0 R hR.le
    have hlo : c_lo * R ≤ σ * (g 0 - g (-R)) := by simpa [sub_neg_eq_add] using hmon (-R) 0 (by linarith)
    have hcR : c_lo * R = |y - g 0| + 1 := mul_div_cancel₀ _ hc.ne'
    rcases hσ with rfl | rfl
    · have h1 : g (-R) ≤ y := by linarith [abs_le.mp (le_refl |y - g 0|)]
      have h2 : y ≤ g R := by linarith [abs_le.mp (le_refl |y - g 0|)]
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hg_cont.continuousOn ⟨h1, h2⟩
      exact ⟨x, hx⟩
    · have h1 : g R ≤ y := by linarith [abs_le.mp (le_refl |y - g 0|)]
      have h2 : y ≤ g (-R) := by linarith [abs_le.mp (le_refl |y - g 0|)]
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc' (by linarith : -R ≤ R) hg_cont.continuousOn ⟨h1, h2⟩
      exact ⟨x, hx⟩
  let f : ℝ → ℝ := Function.invFun g
  have hfg : ∀ x, f (g x) = x := fun x => Function.leftInverse_invFun hinj x
  have hgf : ∀ y, g (f y) = y := fun y => Function.rightInverse_invFun hsurj y
  have hf_cont : Continuous f := by
    refine Metric.continuous_iff.mpr fun y ε hε => ⟨c_lo * ε, mul_pos hc hε, fun y' hy' => ?_⟩
    rw [Real.dist_eq] at hy' ⊢
    have h := hlip_inv (f y') (f y)
    rw [hgf y', hgf y] at h
    nlinarith
  have hf_deriv : ∀ y, HasDerivAt f ((g' (f y))⁻¹) y := fun y =>
    HasDerivAt.of_local_left_inverse hf_cont.continuousAt (hg (f y)) (hg'_ne (f y))
      (Filter.Eventually.of_forall hgf)
  have hf0 : ContDiff ℝ (0 : ℕ) f := contDiff_zero.mpr hf_cont
  have hf1 : ContDiff ℝ (1 : ℕ) f :=
    contDiff_of_hasDerivAt_succ hf_deriv (((hg'.of_le (by norm_num)).comp hf0).inv (fun y => hg'_ne (f y)))
  have hf2 : ContDiff ℝ (2 : ℕ) f :=
    contDiff_of_hasDerivAt_succ hf_deriv (((hg'.of_le (by norm_num)).comp hf1).inv (fun y => hg'_ne (f y)))
  have hf3 : ContDiff ℝ (3 : ℕ) f :=
    contDiff_of_hasDerivAt_succ hf_deriv (((hg'.of_le (by norm_num)).comp hf2).inv (fun y => hg'_ne (f y)))
  have hf4 : ContDiff ℝ (4 : ℕ) f :=
    contDiff_of_hasDerivAt_succ hf_deriv (((hg'.of_le (by norm_num)).comp hf3).inv (fun y => hg'_ne (f y)))
  exact ⟨f, hfg, hgf, by simpa using hf4, hf_deriv⟩

/- ### Section 4B: Canonical interval packing, smooth block profiles, and diffeomorphisms -/

/-- Dot product `∑ k, (x k : ℝ) * y k` on `Fin m`. -/
def zdot {m : ℕ} (x : Fin m → ℤ) (y : Fin m → ℝ) : ℝ := ∑ k, (x k : ℝ) * y k

lemma zdot_add {m : ℕ} (x : Fin m → ℤ) (y₁ y₂ : Fin m → ℝ) :
    zdot x (fun k => y₁ k + y₂ k) = zdot x y₁ + zdot x y₂ := by
  unfold zdot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma zdot_smul {m : ℕ} (x : Fin m → ℤ) (c : ℝ) (y : Fin m → ℝ) :
    zdot x (fun k => c * y k) = c * zdot x y := by
  unfold zdot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Extract sorted canonical intervals inside `(0, 1/2)` from the `H4` signed interval packing. -/
lemma canonical_interval_packing {r m H : ℕ} (hH : 1 ≤ H)
    (a : Fin r → Fin m → ℤ) (v : Fin m → ℝ) (θ : Fin H → Fin m → ℝ)
    (hw_pos : ∀ i, 0 < |zdot (a i) v|)
    (hpack : ∀ e₁ e₂ : Bool, ∀ i j : Fin r, ∀ h s : Fin H, (e₁, i, h) ≠ (e₂, j, s) →
      ∀ q : ℤ, (|zdot (a i) v| + |zdot (a j) v|) / (2 * (H : ℝ)) <
        |(if e₁ then (1 : ℝ) else -1) * zdot (a i) (θ h) -
         (if e₂ then (1 : ℝ) else -1) * zdot (a j) (θ s) - (q : ℝ)|) :
    ∃ (ord : Fin (r * H) ≃ Fin r × Fin H) (p κ : Fin (r * H) → ℝ),
      (∀ s, κ s = 1 ∨ κ s = -1) ∧
      (∀ s, ∃ q : ℤ, p s = κ s * zdot (a (ord s).1) (θ (ord s).2) + (q : ℝ)) ∧
      (∀ s, |zdot (a (ord s).1) v| / (2 * (H : ℝ)) < p s) ∧
      (∀ s, p s + |zdot (a (ord s).1) v| / (2 * (H : ℝ)) < 1 / 2) ∧
      (∀ s₁ s₂ : Fin (r * H), s₁.val < s₂.val →
        p s₁ + |zdot (a (ord s₁).1) v| / (2 * (H : ℝ)) <
          p s₂ - |zdot (a (ord s₂).1) v| / (2 * (H : ℝ))) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let t_raw : Fin r × Fin H → ℝ := fun x => Int.fract (zdot (a x.1) (θ x.2))
  let e_can : Fin r × Fin H → Bool := fun x => decide (t_raw x < 1 / 2)
  let κ_raw : Fin r × Fin H → ℝ := fun x => if e_can x then 1 else -1
  let p_raw : Fin r × Fin H → ℝ := fun x => if e_can x then t_raw x else 1 - t_raw x
  have hrep : ∀ x : Fin r × Fin H, ∃ q : ℤ, p_raw x = κ_raw x * zdot (a x.1) (θ x.2) + (q : ℝ) := by
    intro x
    dsimp only [p_raw, κ_raw]
    split_ifs
    · refine ⟨-⌊zdot (a x.1) (θ x.2)⌋, ?_⟩
      dsimp only [t_raw]
      rw [Int.fract]; push_cast; ring
    · refine ⟨1 + ⌊zdot (a x.1) (θ x.2)⌋, ?_⟩
      dsimp only [t_raw]
      rw [Int.fract]; push_cast; ring
  have hself : ∀ x : Fin r × Fin H,
      |zdot (a x.1) v| / (2 * (H : ℝ)) < p_raw x ∧
      p_raw x + |zdot (a x.1) v| / (2 * (H : ℝ)) < 1 / 2 := by
    intro x
    have h0 : 0 ≤ t_raw x := Int.fract_nonneg _
    have h1 : t_raw x < 1 := Int.fract_lt_one _
    have hsep := fun q : ℤ => hpack true false x.1 x.1 x.2 x.2 (by intro h; cases h) q
    have hsep' : ∀ q : ℤ, |zdot (a x.1) v| / (2 * (H : ℝ)) < |t_raw x - (q : ℝ) / 2| := by
      intro q
      have hq := hsep (2 * ⌊zdot (a x.1) (θ x.2)⌋ + q)
      simp only [↓reduceIte, Bool.false_eq_true, neg_mul, sub_neg_eq_add] at hq
      have heq1 : (|zdot (a x.1) v| + |zdot (a x.1) v|) / (2 * (H : ℝ)) =
          2 * (|zdot (a x.1) v| / (2 * (H : ℝ))) := by ring
      have heq2 : (1 : ℝ) * zdot (a x.1) (θ x.2) + 1 * zdot (a x.1) (θ x.2) -
          ((2 * ⌊zdot (a x.1) (θ x.2)⌋ + q : ℤ) : ℝ) = 2 * (t_raw x - (q : ℝ) / 2) := by
        dsimp only [t_raw]; rw [Int.fract]; push_cast; ring
      rw [heq1, heq2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hq
      linarith
    have hq0 := hsep' 0
    have hq1 := hsep' 1
    have hq2 := hsep' 2
    simp only [Int.cast_zero, zero_div, sub_zero, abs_of_nonneg h0] at hq0
    simp only [Int.cast_one] at hq1
    have hq2' : |zdot (a x.1) v| / (2 * (H : ℝ)) < 1 - t_raw x := by
      simp only [Int.cast_ofNat] at hq2
      rw [show (2 : ℝ) / 2 = 1 by norm_num,
        abs_of_nonpos (show t_raw x - 1 ≤ 0 by linarith), neg_sub] at hq2
      exact hq2
    dsimp only [p_raw, e_can]
    by_cases hlt : t_raw x < 1 / 2
    · simp only [hlt, decide_true, ↓reduceIte]
      rw [abs_of_nonpos (show t_raw x - 1 / 2 ≤ 0 by linarith), neg_sub] at hq1
      exact ⟨hq0, by linarith⟩
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hgt : 1 / 2 < t_raw x := by
        rcases lt_or_eq_of_le (not_lt.mp hlt) with h | h
        · exact h
        · exfalso; rw [← h, sub_self, abs_zero] at hq1
          have hpos2 : 0 < |zdot (a x.1) v| / (2 * (H : ℝ)) :=
            div_pos (hw_pos x.1) (mul_pos (by norm_num : (0 : ℝ) < 2) hH_pos)
          linarith
      rw [abs_of_pos (show 0 < t_raw x - 1 / 2 by linarith)] at hq1
      exact ⟨hq2', by linarith⟩
  have hpair : ∀ x y : Fin r × Fin H, x ≠ y →
      (|zdot (a x.1) v| + |zdot (a y.1) v|) / (2 * (H : ℝ)) < |p_raw x - p_raw y| := by
    intro x y hxy
    obtain ⟨qx, hqx⟩ := hrep x
    obtain ⟨qy, hqy⟩ := hrep y
    have hne : (e_can x, x.1, x.2) ≠ (e_can y, y.1, y.2) := by
      intro heq
      apply hxy
      exact Prod.ext (congrArg (fun z => z.2.1) heq) (congrArg (fun z => z.2.2) heq)
    have h := hpack (e_can x) (e_can y) x.1 y.1 x.2 y.2 hne (qy - qx)
    refine h.trans_eq ?_
    congr 1
    rw [hqx, hqy]
    dsimp only [κ_raw]
    push_cast; ring
  have hinj : Function.Injective p_raw := by
    intro x y hxy
    by_contra hne
    have h := hpair x y hne
    rw [hxy, sub_self, abs_zero] at h
    have hpos : 0 < (|zdot (a x.1) v| + |zdot (a y.1) v|) / (2 * (H : ℝ)) :=
      div_pos (add_pos (hw_pos x.1) (hw_pos y.1)) (mul_pos (by norm_num) hH_pos)
    linarith
  -- Sort `p_raw` using `Finset.orderEmbOfFin` on the image finset.
  let S : Finset ℝ := Finset.univ.image p_raw
  have hcard : S.card = r * H := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  let emb : Fin (r * H) ↪o ℝ := S.orderEmbOfFin hcard
  have hmem_S : ∀ s : Fin (r * H), emb s ∈ S := fun s => S.orderEmbOfFin_mem hcard s
  have hex_x : ∀ s : Fin (r * H), ∃ x : Fin r × Fin H, p_raw x = emb s := by
    intro s
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (hmem_S s)
    exact ⟨x, hx⟩
  choose ord_fn hord_fn using hex_x
  have hord_inj : Function.Injective ord_fn := by
    intro s₁ s₂ h
    apply emb.injective
    rw [← hord_fn s₁, ← hord_fn s₂, h]
  have hord_bij : Function.Bijective ord_fn :=
    (Fintype.bijective_iff_injective_and_card ord_fn).mpr
      ⟨hord_inj, by simp [Fintype.card_prod]⟩
  let ord : Fin (r * H) ≃ Fin r × Fin H := Equiv.ofBijective ord_fn hord_bij
  refine ⟨ord, fun s => emb s, fun s => κ_raw (ord s), ?_, ?_, ?_, ?_, ?_⟩
  · intro s; dsimp only [κ_raw]; split_ifs <;> simp
  · intro s
    obtain ⟨q, hq⟩ := hrep (ord s)
    dsimp only
    exact ⟨q, by rw [← hord_fn s]; exact hq⟩
  · intro s
    have := (hself (ord s)).1
    rwa [show p_raw (ord s) = emb s from hord_fn s] at this
  · intro s
    have := (hself (ord s)).2
    rwa [show p_raw (ord s) = emb s from hord_fn s] at this
  · intro s₁ s₂ hlt
    have hne : ord s₁ ≠ ord s₂ := fun h => by
      have := ord.injective h; subst this; exact lt_irrefl _ hlt
    have hlt_p : emb s₁ < emb s₂ := emb.strictMono hlt
    have hp := hpair (ord s₁) (ord s₂) hne
    rw [show p_raw (ord s₁) = emb s₁ from hord_fn s₁,
        show p_raw (ord s₂) = emb s₂ from hord_fn s₂,
        abs_of_neg (sub_neg.mpr hlt_p), neg_sub, add_div] at hp
    dsimp only
    linarith

/-- Smooth block weight `α_h` on `ℝ` taking values in `[ε₀, 1]`, symmetric around `sMid`. -/
def blockAlpha (δ ε₀ : ℝ) (H : ℕ) (h : Fin H) (u : ℝ) : ℝ :=
  let W := (1 - 4 * δ) / (H : ℝ)
  let Δ := (δ / 4) * W
  let sLo := 2 * δ + (h.val : ℝ) * W
  let sHi := 2 * δ + ((h.val : ℝ) + 1) * W
  ε₀ + (1 - ε₀) * chi ((u - (sLo - Δ)) / (2 * Δ)) * chi (((sHi + Δ) - u) / (2 * Δ))

lemma contDiff_blockAlpha (δ ε₀ : ℝ) (H : ℕ) (h : Fin H) :
    ContDiff ℝ 5 (blockAlpha δ ε₀ H h) := by
  unfold blockAlpha
  dsimp only
  have hc1 : ContDiff ℝ 5 (fun u : ℝ => chi ((u - (2 * δ + (h.val : ℝ) * ((1 - 4 * δ) / (H : ℝ)) -
      δ / 4 * ((1 - 4 * δ) / (H : ℝ)))) / (2 * (δ / 4 * ((1 - 4 * δ) / (H : ℝ)))))) :=
    contDiff_chi.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hc2 : ContDiff ℝ 5 (fun u : ℝ => chi (((2 * δ + ((h.val : ℝ) + 1) * ((1 - 4 * δ) / (H : ℝ)) +
      δ / 4 * ((1 - 4 * δ) / (H : ℝ))) - u) / (2 * (δ / 4 * ((1 - 4 * δ) / (H : ℝ)))))) :=
    contDiff_chi.comp ((contDiff_const.sub contDiff_id).div_const _)
  exact contDiff_const.add ((contDiff_const.mul hc1).mul hc2)

lemma blockAlpha_mem (δ : ℝ) {ε₀ : ℝ} {H : ℕ} (_hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) (h : Fin H) (u : ℝ) :
    ε₀ ≤ blockAlpha δ ε₀ H h u ∧ blockAlpha δ ε₀ H h u ≤ 1 := by
  unfold blockAlpha
  dsimp only
  set c1 := chi ((u - (2 * δ + (h.val : ℝ) * ((1 - 4 * δ) / (H : ℝ)) -
      δ / 4 * ((1 - 4 * δ) / (H : ℝ)))) / (2 * (δ / 4 * ((1 - 4 * δ) / (H : ℝ)))))
  set c2 := chi (((2 * δ + ((h.val : ℝ) + 1) * ((1 - 4 * δ) / (H : ℝ)) +
      δ / 4 * ((1 - 4 * δ) / (H : ℝ))) - u) / (2 * (δ / 4 * ((1 - 4 * δ) / (H : ℝ)))))
  have h1 : 0 ≤ c1 ∧ c1 ≤ 1 := chi_mem_Icc _
  have h2 : 0 ≤ c2 ∧ c2 ≤ 1 := chi_mem_Icc _
  have hp0 : 0 ≤ c1 * c2 := mul_nonneg h1.1 h2.1
  have hp1 : c1 * c2 ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  constructor
  · nlinarith
  · nlinarith

lemma blockAlpha_eq_one_on_core {δ ε₀ : ℝ} {H : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hH : 1 ≤ H) (h : Fin H) {u : ℝ}
    (hu1 : 2 * δ + (h.val : ℝ) * ((1 - 4 * δ) / (H : ℝ)) + δ / 4 * ((1 - 4 * δ) / (H : ℝ)) ≤ u)
    (hu2 : u ≤ 2 * δ + ((h.val : ℝ) + 1) * ((1 - 4 * δ) / (H : ℝ)) - δ / 4 * ((1 - 4 * δ) / (H : ℝ))) :
    blockAlpha δ ε₀ H h u = 1 := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hW : 0 < (1 - 4 * δ) / (H : ℝ) := div_pos (by linarith) hH_pos
  have hΔ : 0 < δ / 4 * ((1 - 4 * δ) / (H : ℝ)) := mul_pos (by linarith) hW
  unfold blockAlpha; dsimp only
  have hc1 : 1 ≤ (u - (2 * δ + (h.val : ℝ) * ((1 - 4 * δ) / (H : ℝ)) -
      δ / 4 * ((1 - 4 * δ) / (H : ℝ)))) / (2 * (δ / 4 * ((1 - 4 * δ) / (H : ℝ)))) :=
    (one_le_div (by positivity)).mpr (by linarith)
  have hc2 : 1 ≤ ((2 * δ + ((h.val : ℝ) + 1) * ((1 - 4 * δ) / (H : ℝ)) +
      δ / 4 * ((1 - 4 * δ) / (H : ℝ))) - u) / (2 * (δ / 4 * ((1 - 4 * δ) / (H : ℝ)))) :=
    (one_le_div (by positivity)).mpr (by linarith)
  rw [chi_of_one_le hc1, chi_of_one_le hc2]; ring

lemma blockAlpha_eq_eps_of_le {δ ε₀ : ℝ} {H : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hH : 1 ≤ H) (h : Fin H) {u : ℝ}
    (hu : u ≤ 2 * δ + (h.val : ℝ) * ((1 - 4 * δ) / (H : ℝ)) - δ / 4 * ((1 - 4 * δ) / (H : ℝ))) :
    blockAlpha δ ε₀ H h u = ε₀ := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hW : 0 < (1 - 4 * δ) / (H : ℝ) := div_pos (by linarith) hH_pos
  have hΔ : 0 < δ / 4 * ((1 - 4 * δ) / (H : ℝ)) := mul_pos (by linarith) hW
  unfold blockAlpha; dsimp only
  have hc1 : (u - (2 * δ + (h.val : ℝ) * ((1 - 4 * δ) / (H : ℝ)) -
      δ / 4 * ((1 - 4 * δ) / (H : ℝ)))) / (2 * (δ / 4 * ((1 - 4 * δ) / (H : ℝ)))) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [chi_of_le_zero hc1]; ring

lemma blockAlpha_eq_eps_of_ge {δ ε₀ : ℝ} {H : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hH : 1 ≤ H) (h : Fin H) {u : ℝ}
    (hu : 2 * δ + ((h.val : ℝ) + 1) * ((1 - 4 * δ) / (H : ℝ)) + δ / 4 * ((1 - 4 * δ) / (H : ℝ)) ≤ u) :
    blockAlpha δ ε₀ H h u = ε₀ := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hW : 0 < (1 - 4 * δ) / (H : ℝ) := div_pos (by linarith) hH_pos
  have hΔ : 0 < δ / 4 * ((1 - 4 * δ) / (H : ℝ)) := mul_pos (by linarith) hW
  unfold blockAlpha; dsimp only
  have hc2 : ((2 * δ + ((h.val : ℝ) + 1) * ((1 - 4 * δ) / (H : ℝ)) +
      δ / 4 * ((1 - 4 * δ) / (H : ℝ))) - u) / (2 * (δ / 4 * ((1 - 4 * δ) / (H : ℝ)))) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [chi_of_le_zero hc2]; ring

lemma blockAlpha_symm (δ ε₀ : ℝ) (H : ℕ) (h : Fin H) (u : ℝ) :
    let W := (1 - 4 * δ) / (H : ℝ)
    let sMid := 2 * δ + ((h.val : ℝ) + 1 / 2) * W
    blockAlpha δ ε₀ H h (2 * sMid - u) = blockAlpha δ ε₀ H h u := by
  dsimp only [blockAlpha]
  set W := (1 - 4 * δ) / (H : ℝ)
  set Δ := δ / 4 * W
  set sLo := 2 * δ + (h.val : ℝ) * W
  set sHi := 2 * δ + ((h.val : ℝ) + 1) * W
  set sMid := 2 * δ + ((h.val : ℝ) + 1 / 2) * W
  have h1 : (2 * sMid - u - (sLo - Δ)) / (2 * Δ) = ((sHi + Δ) - u) / (2 * Δ) := by
    dsimp only [sMid, sLo, sHi]; ring
  have h2 : ((sHi + Δ) - (2 * sMid - u)) / (2 * Δ) = (u - (sLo - Δ)) / (2 * Δ) := by
    dsimp only [sMid, sLo, sHi]; ring
  rw [h1, h2]; ring

lemma blockAlpha_overlap_sum {δ ε₀ : ℝ} {H : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hH : 1 ≤ H) (h : Fin H) (hh : h.val + 1 < H) {u : ℝ}
    (hu1 : 2 * δ + ((h.val : ℝ) + 1) * ((1 - 4 * δ) / (H : ℝ)) - δ / 4 * ((1 - 4 * δ) / (H : ℝ)) ≤ u)
    (hu2 : u ≤ 2 * δ + ((h.val : ℝ) + 1) * ((1 - 4 * δ) / (H : ℝ)) + δ / 4 * ((1 - 4 * δ) / (H : ℝ))) :
    blockAlpha δ ε₀ H h u + blockAlpha δ ε₀ H ⟨h.val + 1, hh⟩ u = 1 + ε₀ := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hW : 0 < (1 - 4 * δ) / (H : ℝ) := div_pos (by linarith) hH_pos
  have hΔ : 0 < δ / 4 * ((1 - 4 * δ) / (H : ℝ)) := mul_pos (by linarith) hW
  set W := (1 - 4 * δ) / (H : ℝ)
  set Δ := δ / 4 * W
  set s := 2 * δ + ((h.val : ℝ) + 1) * W
  have hW_gt : 4 * Δ < W := by dsimp only [Δ]; nlinarith
  unfold blockAlpha; dsimp only
  simp only [Nat.cast_add, Nat.cast_one]
  -- Left ramp of `h` is already 1; right ramp of `h + 1` is already 1.
  have hc1_h : 1 ≤ (u - (2 * δ + (h.val : ℝ) * W - Δ)) / (2 * Δ) :=
    (one_le_div (by positivity)).mpr (by dsimp only [s] at hu1; linarith)
  have hc2_h' : 1 ≤ ((2 * δ + ((h.val : ℝ) + 1 + 1) * W + Δ) - u) / (2 * Δ) :=
    (one_le_div (by positivity)).mpr (by dsimp only [s] at hu2; linarith)
  rw [chi_of_one_le hc1_h, chi_of_one_le hc2_h']
  have hcomp : ((s + Δ) - u) / (2 * Δ) = 1 - (u - (s - Δ)) / (2 * Δ) := by
    field_simp [hΔ.ne']; ring
  change ε₀ + (1 - ε₀) * 1 * chi (((s + Δ) - u) / (2 * Δ)) +
      (ε₀ + (1 - ε₀) * chi ((u - (s - Δ)) / (2 * Δ)) * 1) = 1 + ε₀
  rw [hcomp, chi_symm]
  ring

lemma blockAlpha_sq_integral_props {δ ε₀ : ℝ} {H : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) (hH : 1 ≤ H) (h : Fin H) :
    let W := (1 - 4 * δ) / (H : ℝ)
    let Δ := (δ / 4) * W
    let sLo := 2 * δ + (h.val : ℝ) * W
    let sHi := 2 * δ + ((h.val : ℝ) + 1) * W
    let sMid := 2 * δ + ((h.val : ℝ) + 1 / 2) * W
    (1 - 5 * δ) / (H : ℝ) ≤ ∫ u in (sLo - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 ∧
    (∫ u in (sLo - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2) ≤ (1 - 2 * δ) / (H : ℝ) ∧
    (∫ u in sMid..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2) =
      (1 / 2 : ℝ) * ∫ u in (sLo - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 ∧
    (∫ u in (sLo - Δ)..sMid, (blockAlpha δ ε₀ H h u) ^ 2) =
      (1 / 2 : ℝ) * ∫ u in (sLo - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hW : 0 < (1 - 4 * δ) / (H : ℝ) := div_pos (by linarith) hH_pos
  have hΔ : 0 < δ / 4 * ((1 - 4 * δ) / (H : ℝ)) := mul_pos (by linarith) hW
  set W := (1 - 4 * δ) / (H : ℝ)
  set Δ := δ / 4 * W
  set sLo := 2 * δ + (h.val : ℝ) * W
  set sHi := 2 * δ + ((h.val : ℝ) + 1) * W
  set sMid := 2 * δ + ((h.val : ℝ) + 1 / 2) * W
  have hcont : Continuous (fun u => (blockAlpha δ ε₀ H h u) ^ 2) :=
    ((contDiff_blockAlpha δ ε₀ H h).continuous).pow 2
  have hsym_int : ∫ u in (sLo - Δ)..sMid, (blockAlpha δ ε₀ H h u) ^ 2 =
      ∫ u in sMid..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u => (blockAlpha δ ε₀ H h u) ^ 2) (2 * sMid) (a := sMid) (b := sHi + Δ)
    have he1 : 2 * sMid - (sHi + Δ) = sLo - Δ := by dsimp only [sMid, sLo, sHi]; ring
    have he2 : 2 * sMid - sMid = sMid := by ring
    rw [he1, he2] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [blockAlpha_symm δ ε₀ H h u]
  have hadd : ∫ u in (sLo - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 =
      (∫ u in (sLo - Δ)..sMid, (blockAlpha δ ε₀ H h u) ^ 2) +
      (∫ u in sMid..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hhalf_r : ∫ u in sMid..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 =
      (1 / 2 : ℝ) * ∫ u in (sLo - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 := by linarith
  have hhalf_l : ∫ u in (sLo - Δ)..sMid, (blockAlpha δ ε₀ H h u) ^ 2 =
      (1 / 2 : ℝ) * ∫ u in (sLo - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 := by linarith
  have hle_len : sLo - Δ ≤ sHi + Δ := by dsimp only [sLo, sHi]; linarith
  have hup : ∫ u in (sLo - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 ≤ (1 - 2 * δ) / (H : ℝ) := by
    have h1 : ∫ u in (sLo - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 ≤
        ∫ _ in (sLo - Δ)..(sHi + Δ), (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hle_len (hcont.intervalIntegrable _ _)
        intervalIntegrable_const fun u _ => ?_
      have hm := blockAlpha_mem δ hε0 hε1 h u
      nlinarith [hm.1, hm.2]
    have h2 : ∫ _ in (sLo - Δ)..(sHi + Δ), (1 : ℝ) = W + 2 * Δ := by
      simp [sLo, sHi]; ring
    have h3 : W + 2 * Δ ≤ (1 - 2 * δ) / (H : ℝ) := by
      dsimp only [Δ, W]
      rw [show (1 - 4 * δ) / (H : ℝ) + 2 * (δ / 4 * ((1 - 4 * δ) / (H : ℝ))) =
          ((1 - 4 * δ) * (1 + δ / 2)) / (H : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by nlinarith) hH_pos.le
    linarith
  have hlo : (1 - 5 * δ) / (H : ℝ) ≤ ∫ u in (sLo - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 := by
    have hcore_le : sLo + Δ ≤ sHi - Δ := by dsimp only [sLo, sHi, Δ]; nlinarith
    have hsp1 : ∫ u in (sLo - Δ)..(sHi - Δ), (blockAlpha δ ε₀ H h u) ^ 2 =
        (∫ u in (sLo - Δ)..(sLo + Δ), (blockAlpha δ ε₀ H h u) ^ 2) +
        (∫ u in (sLo + Δ)..(sHi - Δ), (blockAlpha δ ε₀ H h u) ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (sLo - Δ) (sLo + Δ))
        (hcont.intervalIntegrable (sLo + Δ) (sHi - Δ))).symm
    have hsp2 : ∫ u in (sLo - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 =
        (∫ u in (sLo - Δ)..(sHi - Δ), (blockAlpha δ ε₀ H h u) ^ 2) +
        (∫ u in (sHi - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (sLo - Δ) (sHi - Δ))
        (hcont.intervalIntegrable (sHi - Δ) (sHi + Δ))).symm
    have hn1 : 0 ≤ ∫ u in (sLo - Δ)..(sLo + Δ), (blockAlpha δ ε₀ H h u) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => sq_nonneg _
    have hn2 : 0 ≤ ∫ u in (sHi - Δ)..(sHi + Δ), (blockAlpha δ ε₀ H h u) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => sq_nonneg _
    have hcore : ∫ u in (sLo + Δ)..(sHi - Δ), (blockAlpha δ ε₀ H h u) ^ 2 = W - 2 * Δ := by
      have hcongr : ∫ u in (sLo + Δ)..(sHi - Δ), (blockAlpha δ ε₀ H h u) ^ 2 =
          ∫ _ in (sLo + Δ)..(sHi - Δ), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hcore_le] at hu
        rw [blockAlpha_eq_one_on_core hδ0 hδ1 hH h hu.1 hu.2, one_pow]
      rw [hcongr]; simp [sLo, sHi]; ring
    have h3 : (1 - 5 * δ) / (H : ℝ) ≤ W - 2 * Δ := by
      dsimp only [Δ, W]
      rw [show (1 - 4 * δ) / (H : ℝ) - 2 * (δ / 4 * ((1 - 4 * δ) / (H : ℝ))) =
          ((1 - 4 * δ) * (1 - δ / 2)) / (H : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by nlinarith) hH_pos.le
    linarith
  exact ⟨hlo, hup, hhalf_r, hhalf_l⟩

/-- Legendre transform identity for any antiderivative `φ` of the global inverse `f = g⁻¹`. -/
lemma legendre_identity {g g' f φ : ℝ → ℝ} {p sMid u : ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hfg : ∀ x, f (g x) = x)
    (hgp : g sMid = p)
    (hφ : ∀ t, HasDerivAt φ (f t) t) :
    φ (g u) - u * g u = φ p - sMid * p - ∫ x in sMid..u, g x := by
  have hd : ∀ x ∈ uIcc sMid u, HasDerivAt (fun x => φ (g x) - x * g x) (-g x) x := by
    intro x _
    have h1 := (hφ (g x)).comp x (hg x)
    have h2 := (hasDerivAt_id x).fun_mul (hg x)
    exact (h1.fun_sub h2).congr_deriv (by rw [hfg x]; simp [id])
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hgc.neg.intervalIntegrable sMid u)
  rw [intervalIntegral.integral_neg, hgp] at hftc
  linarith

/- ### Section 4C: Compact derivative bounds, sequential phase bumps, and smooth amplitude -/

lemma intervalIntegral_eq_zero_of_forall_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, f t = 0) : ∫ t in a..b, f t = 0 := by
  rw [intervalIntegral.integral_congr hf, intervalIntegral.integral_zero]

/-- Any `C^4` function has a uniform bound on all derivatives up to order 4 on any compact interval. -/
lemma exists_deriv_bound_on_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ j ≤ 4, |iteratedDeriv j f t| ≤ C := by
  have hcont : ∀ j ≤ 4, Continuous (iteratedDeriv j f) := fun j hj =>
    (contDiff_iteratedDeriv_of_contDiff j 0 (hf.of_le (by exact_mod_cast hj))).continuous
  have hex : ∀ j : Fin 5, ∃ C : ℝ, ∀ t ∈ Icc a b, |iteratedDeriv j.val f t| ≤ C := by
    intro j
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hcont j.val (by omega)).continuousOn)
    exact ⟨C, fun t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩
  choose C hC using hex
  refine ⟨max 0 (∑ j : Fin 5, max 0 (C j)), le_max_left _ _, fun t ht j hj => ?_⟩
  let jf : Fin 5 := ⟨j, by omega⟩
  have h1 : |iteratedDeriv j f t| ≤ max 0 (C jf) := (hC jf t ht).trans (le_max_right _ _)
  have h2 : max 0 (C jf) ≤ ∑ k : Fin 5, max 0 (C k) :=
    Finset.single_le_sum (fun k _ => le_max_left _ _) (Finset.mem_univ jf)
  exact (h1.trans h2).trans (le_max_right _ _)

/-- Global uniform bound on derivatives of `chi` up to order 4 everywhere on `ℝ`. -/
lemma exists_chi_deriv_bound :
    ∃ C_chi : ℝ, 1 ≤ C_chi ∧ ∀ u : ℝ, ∀ j ≤ 4, |iteratedDeriv j chi u| ≤ C_chi := by
  obtain ⟨C, hC0, hC⟩ := exists_deriv_bound_on_Icc (contDiff_chi.of_le (by norm_num)) (-1) 2
  have hzero_d : ∀ (n : ℕ), iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    intro n; induction n with
    | zero => ext _; simp
    | succ k ih => ext _; rw [iteratedDeriv_succ, ih]; simp
  refine ⟨max 1 C, le_max_left _ _, fun u j hj => ?_⟩
  by_cases hmem : u ∈ Icc (-1 : ℝ) 2
  · exact (hC u hmem j hj).trans (le_max_right _ _)
  · by_cases hlo : u < -1
    · have hev : chi =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (by linarith : u < 0)] with s (hs : s < 0)
        exact chi_of_le_zero hs.le
      rw [hev.iteratedDeriv_eq j, hzero_d j, abs_zero]; positivity
    · have hhi : 2 < u := by
        rcases lt_or_ge u (-1) with h | h
        · exact absurd h hlo
        · by_contra hle; exact hmem ⟨h, not_lt.mp hle⟩
      have hev : chi =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (by linarith : 1 < u)] with s (hs : 1 < s)
        exact chi_of_one_le hs.le
      rw [hev.iteratedDeriv_eq j]
      cases j with
      | zero => simp
      | succ k =>
        have hcz : ∀ (r : ℕ), iteratedDeriv (r + 1) (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
          intro r; induction r with
          | zero => ext _; simp [iteratedDeriv_succ]
          | succ r ih => ext _; rw [iteratedDeriv_succ, ih]; simp
        rw [hcz k, abs_zero]; positivity

/-- Rescaling derivative formula: `iteratedDeriv j (fun t => f ((t - c) / τ)) t = τ⁻¹ ^ j * iteratedDeriv j f ((t - c) / τ)`. -/
lemma iteratedDeriv_comp_affine_div {f : ℝ → ℝ} (c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ∀ (j : ℕ), ContDiff ℝ (j : WithTop ℕ∞) f → ∀ t : ℝ,
      iteratedDeriv j (fun s => f ((s - c) / τ)) t = τ⁻¹ ^ j * iteratedDeriv j f ((t - c) / τ)
  | 0, _, t => by simp
  | j + 1, hf, t => by
    have hfj : ContDiff ℝ (j : WithTop ℕ∞) f := hf.of_le (by norm_cast; omega)
    have ih := iteratedDeriv_comp_affine_div c hτ j hfj
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun s => f ((s - c) / τ)) =
        fun s => τ⁻¹ ^ j * iteratedDeriv j f ((s - c) / τ) from funext ih]
    rw [deriv_const_mul_field]
    have hcd1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (iteratedDeriv j f) :=
      contDiff_iteratedDeriv_of_contDiff j 1 (by convert hf using 1)
    have hd1 : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f ((t - c) / τ)) ((t - c) / τ) := by
      rw [iteratedDeriv_succ]
      exact (hcd1.differentiable (by norm_num) ((t - c) / τ)).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ => (s - c) / τ) τ⁻¹ t := by
      have := ((hasDerivAt_id t).fun_sub (hasDerivAt_const t c)).div_const τ
      exact this.congr_deriv (by simp)
    have hcomp : HasDerivAt (fun s => iteratedDeriv j f ((s - c) / τ))
        (iteratedDeriv (j + 1) f ((t - c) / τ) * τ⁻¹) t := by
      change HasDerivAt (iteratedDeriv j f ∘ fun s => (s - c) / τ) _ t
      exact hd1.comp t hd2
    rw [hcomp.deriv, pow_succ]
    ring

/-- Derivative bound for a single `chi`-blend `(1 - χ((t - c)/τ)) * h₁ t + χ((t - c)/τ) * h₂ t`. -/
lemma iteratedDeriv_chi_blend_bound {h₁ h₂ : ℝ → ℝ} {c τ t C_h C_chi : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hCh : 0 ≤ C_h) (hCchi : 1 ≤ C_chi)
    (hh₁ : ContDiff ℝ 4 h₁) (hh₂ : ContDiff ℝ 4 h₂)
    (hchi_bd : ∀ u : ℝ, ∀ j ≤ 4, |iteratedDeriv j chi u| ≤ C_chi)
    (hb₁ : ∀ j ≤ 4, |iteratedDeriv j h₁ t| ≤ C_h)
    (hb₂ : ∀ j ≤ 4, |iteratedDeriv j h₂ t| ≤ C_h) :
    ∀ j ≤ 4, |iteratedDeriv j (fun s => (1 - chi ((s - c) / τ)) * h₁ s +
        chi ((s - c) / τ) * h₂ s) t| ≤ 64 * C_chi * C_h * τ⁻¹ ^ j := by
  have h1le : 1 ≤ τ⁻¹ := one_le_inv₀ hτ0 |>.mpr hτ1
  let w : ℝ → ℝ := fun s => chi ((s - c) / τ)
  have hw4 : ContDiff ℝ 4 w := (contDiff_chi.of_le (by norm_num)).comp
    ((contDiff_id.sub contDiff_const).div_const τ)
  have hw_bd : ∀ j ≤ 4, |iteratedDeriv j w t| ≤ C_chi * τ⁻¹ ^ j := by
    intro j hj
    dsimp only [w]
    rw [iteratedDeriv_comp_affine_div c hτ0.ne' j (contDiff_chi.of_le (by norm_cast; omega)) t,
      abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hτ0)]
    have := hchi_bd ((t - c) / τ) j hj
    nlinarith [pow_nonneg (inv_pos.mpr hτ0).le j]
  have hprod_bd : ∀ {g : ℝ → ℝ}, ContDiff ℝ 4 g → (∀ j ≤ 4, |iteratedDeriv j g t| ≤ 2 * C_h) →
      ∀ j ≤ 4, |iteratedDeriv j (fun s => w s * g s) t| ≤ 32 * C_chi * C_h * τ⁻¹ ^ j := by
    intro g hg hgb j hj
    rw [iteratedDeriv_fun_mul j (hw4.of_le (by norm_cast)) (hg.of_le (by norm_cast)) t]
    have hcsum : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) ≤ 16 := by
      have hnat : ∑ k ∈ Finset.range (j + 1), j.choose k ≤ 16 := by
        rw [Nat.sum_range_choose j]
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) hj
        norm_num at this; exact this
      exact_mod_cast hnat
    calc |∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * iteratedDeriv k w t * iteratedDeriv (j - k) g t|
        ≤ ∑ k ∈ Finset.range (j + 1),
            |(j.choose k : ℝ) * iteratedDeriv k w t * iteratedDeriv (j - k) g t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (C_chi * τ⁻¹ ^ j) * (2 * C_h) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hpow : τ⁻¹ ^ k ≤ τ⁻¹ ^ j := pow_le_pow_right₀ h1le hkj
          have hwk : |iteratedDeriv k w t| ≤ C_chi * τ⁻¹ ^ j :=
            (hw_bd k (by omega)).trans (mul_le_mul_of_nonneg_left hpow (by linarith))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hwk (Nat.cast_nonneg _))
            (hgb (j - k) (by omega)) (abs_nonneg _) (by positivity)
      _ = (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) * (2 * C_chi * C_h * τ⁻¹ ^ j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 16 * (2 * C_chi * C_h * τ⁻¹ ^ j) := mul_le_mul_of_nonneg_right hcsum (by positivity)
      _ = 32 * C_chi * C_h * τ⁻¹ ^ j := by ring
  intro j hj
  have hrew : (fun s => (1 - chi ((s - c) / τ)) * h₁ s + chi ((s - c) / τ) * h₂ s) =
      fun s => h₁ s + w s * (h₂ s - h₁ s) := by ext s; dsimp only [w]; ring
  rw [hrew]
  have hdiff_cd : ContDiff ℝ 4 (fun s => h₂ s - h₁ s) := hh₂.sub hh₁
  have hdiff_bd : ∀ k ≤ 4, |iteratedDeriv k (fun s => h₂ s - h₁ s) t| ≤ 2 * C_h := by
    intro k hk
    have hsub := iteratedDeriv_sub (n := k) (x := t)
      ((hh₂.of_le (by norm_cast)).contDiffAt) ((hh₁.of_le (by norm_cast)).contDiffAt)
    change |iteratedDeriv k (h₂ - h₁) t| ≤ 2 * C_h
    rw [hsub]
    calc |iteratedDeriv k h₂ t - iteratedDeriv k h₁ t|
        ≤ |iteratedDeriv k h₂ t| + |iteratedDeriv k h₁ t| := abs_sub _ _
      _ ≤ C_h + C_h := add_le_add (hb₂ k hk) (hb₁ k hk)
      _ = 2 * C_h := by ring
  have hadd_eq : iteratedDeriv j (fun s => h₁ s + w s * (h₂ s - h₁ s)) t =
      iteratedDeriv j h₁ t + iteratedDeriv j (fun s => w s * (h₂ s - h₁ s)) t :=
    iteratedDeriv_add (n := j) (x := t)
      ((hh₁.of_le (by norm_cast)).contDiffAt)
      (((hw4.mul hdiff_cd).of_le (by norm_cast)).contDiffAt)
  rw [hadd_eq]
  have h1' : |iteratedDeriv j h₁ t| ≤ C_chi * C_h * τ⁻¹ ^ j := by
    have hpow1 : 1 ≤ τ⁻¹ ^ j := one_le_pow₀ h1le
    calc |iteratedDeriv j h₁ t| ≤ C_h := hb₁ j hj
      _ = 1 * C_h * 1 := by ring
      _ ≤ C_chi * C_h * τ⁻¹ ^ j := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCchi hCh) hpow1 zero_le_one (by positivity)
  have h2' := hprod_bd hdiff_cd hdiff_bd j hj
  have hnn : 0 ≤ C_chi * C_h * τ⁻¹ ^ j := by positivity
  calc |iteratedDeriv j h₁ t + iteratedDeriv j (fun s => w s * (h₂ s - h₁ s)) t|
      ≤ |iteratedDeriv j h₁ t| + |iteratedDeriv j (fun s => w s * (h₂ s - h₁ s)) t| := abs_add_le _ _
    _ ≤ C_chi * C_h * τ⁻¹ ^ j + 32 * C_chi * C_h * τ⁻¹ ^ j := add_le_add h1' h2'
    _ ≤ 64 * C_chi * C_h * τ⁻¹ ^ j := by linarith

private def phaseBumpRec {M₀ : ℕ} (β : Fin M₀ → ℝ) (baseInt : Fin M₀ → ℝ) (totInt : ℝ) : ℕ → ℝ
  | k =>
    if hk : k < M₀ then
      let prevSum := ∑ i : Fin k, phaseBumpRec β baseInt totInt i.val
      Int.fract (β ⟨k, hk⟩ - (baseInt ⟨k, hk⟩ + prevSum))
    else if k = M₀ then
      let prevSum := ∑ i : Fin M₀, phaseBumpRec β baseInt totInt i.val
      Int.fract (-2 * (totInt + prevSum)) / 2
    else 0
termination_by k => k
decreasing_by
  · exact i.isLt
  · have := i.isLt; omega

/-- Sequential bump amplitudes `μ ∈ [0, 1)` inside the middle third of each gap `[gapL j, gapR j]`,
achieving exact mod-1 phase offsets at every `p s` and half-integer total phase at `1/2`. -/
lemma exists_phase_bumps {M₀ : ℕ}
    (gapL gapR : Fin (M₀ + 1) → ℝ) (p : Fin M₀ → ℝ)
    (hgap_pos : ∀ j, gapL j < gapR j)
    (hgap0 : gapL 0 = 0) (hgap_end : gapR ⟨M₀, Nat.lt_succ_self M₀⟩ = 1 / 2)
    (horder : ∀ s : Fin M₀, gapR s.castSucc < p s ∧ p s < gapL s.succ)
    (hgap_mono : ∀ j₁ j₂ : Fin (M₀ + 1), j₁.val < j₂.val → gapR j₁ < gapL j₂)
    (F₀ : ℝ → ℝ) (hF₀ : Continuous F₀)
    (β : Fin M₀ → ℝ) :
    let ψ_gap : Fin (M₀ + 1) → ℝ → ℝ := fun j t =>
      let ℓ := gapR j - gapL j
      (3 / ℓ) * betaBump ((t - (gapL j + ℓ / 3)) / (ℓ / 3))
    ∃ μ : Fin (M₀ + 1) → ℝ,
      (∀ j, 0 ≤ μ j ∧ μ j < 1) ∧
      (∀ s : Fin M₀, ∃ q : ℤ,
        (∫ t in (0 : ℝ)..p s, (F₀ t + ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t)) = β s + (q : ℝ)) ∧
      (∃ M : ℤ,
        2 * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), (F₀ t + ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t)) = (M : ℝ)) := by
  intro ψ_gap
  have hψ_cont : ∀ j : Fin (M₀ + 1), Continuous (ψ_gap j) := fun j =>
    continuous_const.mul (contDiff_betaBump.continuous.comp (by fun_prop))
  have hψ_supp : ∀ (j : Fin (M₀ + 1)) (t : ℝ),
      (t ≤ gapL j + (gapR j - gapL j) / 3 ∨ gapL j + 2 * (gapR j - gapL j) / 3 ≤ t) →
      ψ_gap j t = 0 := by
    intro j t ht
    have hℓ : 0 < gapR j - gapL j := sub_pos.mpr (hgap_pos j)
    dsimp only [ψ_gap]
    rcases ht with hle | hge
    · by_cases heq : t = gapL j + (gapR j - gapL j) / 3
      · subst heq; simp [betaBump, bumpPoly]
      · have hlt : (t - (gapL j + (gapR j - gapL j) / 3)) / ((gapR j - gapL j) / 3) < 0 :=
          div_neg_of_neg_of_pos (by linarith [lt_of_le_of_ne hle heq]) (by positivity)
        rw [betaBump_eq_zero_of_lt hlt, mul_zero]
    · by_cases heq : t = gapL j + 2 * (gapR j - gapL j) / 3
      · subst heq
        have h1 : (gapL j + 2 * (gapR j - gapL j) / 3 - (gapL j + (gapR j - gapL j) / 3)) /
            ((gapR j - gapL j) / 3) = 1 := by field_simp [hℓ.ne']; ring
        rw [h1]; simp [betaBump, bumpPoly]
      · have hgt : 1 < (t - (gapL j + (gapR j - gapL j) / 3)) / ((gapR j - gapL j) / 3) :=
          (one_lt_div (by positivity)).mpr (by linarith [lt_of_le_of_ne hge (Ne.symm heq)])
        rw [betaBump_eq_zero_of_gt hgt, mul_zero]
  have hψ_int_one : ∀ j : Fin (M₀ + 1), ∫ t in (gapL j)..(gapR j), ψ_gap j t = 1 := by
    intro j
    set ℓ := gapR j - gapL j
    have hℓ : 0 < ℓ := sub_pos.mpr (hgap_pos j)
    have hsp1 : ∫ t in (gapL j)..(gapL j + 2 * ℓ / 3), ψ_gap j t =
        (∫ t in (gapL j)..(gapL j + ℓ / 3), ψ_gap j t) +
        (∫ t in (gapL j + ℓ / 3)..(gapL j + 2 * ℓ / 3), ψ_gap j t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hψ_cont j).intervalIntegrable (gapL j) (gapL j + ℓ / 3))
        ((hψ_cont j).intervalIntegrable (gapL j + ℓ / 3) (gapL j + 2 * ℓ / 3))).symm
    have hsp2 : ∫ t in (gapL j)..(gapR j), ψ_gap j t =
        (∫ t in (gapL j)..(gapL j + 2 * ℓ / 3), ψ_gap j t) +
        (∫ t in (gapL j + 2 * ℓ / 3)..(gapR j), ψ_gap j t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hψ_cont j).intervalIntegrable (gapL j) (gapL j + 2 * ℓ / 3))
        ((hψ_cont j).intervalIntegrable (gapL j + 2 * ℓ / 3) (gapR j))).symm
    have hz1 : ∫ t in (gapL j)..(gapL j + ℓ / 3), ψ_gap j t = 0 := by
      refine intervalIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact hψ_supp j t (Or.inl ht.2)
    have hz2 : ∫ t in (gapL j + 2 * ℓ / 3)..(gapR j), ψ_gap j t = 0 := by
      refine intervalIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [Set.uIcc_of_le (by dsimp only [ℓ]; linarith)] at ht
      exact hψ_supp j t (Or.inr ht.1)
    have hmid : ∫ t in (gapL j + ℓ / 3)..(gapL j + 2 * ℓ / 3), ψ_gap j t = 1 := by
      dsimp only [ψ_gap]
      rw [intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_comp_sub_right
        (f := fun x => betaBump (x / (ℓ / 3))) (gapL j + ℓ / 3)
        (a := gapL j + ℓ / 3) (b := gapL j + 2 * ℓ / 3)
      have hdiv := intervalIntegral.integral_comp_div (f := betaBump)
        (a := (0 : ℝ)) (b := ℓ / 3) (c := ℓ / 3) (by positivity : ℓ / 3 ≠ 0)
      have h1 : (gapL j + ℓ / 3) - (gapL j + ℓ / 3) = 0 := by ring
      have h2 : (gapL j + 2 * ℓ / 3) - (gapL j + ℓ / 3) = ℓ / 3 := by ring
      have h3 : (ℓ / 3) / (ℓ / 3) = 1 := div_self (by positivity)
      rw [h1, h2] at hsub
      rw [zero_div, h3, integral_betaBump, smul_eq_mul, mul_one] at hdiv
      rw [hsub, hdiv]
      field_simp [hℓ.ne']
      dsimp only [ℓ]
      exact div_self hℓ.ne'
    linarith
  have hψ_int_from0 : ∀ (j : Fin (M₀ + 1)) (x : ℝ),
      0 ≤ x → (x ≤ gapL j → ∫ t in (0 : ℝ)..x, ψ_gap j t = 0) ∧
        (gapR j ≤ x → ∫ t in (0 : ℝ)..x, ψ_gap j t = 1) := by
    intro j x hx0
    have hgap0_le : 0 ≤ gapL j := by
      by_cases hj0 : j.val = 0
      · have : j = 0 := Fin.ext hj0; rw [this, hgap0]
      · have h0lt : (0 : Fin (M₀ + 1)).val < j.val := Nat.pos_of_ne_zero hj0
        have := hgap_mono 0 j h0lt
        have := hgap_pos 0
        linarith
    have hℓ : 0 < gapR j - gapL j := sub_pos.mpr (hgap_pos j)
    constructor
    · intro hxle
      refine intervalIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [Set.uIcc_of_le hx0] at ht
      exact hψ_supp j t (Or.inl (by linarith [ht.2]))
    · intro hxge
      have hsp1 : ∫ t in (0 : ℝ)..(gapR j), ψ_gap j t =
          (∫ t in (0 : ℝ)..(gapL j), ψ_gap j t) +
          (∫ t in (gapL j)..(gapR j), ψ_gap j t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hψ_cont j).intervalIntegrable 0 (gapL j))
          ((hψ_cont j).intervalIntegrable (gapL j) (gapR j))).symm
      have hsp2 : ∫ t in (0 : ℝ)..x, ψ_gap j t =
          (∫ t in (0 : ℝ)..(gapR j), ψ_gap j t) +
          (∫ t in (gapR j)..x, ψ_gap j t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hψ_cont j).intervalIntegrable 0 (gapR j))
          ((hψ_cont j).intervalIntegrable (gapR j) x)).symm
      have hz1 : ∫ t in (0 : ℝ)..(gapL j), ψ_gap j t = 0 := by
        refine intervalIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        rw [Set.uIcc_of_le hgap0_le] at ht
        exact hψ_supp j t (Or.inl (by linarith [ht.2]))
      have hz2 : ∫ t in (gapR j)..x, ψ_gap j t = 0 := by
        refine intervalIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        rw [Set.uIcc_of_le hxge] at ht
        exact hψ_supp j t (Or.inr (by linarith [ht.1]))
      linarith [hψ_int_one j]
  let baseInt : Fin M₀ → ℝ := fun s => ∫ t in (0 : ℝ)..p s, F₀ t
  let totInt : ℝ := ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F₀ t
  let μ_rec : ℕ → ℝ := phaseBumpRec β baseInt totInt
  have hμ_lt : ∀ (k : ℕ) (hk : k < M₀),
      μ_rec k = Int.fract (β ⟨k, hk⟩ - (baseInt ⟨k, hk⟩ + ∑ i : Fin k, μ_rec i.val)) := by
    intro k hk
    dsimp only [μ_rec]
    conv_lhs => rw [phaseBumpRec]
    simp [hk]
  have hμ_last : μ_rec M₀ =
      Int.fract (-2 * (totInt + ∑ i : Fin M₀, μ_rec i.val)) / 2 := by
    dsimp only [μ_rec]
    conv_lhs => rw [phaseBumpRec]
    simp
  let μ : Fin (M₀ + 1) → ℝ := fun j => μ_rec j.val
  have hsum_cont : Continuous (fun t => ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (hψ_cont j)
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.val < M₀
    · dsimp only [μ]; rw [hμ_lt j.val hj]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · have hjeq : j.val = M₀ := by omega
      dsimp only [μ]; rw [hjeq, hμ_last]
      exact ⟨by linarith [Int.fract_nonneg (-2 * (totInt + ∑ i : Fin M₀, μ_rec i.val))],
             by linarith [Int.fract_lt_one (-2 * (totInt + ∑ i : Fin M₀, μ_rec i.val))]⟩
  · intro s
    have hps_pos : 0 ≤ p s := by
      have h0 : (0 : ℝ) ≤ gapR s.castSucc := by
        by_cases hs0 : s.val = 0
        · have : s.castSucc = 0 := Fin.ext hs0; rw [this]; linarith [hgap_pos 0]
        · have := hgap_mono 0 s.castSucc (Nat.pos_of_ne_zero hs0)
          linarith [hgap_pos 0, hgap_pos s.castSucc]
      linarith [(horder s).1]
    have hlin : ∫ t in (0 : ℝ)..p s, (F₀ t + ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t) =
        baseInt s + ∑ j : Fin (M₀ + 1), μ j * ∫ t in (0 : ℝ)..p s, ψ_gap j t := by
      rw [intervalIntegral.integral_add (hF₀.intervalIntegrable _ _)
        (hsum_cont.intervalIntegrable _ _)]
      congr 1
      rw [intervalIntegral.integral_finsetSum (f := fun j t => μ j * ψ_gap j t) fun j _ =>
        (continuous_const.mul (hψ_cont j)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    rw [hlin]
    have hterm : ∀ j : Fin (M₀ + 1),
        μ j * ∫ t in (0 : ℝ)..p s, ψ_gap j t = if j.val ≤ s.val then μ j else 0 := by
      intro j
      split_ifs with hle
      · have hge : gapR j ≤ p s := by
          rcases lt_or_eq_of_le hle with hlt | heq
          · have hm := hgap_mono j s.castSucc hlt
            have hg := hgap_pos s.castSucc
            linarith [(horder s).1]
          · have : j = s.castSucc := Fin.ext heq
            rw [this]; exact (horder s).1.le
        rw [(hψ_int_from0 j (p s) hps_pos).2 hge, mul_one]
      · have hgt : s.val < j.val := not_le.mp hle
        have hle_p : p s ≤ gapL j := by
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hgt) with hlt | heq
          · have hm := hgap_mono s.succ j hlt
            have hg := hgap_pos s.succ
            linarith [(horder s).2]
          · have : j = s.succ := Fin.ext heq.symm
            rw [this]; exact (horder s).2.le
        rw [(hψ_int_from0 j (p s) hps_pos).1 hle_p, mul_zero]
    simp_rw [hterm]
    have hsum_split : (∑ j : Fin (M₀ + 1), if j.val ≤ s.val then μ j else 0) =
        (∑ i : Fin s.val, μ_rec i.val) + μ_rec s.val := by
      have h1 : ∀ j : Fin (M₀ + 1), (if j.val ≤ s.val then μ j else 0) =
          (if j.val < s.val then μ j else 0) + (if j = s.castSucc then μ j else 0) := by
        intro j
        by_cases hlt : j.val < s.val
        · have hne : j ≠ s.castSucc := fun he => by
            have := congrArg Fin.val he; simp at this; omega
          have hle : j.val ≤ s.val := Nat.le_of_lt hlt
          simp [hlt, hne, hle]
        · by_cases heq : j = s.castSucc
          · subst heq; simp
          · have hnot : ¬ j.val ≤ s.val := fun hle =>
              heq (Fin.ext (by simp; omega))
            rw [if_neg hnot, if_neg hlt, if_neg heq, add_zero]
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun (i : Fin s.val) _ => (⟨i.val, by omega⟩ : Fin (M₀ + 1)))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_split, hμ_lt s.val s.isLt, Int.fract]
    refine ⟨-⌊β s - (baseInt s + ∑ i : Fin s.val, μ_rec i.val)⌋, ?_⟩
    push_cast; ring
  · have hlin : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (F₀ t + ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t) =
        totInt + ∑ j : Fin (M₀ + 1), μ j * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ψ_gap j t := by
      rw [intervalIntegral.integral_add (hF₀.intervalIntegrable _ _)
        (hsum_cont.intervalIntegrable _ _)]
      congr 1
      rw [intervalIntegral.integral_finsetSum (f := fun j t => μ j * ψ_gap j t) fun j _ =>
        (continuous_const.mul (hψ_cont j)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    rw [hlin]
    have hterm : ∀ j : Fin (M₀ + 1), ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ψ_gap j t = 1 := by
      intro j
      refine (hψ_int_from0 j (1 / 2) (by norm_num)).2 ?_
      by_cases hlast : j.val = M₀
      · have : j = ⟨M₀, Nat.lt_succ_self M₀⟩ := Fin.ext hlast
        rw [this, hgap_end]
      · have hlt : j.val < M₀ := by omega
        have := hgap_mono j ⟨M₀, Nat.lt_succ_self M₀⟩ hlt
        linarith [hgap_pos ⟨M₀, Nat.lt_succ_self M₀⟩, hgap_end]
    simp_rw [hterm, mul_one]
    have hsum_last : ∑ j : Fin (M₀ + 1), μ j = (∑ i : Fin M₀, μ_rec i.val) + μ_rec M₀ := by
      rw [Fin.sum_univ_castSucc]; rfl
    rw [hsum_last, hμ_last, Int.fract]
    refine ⟨-⌊-2 * (totInt + ∑ i : Fin M₀, μ_rec i.val)⌋, ?_⟩
    push_cast; ring

/- ### Section 4D: Smooth amplitude `A(t)` with bounded gap total variation -/

/-- Smooth 1-periodic even amplitude `A : ℝ → ℝ` equal to `amp s` on `[a' s, b' s]`, taking values
in `[1, 1 + C₁ * δ]`, with `C^4` derivative bound and total variation `≤ 1 + 3 * C₁ * δ` on any
subinterval of `[0, 1/2]` disjoint from every open interval `(a' s, b' s)`. -/
lemma build_smooth_amplitude {M₀ : ℕ}
    (a' b' : Fin M₀ → ℝ) (amp : Fin M₀ → ℝ) (C₁ δ ρ_A : ℝ)
    (hC₁ : 0 ≤ C₁) (hδ : 0 ≤ δ) (hρ : 0 < ρ_A) (hρ_small : ρ_A < 1 / 8)
    (hamp : ∀ s, 1 ≤ amp s ∧ amp s ≤ 1 + C₁ * δ)
    (hab' : ∀ s, a' s < b' s)
    (hleft : ∀ s, 4 * ρ_A < a' s)
    (hright : ∀ s, b' s + 4 * ρ_A < 1 / 2)
    (hsep : ∀ s₁ s₂ : Fin M₀, s₁.val < s₂.val → b' s₁ + 4 * ρ_A < a' s₂) :
    ∃ A : ℝ → ℝ, ∃ C_A : ℝ,
      1 ≤ C_A ∧
      ContDiff ℝ 4 A ∧
      Function.Periodic A 1 ∧
      (∀ t, A (1 - t) = A t) ∧
      (∀ t, 1 ≤ A t ∧ A t ≤ 1 + C₁ * δ) ∧
      (∀ s, ∀ t ∈ Icc (a' s) (b' s), A t = amp s) ∧
      (∀ t, ∀ j ≤ 4, |iteratedDeriv j A t| ≤ C_A) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / 2 →
        (∀ s : Fin M₀, y ≤ a' s ∨ b' s ≤ x) →
        |A y| + ∫ t in x..y, |deriv A t| ≤ 1 + 3 * C₁ * δ) := by
  let w : Fin M₀ → ℝ → ℝ := fun s t =>
    chi ((t - (a' s - 2 * ρ_A)) / ρ_A) * chi (((b' s + 2 * ρ_A) - t) / ρ_A)
  have hw_cd : ∀ s, ContDiff ℝ 5 (w s) := fun s =>
    (contDiff_chi.comp ((contDiff_id.sub contDiff_const).div_const ρ_A)).mul
    (contDiff_chi.comp ((contDiff_const.sub contDiff_id).div_const ρ_A))
  have hw_Icc : ∀ s t, 0 ≤ w s t ∧ w s t ≤ 1 := fun s t => by
    have h1 := chi_mem_Icc ((t - (a' s - 2 * ρ_A)) / ρ_A)
    have h2 := chi_mem_Icc (((b' s + 2 * ρ_A) - t) / ρ_A)
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hw_zero_left : ∀ s t, t ≤ a' s - 2 * ρ_A → w s t = 0 := fun s t ht => by
    dsimp only [w]
    rw [chi_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le), zero_mul]
  have hw_zero_right : ∀ s t, b' s + 2 * ρ_A ≤ t → w s t = 0 := fun s t ht => by
    dsimp only [w]
    rw [show chi (((b' s + 2 * ρ_A) - t) / ρ_A) = 0 from
      chi_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le), mul_zero]
  have hw_one : ∀ s t, a' s - ρ_A ≤ t → t ≤ b' s + ρ_A → w s t = 1 := fun s t h1 h2 => by
    dsimp only [w]
    rw [chi_of_one_le ((one_le_div hρ).mpr (by linarith)),
        chi_of_one_le ((one_le_div hρ).mpr (by linarith)), mul_one]
  have hw_disj : ∀ s₁ s₂ : Fin M₀, s₁ ≠ s₂ → ∀ t, w s₁ t = 0 ∨ w s₂ t = 0 := by
    intro s₁ s₂ hne t
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hsp := hsep s₁ s₂ hlt
      rcases le_or_gt (b' s₁ + 2 * ρ_A) t with h | h
      · exact Or.inl (hw_zero_right s₁ t h)
      · exact Or.inr (hw_zero_left s₂ t (by linarith))
    · have hsp := hsep s₂ s₁ hgt
      rcases le_or_gt (b' s₂ + 2 * ρ_A) t with h | h
      · exact Or.inr (hw_zero_right s₂ t h)
      · exact Or.inl (hw_zero_left s₁ t (by linarith))
  have hw_deriv_nonneg : ∀ s t, t ≤ a' s → 0 ≤ deriv (w s) t := by
    intro s t ht
    have h2 : ∀ u ∈ Iio (a' s + ρ_A), w s u = chi ((u - (a' s - 2 * ρ_A)) / ρ_A) := by
      intro u hu
      dsimp only [w]
      have hge : 1 ≤ ((b' s + 2 * ρ_A) - u) / ρ_A :=
        (one_le_div hρ).mpr (by have := hab' s; linarith [Set.mem_Iio.mp hu])
      rw [chi_of_one_le hge, mul_one]
    have hev : w s =ᶠ[𝓝 t] fun u => chi ((u - (a' s - 2 * ρ_A)) / ρ_A) := by
      filter_upwards [Iio_mem_nhds (by linarith : t < a' s + ρ_A)] with u hu
      exact h2 u hu
    rw [hev.deriv_eq]
    have hd1 := hasDerivAt_chi ((t - (a' s - 2 * ρ_A)) / ρ_A)
    have hd2 : HasDerivAt (fun u => (u - (a' s - 2 * ρ_A)) / ρ_A) ρ_A⁻¹ t := by
      simpa using ((hasDerivAt_id t).fun_sub (hasDerivAt_const t (a' s - 2 * ρ_A))).div_const ρ_A
    have hcomp : HasDerivAt (fun u => chi ((u - (a' s - 2 * ρ_A)) / ρ_A))
        (betaBump ((t - (a' s - 2 * ρ_A)) / ρ_A) * ρ_A⁻¹) t := by
      change HasDerivAt (chi ∘ fun u => (u - (a' s - 2 * ρ_A)) / ρ_A) _ t
      exact hd1.comp t hd2
    rw [hcomp.deriv]
    exact mul_nonneg (betaBump_nonneg _) (inv_pos.mpr hρ).le
  have hw_deriv_nonpos : ∀ s t, b' s ≤ t → deriv (w s) t ≤ 0 := by
    intro s t ht
    have h1 : ∀ u ∈ Ioi (b' s - ρ_A), w s u = chi (((b' s + 2 * ρ_A) - u) / ρ_A) := by
      intro u hu
      dsimp only [w]
      have hge : 1 ≤ (u - (a' s - 2 * ρ_A)) / ρ_A :=
        (one_le_div hρ).mpr (by have := hab' s; linarith [Set.mem_Ioi.mp hu])
      rw [chi_of_one_le hge, one_mul]
    have hev : w s =ᶠ[𝓝 t] fun u => chi (((b' s + 2 * ρ_A) - u) / ρ_A) := by
      filter_upwards [Ioi_mem_nhds (by linarith : b' s - ρ_A < t)] with u hu
      exact h1 u hu
    rw [hev.deriv_eq]
    have hd1 := hasDerivAt_chi (((b' s + 2 * ρ_A) - t) / ρ_A)
    have hd2 : HasDerivAt (fun u => ((b' s + 2 * ρ_A) - u) / ρ_A) (-ρ_A⁻¹) t := by
      have := ((hasDerivAt_const t (b' s + 2 * ρ_A)).fun_sub (hasDerivAt_id t)).div_const ρ_A
      exact this.congr_deriv (by ring)
    have hcomp : HasDerivAt (fun u => chi (((b' s + 2 * ρ_A) - u) / ρ_A))
        (betaBump (((b' s + 2 * ρ_A) - t) / ρ_A) * (-ρ_A⁻¹)) t := by
      change HasDerivAt (chi ∘ fun u => ((b' s + 2 * ρ_A) - u) / ρ_A) _ t
      exact hd1.comp t hd2
    rw [hcomp.deriv]
    have := mul_nonneg (betaBump_nonneg (((b' s + 2 * ρ_A) - t) / ρ_A)) (inv_pos.mpr hρ).le
    linarith
  have hw_deriv_zero_left : ∀ s t, t < a' s - 2 * ρ_A → deriv (w s) t = 0 := by
    intro s t ht
    have hev : w s =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      exact hw_zero_left s u (Set.mem_Iio.mp hu).le
    rw [hev.deriv_eq, deriv_const]
  have hw_deriv_zero_right : ∀ s t, b' s + 2 * ρ_A < t → deriv (w s) t = 0 := by
    intro s t ht
    have hev : w s =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact hw_zero_right s u (Set.mem_Ioi.mp hu).le
    rw [hev.deriv_eq, deriv_const]
  let A_half : ℝ → ℝ := fun t => 1 + ∑ s : Fin M₀, (amp s - 1) * w s t
  have hAhalf_cd : ContDiff ℝ 4 A_half :=
    contDiff_const.add (ContDiff.sum fun s _ => contDiff_const.mul ((hw_cd s).of_le (by norm_num)))
  have hAhalf_bounds : ∀ t, 1 ≤ A_half t ∧ A_half t ≤ 1 + C₁ * δ := by
    intro t
    dsimp only [A_half]
    have hnn : 0 ≤ ∑ s : Fin M₀, (amp s - 1) * w s t :=
      Finset.sum_nonneg fun s _ => mul_nonneg (by linarith [(hamp s).1]) (hw_Icc s t).1
    have hle : ∑ s : Fin M₀, (amp s - 1) * w s t ≤ C₁ * δ := by
      by_cases hex : ∃ s₀ : Fin M₀, w s₀ t ≠ 0
      · obtain ⟨s₀, hs₀⟩ := hex
        have hsum_eq : ∑ s : Fin M₀, (amp s - 1) * w s t = (amp s₀ - 1) * w s₀ t := by
          refine Finset.sum_eq_single s₀ ?_ (fun h => absurd (Finset.mem_univ s₀) h)
          intro s _ hne
          rcases hw_disj s s₀ hne t with h0 | h0
          · rw [h0, mul_zero]
          · exact absurd h0 hs₀
        rw [hsum_eq]
        have h1 : amp s₀ - 1 ≤ C₁ * δ := by linarith [(hamp s₀).2]
        have h2 := hw_Icc s₀ t
        nlinarith [h1, h2.1, h2.2, (hamp s₀).1]
      · push Not at hex
        have h0 : ∑ s : Fin M₀, (amp s - 1) * w s t = 0 :=
          Finset.sum_eq_zero fun s _ => by rw [hex s, mul_zero]
        rw [h0]; positivity
    exact ⟨by linarith, by linarith⟩
  have hAhalf_left1 : ∀ t ∈ Icc (0 : ℝ) ρ_A, A_half t = 1 := by
    intro t ht
    dsimp only [A_half]
    have h0 : ∑ s : Fin M₀, (amp s - 1) * w s t = 0 :=
      Finset.sum_eq_zero fun s _ => by
        rw [hw_zero_left s t (by linarith [ht.2, hleft s]), mul_zero]
    rw [h0, add_zero]
  have hAhalf_right1 : ∀ t ∈ Icc (1 / 2 - ρ_A) (1 / 2), A_half t = 1 := by
    intro t ht
    dsimp only [A_half]
    have h0 : ∑ s : Fin M₀, (amp s - 1) * w s t = 0 :=
      Finset.sum_eq_zero fun s _ => by
        rw [hw_zero_right s t (by linarith [ht.1, hright s]), mul_zero]
    rw [h0, add_zero]
  let A : ℝ → ℝ := evenPeriodic A_half
  have hA_cd : ContDiff ℝ 4 A :=
    contDiff_evenPeriodic (n := 4) hρ (by linarith) hAhalf_cd hAhalf_left1 hAhalf_right1
  have hA_per : Function.Periodic A 1 := evenPeriodic_periodic A_half
  have hA_symm : ∀ t, A (1 - t) = A t := evenPeriodic_symm A_half
  have hA_bounds : ∀ t, 1 ≤ A t ∧ A t ≤ 1 + C₁ * δ := fun t => by
    unfold A evenPeriodic
    split_ifs <;> exact hAhalf_bounds _
  have hA_amp : ∀ s, ∀ t ∈ Icc (a' s) (b' s), A t = amp s := by
    intro s t ht
    have ht0 : 0 ≤ t := by linarith [ht.1, hleft s]
    have ht1 : t ≤ 1 / 2 := by linarith [ht.2, hright s]
    rw [show A t = A_half t from evenPeriodic_eq_on_Icc ht0 ht1]
    dsimp only [A_half]
    have hw1 : w s t = 1 := hw_one s t (by linarith [ht.1]) (by linarith [ht.2])
    have hsum_eq : ∑ s' : Fin M₀, (amp s' - 1) * w s' t = (amp s - 1) * w s t := by
      refine Finset.sum_eq_single s ?_ (fun h => absurd (Finset.mem_univ s) h)
      intro s' _ hne
      rcases hw_disj s' s hne t with h0 | h0
      · rw [h0, mul_zero]
      · rw [hw1] at h0; norm_num at h0
    rw [hsum_eq, hw1]; ring
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_deriv_bound_on_Icc hA_cd 0 1
  have hA_deriv_bd : ∀ t, ∀ j ≤ 4, |iteratedDeriv j A t| ≤ max 1 C₀ := by
    intro t j hj
    have hper_j : Function.Periodic (iteratedDeriv j A) 1 := by
      intro x
      have hev : (fun u => A (u + 1)) =ᶠ[𝓝 x] A :=
        Filter.Eventually.of_forall fun u => hA_per u
      have h1 : iteratedDeriv j (fun u => A (u + 1)) x = iteratedDeriv j A x := hev.iteratedDeriv_eq j
      have hcomp : iteratedDeriv j (fun u => A (u + 1)) x = iteratedDeriv j A (x + 1) :=
        congrFun (iteratedDeriv_comp_add_const j A 1) x
      rw [← hcomp, h1]
    have hq : iteratedDeriv j A t = iteratedDeriv j A (Int.fract t) := by
      have := (hper_j.int_mul (-⌊t⌋) t).symm
      rw [show t + ((-⌊t⌋ : ℤ) : ℝ) * 1 = Int.fract t by rw [Int.fract, Int.cast_neg]; ring] at this
      exact this
    rw [hq]
    exact (hC₀ (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ j hj).trans (le_max_right _ _)
  refine ⟨A, max 1 C₀, le_max_left _ _, hA_cd, hA_per, hA_symm, hA_bounds, hA_amp, hA_deriv_bd, ?_⟩
  intro x y hx0 hxy hy1 hdisj
  have hAy : |A y| ≤ 1 + C₁ * δ := by
    rw [abs_of_nonneg (by linarith [(hA_bounds y).1])]
    exact (hA_bounds y).2
  -- On `[0, 1/2]`, `deriv A t = deriv A_half t` for every `t ∈ (0, 1/2)`, hence on `[0, 1/2]` by continuity.
  have hderiv_eq : ∀ t ∈ Icc (0 : ℝ) (1 / 2), deriv A t = deriv A_half t := by
    intro t ht
    by_cases ht_open : 0 < t ∧ t < 1 / 2
    · have := iteratedDeriv_evenPeriodic_left (g := A_half) ht_open.1 ht_open.2 1
      simpa [A, iteratedDeriv_one] using this
    · rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · have hevA : A =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
          filter_upwards [Ioo_mem_nhds (by linarith : -ρ_A < 0) hρ] with u hu
          rcases le_or_gt 0 u with h0 | h0
          · rw [show A u = A_half u from evenPeriodic_eq_on_Icc h0 (by linarith [hu.2, hρ_small])]
            exact hAhalf_left1 u ⟨h0, hu.2.le⟩
          · rw [show A u = A (-u) from (evenPeriodic_neg A_half u).symm,
                show A (-u) = A_half (-u) from evenPeriodic_eq_on_Icc (by linarith) (by linarith [hu.1, hρ_small])]
            exact hAhalf_left1 (-u) ⟨by linarith, by linarith [hu.1]⟩
        have hevH : A_half =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
          filter_upwards [Ioo_mem_nhds (by linarith : -ρ_A < 0) hρ] with u hu
          dsimp only [A_half]
          have h0 : ∑ s : Fin M₀, (amp s - 1) * w s u = 0 :=
            Finset.sum_eq_zero fun s _ => by
              rw [hw_zero_left s u (by linarith [hu.2, hleft s]), mul_zero]
          rw [h0, add_zero]
        rw [hevA.deriv_eq, hevH.deriv_eq]
      · have hteq : t = 1 / 2 := by
          rcases lt_or_eq_of_le ht.2 with hlt | heq
          · exact absurd ⟨hpos, hlt⟩ ht_open
          · exact heq
        subst hteq
        have hevA : A =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => (1 : ℝ) := by
          filter_upwards [Ioo_mem_nhds (by linarith : 1 / 2 - ρ_A < 1 / 2)
            (by linarith : (1 / 2 : ℝ) < 1 / 2 + ρ_A)] with u hu
          rcases le_or_gt u (1 / 2) with hle | hgt
          · rw [show A u = A_half u from evenPeriodic_eq_on_Icc (by linarith [hu.1, hρ_small]) hle]
            exact hAhalf_right1 u ⟨hu.1.le, hle⟩
          · rw [show A u = A_half (1 - u) from evenPeriodic_eq_on_Icc_right hgt.le (by linarith [hu.2, hρ_small])]
            exact hAhalf_right1 (1 - u) ⟨by linarith [hu.2], by linarith⟩
        have hevH : A_half =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (by linarith : 1 / 2 - ρ_A < 1 / 2)] with u hu
          dsimp only [A_half]
          have h0 : ∑ s : Fin M₀, (amp s - 1) * w s u = 0 :=
            Finset.sum_eq_zero fun s _ => by
              rw [hw_zero_right s u (by linarith [Set.mem_Ioi.mp hu, hright s]), mul_zero]
          rw [h0, add_zero]
        rw [hevA.deriv_eq, hevH.deriv_eq]
  -- Pointwise bound `|deriv A t| ≤ ∑ s, (amp s - 1) * |deriv (w s) t|` on `[x, y]`.
  have hderiv_Ahalf : ∀ t, deriv A_half t = ∑ s : Fin M₀, (amp s - 1) * deriv (w s) t := by
    intro t
    have hhd : HasDerivAt A_half (∑ s : Fin M₀, (amp s - 1) * deriv (w s) t) t := by
      have h1 : HasDerivAt (fun t => ∑ s : Fin M₀, (amp s - 1) * w s t)
          (∑ s : Fin M₀, (amp s - 1) * deriv (w s) t) t := by
        simpa using HasDerivAt.fun_sum (u := Finset.univ)
          (A := fun s t => (amp s - 1) * w s t)
          (A' := fun s => (amp s - 1) * deriv (w s) t)
          fun s _ => ((hw_cd s).differentiable (by norm_num) t).hasDerivAt.const_mul (amp s - 1)
      simpa [A_half] using h1.const_add (1 : ℝ)
    exact hhd.deriv
  have hcont_dw : ∀ s, Continuous (fun t => |deriv (w s) t|) := fun s =>
    (((hw_cd s).continuous_deriv (by norm_num)).abs)
  have hcont_dA : Continuous (fun t => |deriv A t|) :=
    ((hA_cd.continuous_deriv (by norm_num)).abs)
  have hint_le : ∫ t in x..y, |deriv A t| ≤
      ∑ s : Fin M₀, (amp s - 1) * ∫ t in x..y, |deriv (w s) t| := by
    have h1 : ∫ t in x..y, |deriv A t| ≤
        ∫ t in x..y, (∑ s : Fin M₀, (amp s - 1) * |deriv (w s) t|) := by
      refine intervalIntegral.integral_mono_on hxy (hcont_dA.intervalIntegrable x y)
        ((continuous_finsetSum _ fun s _ => continuous_const.mul (hcont_dw s)).intervalIntegrable x y)
        fun t ht => ?_
      rw [hderiv_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hderiv_Ahalf t]
      calc |∑ s : Fin M₀, (amp s - 1) * deriv (w s) t|
          ≤ ∑ s : Fin M₀, |(amp s - 1) * deriv (w s) t| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s : Fin M₀, (amp s - 1) * |deriv (w s) t| := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [abs_mul, abs_of_nonneg (by linarith [(hamp s).1])]
    refine h1.trans_eq ?_
    rw [intervalIntegral.integral_finsetSum (f := fun s t => (amp s - 1) * |deriv (w s) t|) fun s _ =>
      (continuous_const.mul (hcont_dw s)).intervalIntegrable x y]
    refine Finset.sum_congr rfl fun s _ => intervalIntegral.integral_const_mul _ _
  -- At most one `s` has left ramp meeting `(x, y)` and at most one `s` has right ramp meeting `(x, y)`.
  let SL : Finset (Fin M₀) := Finset.univ.filter (fun s => b' s ≤ x ∧ x < b' s + 2 * ρ_A)
  let SR : Finset (Fin M₀) := Finset.univ.filter (fun s => y ≤ a' s ∧ a' s - 2 * ρ_A < y)
  have hSL_card : SL.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ => ?_
    rcases Finset.mem_filter.mp hs₁ with ⟨_, hb1, hx1⟩
    rcases Finset.mem_filter.mp hs₂ with ⟨_, hb2, hx2⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hsep s₁ s₂ hlt; have := hab' s₂; linarith
    · have := hsep s₂ s₁ hgt; have := hab' s₁; linarith
  have hSR_card : SR.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ => ?_
    rcases Finset.mem_filter.mp hs₁ with ⟨_, ha1, hy1'⟩
    rcases Finset.mem_filter.mp hs₂ with ⟨_, ha2, hy2'⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hsep s₁ s₂ hlt; have := hab' s₁; linarith
    · have := hsep s₂ s₁ hgt; have := hab' s₂; linarith
  have hterm_bd : ∀ s : Fin M₀, (amp s - 1) * ∫ t in x..y, |deriv (w s) t| ≤
      (if s ∈ SL then C₁ * δ else 0) + (if s ∈ SR then C₁ * δ else 0) := by
    intro s
    have hamp_s : 0 ≤ amp s - 1 ∧ amp s - 1 ≤ C₁ * δ :=
      ⟨by linarith [(hamp s).1], by linarith [(hamp s).2]⟩
    have hint_le1 : ∀ (hnonneg : ∀ t ∈ Icc x y, 0 ≤ deriv (w s) t),
        ∫ t in x..y, |deriv (w s) t| ≤ 1 := by
      intro hnn
      have hcongr : ∫ t in x..y, |deriv (w s) t| = ∫ t in x..y, deriv (w s) t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hxy] at ht
        exact abs_of_nonneg (hnn t ht)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => ((hw_cd s).differentiable (by norm_num) t).hasDerivAt)
        (((hw_cd s).continuous_deriv (by norm_num)).intervalIntegrable x y)]
      linarith [(hw_Icc s x).1, (hw_Icc s y).2]
    have hint_le1_neg : ∀ (hnonpos : ∀ t ∈ Icc x y, deriv (w s) t ≤ 0),
        ∫ t in x..y, |deriv (w s) t| ≤ 1 := by
      intro hnp
      have hcongr : ∫ t in x..y, |deriv (w s) t| = ∫ t in x..y, -deriv (w s) t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hxy] at ht
        exact abs_of_nonpos (hnp t ht)
      rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => ((hw_cd s).differentiable (by norm_num) t).hasDerivAt)
        (((hw_cd s).continuous_deriv (by norm_num)).intervalIntegrable x y)]
      linarith [(hw_Icc s x).2, (hw_Icc s y).1]
    rcases hdisj s with hya | hbx
    · by_cases hlt : a' s - 2 * ρ_A < y
      · have hsR : s ∈ SR := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hya, hlt⟩
        have hi : ∫ t in x..y, |deriv (w s) t| ≤ 1 :=
          hint_le1 fun t ht => hw_deriv_nonneg s t (by linarith [ht.2])
        have h1 : (amp s - 1) * ∫ t in x..y, |deriv (w s) t| ≤ C₁ * δ := by
          have hi0 : 0 ≤ ∫ t in x..y, |deriv (w s) t| :=
            intervalIntegral.integral_nonneg hxy fun _ _ => abs_nonneg _
          nlinarith
        have hL0 : 0 ≤ (if s ∈ SL then C₁ * δ else 0) := by split_ifs <;> positivity
        rw [if_pos hsR]; linarith
      · have hle : y ≤ a' s - 2 * ρ_A := not_lt.mp hlt
        have hzero : ∫ t in x..y, |deriv (w s) t| = 0 := by
          have hcongr : ∫ t in x..y, |deriv (w s) t| = ∫ t in x..y, deriv (w s) t := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le hxy] at ht
            exact abs_of_nonneg (hw_deriv_nonneg s t (by linarith [ht.2]))
          rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => ((hw_cd s).differentiable (by norm_num) t).hasDerivAt)
            (((hw_cd s).continuous_deriv (by norm_num)).intervalIntegrable x y),
            hw_zero_left s y hle, hw_zero_left s x (by linarith), sub_self]
        rw [hzero, mul_zero]
        have h1 : 0 ≤ (if s ∈ SL then C₁ * δ else 0) := by split_ifs <;> positivity
        have h2 : 0 ≤ (if s ∈ SR then C₁ * δ else 0) := by split_ifs <;> positivity
        linarith
    · by_cases hlt : x < b' s + 2 * ρ_A
      · have hsL : s ∈ SL := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hbx, hlt⟩
        have hi : ∫ t in x..y, |deriv (w s) t| ≤ 1 :=
          hint_le1_neg fun t ht => hw_deriv_nonpos s t (by linarith [ht.1])
        have h1 : (amp s - 1) * ∫ t in x..y, |deriv (w s) t| ≤ C₁ * δ := by
          have hi0 : 0 ≤ ∫ t in x..y, |deriv (w s) t| :=
            intervalIntegral.integral_nonneg hxy fun _ _ => abs_nonneg _
          nlinarith
        have hR0 : 0 ≤ (if s ∈ SR then C₁ * δ else 0) := by split_ifs <;> positivity
        rw [if_pos hsL]; linarith
      · have hge : b' s + 2 * ρ_A ≤ x := not_lt.mp hlt
        have hzero : ∫ t in x..y, |deriv (w s) t| = 0 := by
          have hcongr : ∫ t in x..y, |deriv (w s) t| = ∫ t in x..y, -deriv (w s) t := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le hxy] at ht
            exact abs_of_nonpos (hw_deriv_nonpos s t (by linarith [ht.1]))
          rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => ((hw_cd s).differentiable (by norm_num) t).hasDerivAt)
            (((hw_cd s).continuous_deriv (by norm_num)).intervalIntegrable x y),
            hw_zero_right s y (by linarith), hw_zero_right s x hge, sub_self, neg_zero]
        rw [hzero, mul_zero]
        have h1 : 0 ≤ (if s ∈ SL then C₁ * δ else 0) := by split_ifs <;> positivity
        have h2 : 0 ≤ (if s ∈ SR then C₁ * δ else 0) := by split_ifs <;> positivity
        linarith
  have hsum_bd : ∑ s : Fin M₀, (amp s - 1) * ∫ t in x..y, |deriv (w s) t| ≤ 2 * C₁ * δ := by
    calc ∑ s : Fin M₀, (amp s - 1) * ∫ t in x..y, |deriv (w s) t|
        ≤ ∑ s : Fin M₀, ((if s ∈ SL then C₁ * δ else 0) + (if s ∈ SR then C₁ * δ else 0)) :=
          Finset.sum_le_sum fun s _ => hterm_bd s
      _ = (∑ s : Fin M₀, if s ∈ SL then C₁ * δ else 0) +
          (∑ s : Fin M₀, if s ∈ SR then C₁ * δ else 0) := Finset.sum_add_distrib
      _ = (SL.card : ℝ) * (C₁ * δ) + (SR.card : ℝ) * (C₁ * δ) := by
          simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (C₁ * δ) + 1 * (C₁ * δ) := by
          have h1 : (SL.card : ℝ) ≤ 1 := by exact_mod_cast hSL_card
          have h2 : (SR.card : ℝ) ≤ 1 := by exact_mod_cast hSR_card
          nlinarith [mul_nonneg hC₁ hδ]
      _ = 2 * C₁ * δ := by ring
  linarith

/- ### Section 5A: Fourier bridge and tail decay bound -/

/-- Interval integral of the indicator of `[a, b]` over `[0, 1]` is at most `b - a`. -/
lemma integral_indicator_Icc_le {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (Set.indicator (Icc a b) (fun _ : ℝ => (1 : ℝ))) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, Set.indicator (Icc a b) (fun _ : ℝ => (1 : ℝ)) t) ≤ b - a := by
  have hint : Integrable (Set.indicator (Icc a b) (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine ⟨hint.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc ∫ t in Ioc (0 : ℝ) 1, Set.indicator (Icc a b) (fun _ : ℝ => (1 : ℝ)) t
      ≤ ∫ t : ℝ, Set.indicator (Icc a b) (fun _ : ℝ => (1 : ℝ)) t :=
        MeasureTheory.setIntegral_le_integral hint
          (Filter.Eventually.of_forall fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) t)
    _ = (volume (Icc a b)).toReal := by
        rw [MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Icc, smul_eq_mul, mul_one]; rfl
    _ = b - a := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Tail summability, Fourier series representation, and `O(1/N)` tail L¹ bound for a smooth
even-periodic phase derivative `Φ'` and amplitude `A` with `Q` narrow transition slivers. -/
lemma tail_summable_and_bound {Q N : ℕ}
    {A Φ' : ℝ → ℝ} {δ τ C_A C_ψ : ℝ}
    {slivL slivR : Fin Q → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hN_lo : 2 / δ ≤ (N : ℝ))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hCA : 1 ≤ C_A) (hCψ : 1 ≤ C_ψ)
    (hA4 : ContDiff ℝ 4 A) (hA_per : Function.Periodic A 1) (hA_symm : ∀ t, A (1 - t) = A t)
    (hA_bd : ∀ t, ∀ j ≤ 4, |iteratedDeriv j A t| ≤ C_A)
    (hΦ'4 : ContDiff ℝ 4 Φ') (hΦ'_per : Function.Periodic Φ' 1) (hΦ'_symm : ∀ t, Φ' (1 - t) = Φ' t)
    (hM_int : ∃ M : ℤ, 2 * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), Φ' t) = (M : ℝ))
    (hΦ'_range : ∀ t, (δ / 2) * (N : ℝ) ≤ Φ' t ∧ Φ' t ≤ (1 - δ / 2) * (N : ℝ))
    (hsliv_le : ∀ q, slivL q ≤ slivR q)
    (hsliv_w : ∀ q, slivR q - slivL q ≤ τ)
    (hΦ'_off : ∀ t ∈ Icc (0 : ℝ) 1, (∀ q, t ∉ Icc (slivL q) (slivR q)) →
      ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j Φ' t| ≤ C_ψ * (N : ℝ))
    (hΦ'_on : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j Φ' t| ≤ C_ψ * (N : ℝ) * τ⁻¹ ^ j) :
    let Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Φ' s
    let B : ℝ → ℂ := fun t => (A t : ℂ) * e (Φ t)
    let b : ℤ → ℝ := fun k => (∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t)).re
    let C₀ : ℝ := 65536 * C_A * (16 * (C_ψ * (2 / δ) + 1)) ^ 16
    (∀ k : ℤ, b k = 2 * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), (A t : ℂ) * e (Φ t - (k : ℝ) * t)).re) ∧
    Summable (fun k : ℤ => |b k|) ∧
    (∀ t : ℝ, HasSum (fun k : ℤ => (b k : ℂ) * e ((k : ℝ) * t)) (B t)) ∧
    (∑' k : {k : ℤ // k < 0 ∨ (N : ℤ) ≤ k}, |b k.val|) ≤
      4 * C₀ * (1 + (Q : ℝ) * τ⁻¹ ^ 3) / ((δ / 2) * (N : ℝ)) ^ 3 := by
  intro Φ B b C₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℝ) < 2 / δ := by positivity
    linarith
  have hM₀_ge1 : 1 ≤ (δ / 2) * (N : ℝ) := by
    have h1 : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ0.ne']
    have h2 : (2 / δ) * (δ / 2) ≤ (N : ℝ) * (δ / 2) :=
      mul_le_mul_of_nonneg_right hN_lo (by positivity)
    linarith
  have h1le_invτ : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hΦ'4.continuous.intervalIntegrable 0 t)
      (hΦ'4.continuous.stronglyMeasurableAtFilter _ _) hΦ'4.continuous.continuousAt
  have hΦ5 : ContDiff ℝ 5 Φ := by
    have h5 : ContDiff ℝ (((4 : ℕ) : WithTop ℕ∞) + 1) Φ := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun t => (hΦ_deriv t).differentiableAt, by norm_num, ?_⟩
      have heq : deriv Φ = Φ' := funext fun t => (hΦ_deriv t).deriv
      rw [heq]; exact hΦ'4
    rwa [show ((4 : ℕ) : WithTop ℕ∞) + 1 = 5 by norm_cast] at h5
  obtain ⟨M, hM⟩ := hM_int
  have hΦ_one : Φ 1 = (M : ℝ) := by
    dsimp only [Φ]
    have hsp : ∫ s in (0 : ℝ)..1, Φ' s =
        (∫ s in (0 : ℝ)..(1 / 2 : ℝ), Φ' s) + (∫ s in (1 / 2 : ℝ)..1, Φ' s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hΦ'4.continuous.intervalIntegrable 0 (1 / 2))
        (hΦ'4.continuous.intervalIntegrable (1 / 2) 1)).symm
    have hsub : ∫ s in (1 / 2 : ℝ)..1, Φ' s = ∫ s in (0 : ℝ)..(1 / 2 : ℝ), Φ' s := by
      have h1 := intervalIntegral.integral_comp_sub_left Φ' (1 : ℝ) (a := (1 / 2 : ℝ)) (b := (1 : ℝ))
      rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
      rw [← h1]
      exact intervalIntegral.integral_congr fun t _ => (hΦ'_symm t).symm
    linarith
  have hΦ_shift : ∀ t : ℝ, Φ (t + 1) = Φ t + (M : ℝ) := by
    intro t
    have hd : ∀ x : ℝ, HasDerivAt (fun x => Φ (x + 1) - Φ x) (Φ' (x + 1) - Φ' x) x := fun x => by
      have h1 : HasDerivAt (fun x => Φ (x + 1)) (Φ' (x + 1) * 1) x := by
        change HasDerivAt (Φ ∘ fun x => x + 1) _ x
        exact (hΦ_deriv (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
      simpa using h1.fun_sub (hΦ_deriv x)
    have hconst : (fun x => Φ (x + 1) - Φ x) t = (fun x => Φ (x + 1) - Φ x) 0 :=
      is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
        (fun x => by rw [(hd x).deriv, hΦ'_per x, sub_self]) t 0
    simp only [zero_add, Φ, intervalIntegral.integral_same, sub_zero] at hconst
    linarith [hΦ_one]
  have hΦ_symm : ∀ t : ℝ, Φ (1 - t) = (M : ℝ) - Φ t := by
    intro t
    have hd : ∀ x : ℝ, HasDerivAt (fun x => Φ (1 - x) + Φ x) (Φ' (1 - x) * (-1) + Φ' x) x := fun x => by
      have h1 : HasDerivAt (fun x => Φ (1 - x)) (Φ' (1 - x) * (-1)) x := by
        change HasDerivAt (Φ ∘ fun x => 1 - x) _ x
        exact (hΦ_deriv (1 - x)).comp x (by simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x))
      exact h1.fun_add (hΦ_deriv x)
    have hconst : (fun x => Φ (1 - x) + Φ x) t = (fun x => Φ (1 - x) + Φ x) 0 :=
      is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
        (fun x => by rw [(hd x).deriv, hΦ'_symm x]; ring) t 0
    simp only [sub_zero, Φ, intervalIntegral.integral_same, add_zero] at hconst
    linarith [hΦ_one]
  have hBc : Continuous B :=
    (Complex.continuous_ofReal.comp hA4.continuous).mul (continuous_e.comp hΦ5.continuous)
  have hBper : Function.Periodic B 1 := by
    intro t
    dsimp only [B]
    rw [hA_per t, hΦ_shift t, OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add,
      e_int, mul_one]
  have hBherm : ∀ t : ℝ, B (1 - t) = starRingEnd ℂ (B t) := by
    intro t
    dsimp only [B]
    rw [hA_symm t, hΦ_symm t, sub_eq_add_neg,
      OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add, e_int, one_mul,
      map_mul, Complex.conj_ofReal, e_neg]
  -- Half-interval formula for `b k`.
  have hb_half : ∀ k : ℤ, b k = 2 * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), (A t : ℂ) * e (Φ t - (k : ℝ) * t)).re := by
    intro k
    dsimp only [b]
    have hci : Continuous (fun t : ℝ => B t * e (-(k : ℝ) * t)) :=
      hBc.mul (continuous_e.comp (continuous_const.mul continuous_id))
    have hsp : ∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t) =
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), B t * e (-(k : ℝ) * t)) +
        (∫ t in (1 / 2 : ℝ)..1, B t * e (-(k : ℝ) * t)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hci.intervalIntegrable 0 (1 / 2)) (hci.intervalIntegrable (1 / 2) 1)).symm
    have hright : ∫ t in (1 / 2 : ℝ)..1, B t * e (-(k : ℝ) * t) =
        starRingEnd ℂ (∫ t in (0 : ℝ)..(1 / 2 : ℝ), B t * e (-(k : ℝ) * t)) := by
      rw [← intervalIntegral_conj (hci.intervalIntegrable 0 (1 / 2))]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun t => starRingEnd ℂ (B t * e (-(k : ℝ) * t))) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := (1 : ℝ))
      rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [map_mul, hBherm t, RingHomCompTriple.comp_apply, RingHom.id_apply, ← e_neg]
      congr 1
      have h1 : -(k : ℝ) * t = -(k : ℝ) + -(-(k : ℝ) * (1 - t)) := by ring
      rw [h1, OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add]
      have hnegk : e (-(k : ℝ)) = 1 := by
        simpa using e_int (-k)
      rw [hnegk, one_mul]
    rw [hsp, hright, Complex.add_re, Complex.conj_re]
    have hcomb : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), B t * e (-(k : ℝ) * t) =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (A t : ℂ) * e (Φ t - (k : ℝ) * t) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [B]
      rw [mul_assoc, ← OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add]
      congr 2; ring
    rw [hcomb]; ring
  -- Pointwise Fourier coefficient bound for any `k` with `k < 0 ∨ N ≤ k` and distance `M_k`.
  have hcoeff_bd : ∀ (k : ℤ) (M_k : ℝ),
      (δ / 2) * (N : ℝ) ≤ M_k →
      (∀ t : ℝ, M_k ≤ |Φ' t - (k : ℝ)|) →
      ‖∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t)‖ ≤ C₀ * (1 + (Q : ℝ) * τ⁻¹ ^ 3) / M_k ^ 4 := by
    intro k M_k hMk_lo hMk_abs
    have hMk_pos : 0 < M_k := by linarith
    let ψ : ℝ → ℝ := fun t => Φ t - (k : ℝ) * t
    have hψ5 : ContDiff ℝ 5 ψ := hΦ5.sub (contDiff_const.mul contDiff_id)
    have hψ_deriv : ∀ t, deriv ψ t = Φ' t - (k : ℝ) := fun t => by
      have hd : HasDerivAt ψ (Φ' t - (k : ℝ) * 1) t :=
        (hΦ_deriv t).fun_sub ((hasDerivAt_id t).const_mul (k : ℝ))
      simpa using hd.deriv
    have hψ'_per : Function.Periodic (deriv ψ) 1 := fun t => by
      rw [hψ_deriv, hψ_deriv, hΦ'_per t]
    have he_per : Function.Periodic (fun t => e (ψ t)) 1 := fun t => by
      dsimp only [ψ]
      have h1 : Φ (t + 1) - (k : ℝ) * (t + 1) = (Φ t - (k : ℝ) * t) + ((M - k : ℤ) : ℝ) := by
        rw [hΦ_shift t]; push_cast; ring
      rw [h1, OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add, e_int, mul_one]
    have hne : ∀ t, deriv ψ t ≠ 0 := fun t h0 => by
      have := hMk_abs t; rw [← hψ_deriv t, h0, abs_zero] at this; linarith
    have hrew_int : ∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t) =
        ∫ t in (0 : ℝ)..1, (A t : ℂ) * e (ψ t) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [B, ψ]
      rw [mul_assoc, ← OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add]
      congr 2; ring
    rw [hrew_int]
    have hibp := periodic_ibp_four_le hA4 hA_per hψ5 hψ'_per he_per hne
    have hψ'_id : ∀ j, 1 ≤ j → ∀ t, iteratedDeriv j (deriv ψ) t = iteratedDeriv j Φ' t := by
      intro j hj t
      have hfun : deriv ψ = fun s => Φ' s - (k : ℝ) := funext hψ_deriv
      rw [hfun]
      cases j with
      | zero => omega
      | succ m =>
        rw [iteratedDeriv_succ']
        have hd_sub : deriv (fun s => Φ' s - (k : ℝ)) = deriv Φ' := by
          ext s; exact deriv_sub_const (k : ℝ)
        rw [hd_sub, ← iteratedDeriv_succ']
    have hN_le_Mk : (N : ℝ) ≤ (2 / δ) * M_k := by
      have h1 : (2 / δ) * ((δ / 2) * (N : ℝ)) = (N : ℝ) := by field_simp [hδ0.ne']
      have h2 : (2 / δ) * ((δ / 2) * (N : ℝ)) ≤ (2 / δ) * M_k :=
        mul_le_mul_of_nonneg_left hMk_lo (by positivity)
      linarith
    have hA_on : ∀ B_sc : ℝ, 1 ≤ B_sc → ∀ t, ∀ j ≤ 4, |iteratedDeriv j A t| ≤ C_A * B_sc ^ j := by
      intro B_sc hB t j hj
      calc |iteratedDeriv j A t| ≤ C_A := hA_bd t j hj
        _ = C_A * 1 := by ring
        _ ≤ C_A * B_sc ^ j := mul_le_mul_of_nonneg_left (one_le_pow₀ hB) (by linarith)
    -- Pointwise bound on `|(realIbpStep ψ)^[4] A t|` over `[0, 1]`.
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        |(realIbpStep ψ)^[4] A t| ≤
          C₀ / M_k ^ 4 + ∑ q : Fin Q, (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
            Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t := by
      intro t ht
      by_cases hoff : ∀ q : Fin Q, t ∉ Icc (slivL q) (slivR q)
      · have hstep := realIbpStep_four_bound hMk_pos (by linarith : 0 ≤ C_A)
          (by positivity : 0 ≤ C_ψ * (2 / δ)) zero_le_one hA4 hψ5 hne
          (by rw [hψ_deriv t]; exact hMk_abs t)
          (fun j hj1 hj4 => by
            rw [hψ'_id j hj1 t, one_pow, mul_one]
            calc |iteratedDeriv j Φ' t| ≤ C_ψ * (N : ℝ) := hΦ'_off t ht hoff j hj1 hj4
              _ ≤ C_ψ * ((2 / δ) * M_k) := mul_le_mul_of_nonneg_left hN_le_Mk (by linarith)
              _ = C_ψ * (2 / δ) * M_k := by ring)
          (fun j hj => by simpa using hA_bd t j hj)
        have hnn : 0 ≤ ∑ q : Fin Q, (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
            Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t :=
          Finset.sum_nonneg fun q _ => mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
        have hstep' : |(realIbpStep ψ)^[4] A t| ≤ C₀ / M_k ^ 4 := by
          simpa [C₀] using hstep
        linarith
      · push Not at hoff
        obtain ⟨q₀, hq₀⟩ := hoff
        have hstep := realIbpStep_four_bound hMk_pos (by linarith : 0 ≤ C_A)
          (by positivity : 0 ≤ C_ψ * (2 / δ)) (inv_pos.mpr hτ0).le hA4 hψ5 hne
          (by rw [hψ_deriv t]; exact hMk_abs t)
          (fun j hj1 hj4 => by
            rw [hψ'_id j hj1 t]
            calc |iteratedDeriv j Φ' t| ≤ C_ψ * (N : ℝ) * τ⁻¹ ^ j := hΦ'_on t ht j hj1 hj4
              _ ≤ C_ψ * ((2 / δ) * M_k) * τ⁻¹ ^ j :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le_Mk (by linarith))
                    (by positivity)
              _ = C_ψ * (2 / δ) * M_k * τ⁻¹ ^ j := by ring)
          (hA_on τ⁻¹ h1le_invτ t)
        have hstep' : |(realIbpStep ψ)^[4] A t| ≤ C₀ * τ⁻¹ ^ 4 / M_k ^ 4 := by
          simpa [C₀] using hstep
        have hterm_q0 : C₀ * τ⁻¹ ^ 4 / M_k ^ 4 ≤
            ∑ q : Fin Q, (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
              Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t := by
          calc C₀ * τ⁻¹ ^ 4 / M_k ^ 4
              = (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
                  Set.indicator (Icc (slivL q₀) (slivR q₀)) (fun _ : ℝ => (1 : ℝ)) t := by
                rw [Set.indicator_of_mem hq₀, mul_one]
            _ ≤ ∑ q : Fin Q, (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
                  Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t :=
                Finset.single_le_sum (f := fun q => (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
                  Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t)
                  (fun q _ => mul_nonneg (by positivity)
                    (Set.indicator_nonneg (fun _ _ => zero_le_one) t))
                  (Finset.mem_univ q₀)
        have h0 : 0 ≤ C₀ / M_k ^ 4 := by positivity
        linarith
    have hcont_g4 : Continuous (fun t => |(realIbpStep ψ)^[4] A t|) := by
      have hg1 : ContDiff ℝ 3 (realIbpStep ψ A) :=
        contDiff_realIbpStep (k := 3) (by simpa using hA4) (by simpa using hψ5) hne
      have hg2 : ContDiff ℝ 2 (realIbpStep ψ (realIbpStep ψ A)) :=
        contDiff_realIbpStep (k := 2) (by simpa using hg1) (hψ5.of_le (by norm_num)) hne
      have hg3 : ContDiff ℝ 1 (realIbpStep ψ (realIbpStep ψ (realIbpStep ψ A))) :=
        contDiff_realIbpStep (k := 1) (by simpa using hg2) (hψ5.of_le (by norm_num)) hne
      have hg4 : ContDiff ℝ 0 ((realIbpStep ψ)^[4] A) :=
        contDiff_realIbpStep (k := 0) (by simpa using hg3) (hψ5.of_le (by norm_num)) hne
      exact hg4.continuous.abs
    have hind_int : ∀ q : Fin Q,
        IntervalIntegrable (fun t => (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
          Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t) volume 0 1 := fun q =>
      (integral_indicator_Icc_le (hsliv_le q)).1.const_mul _
    have hsum_ind_int : IntervalIntegrable (fun t => ∑ q : Fin Q, (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
        Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t) volume 0 1 := by
      have hfn : (fun t => ∑ q : Fin Q, (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
          Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t) =
          ∑ q : Fin Q, (fun t => (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
            Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t) := by
        ext t; simp [Finset.sum_apply]
      rw [hfn]
      exact IntervalIntegrable.sum Finset.univ fun q _ => hind_int q
    have hrhs_int : IntervalIntegrable (fun t => C₀ / M_k ^ 4 +
        ∑ q : Fin Q, (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
          Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t) volume 0 1 :=
      intervalIntegrable_const.add hsum_ind_int
    calc ‖∫ t in (0 : ℝ)..1, (A t : ℂ) * e (ψ t)‖
        ≤ ∫ t in (0 : ℝ)..1, |(realIbpStep ψ)^[4] A t| := hibp
      _ ≤ ∫ t in (0 : ℝ)..1, (C₀ / M_k ^ 4 +
            ∑ q : Fin Q, (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
              Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t) :=
          intervalIntegral.integral_mono_on zero_le_one (hcont_g4.intervalIntegrable 0 1) hrhs_int hpt
      _ = C₀ / M_k ^ 4 + ∑ q : Fin Q, (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
            ∫ t in (0 : ℝ)..1, Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hsum_ind_int]
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
          congr 1
          rw [intervalIntegral.integral_finsetSum
            (f := fun q t => (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) *
              Set.indicator (Icc (slivL q) (slivR q)) (fun _ : ℝ => (1 : ℝ)) t)
            fun q _ => hind_int q]
          refine Finset.sum_congr rfl fun q _ => intervalIntegral.integral_const_mul _ _
      _ ≤ C₀ / M_k ^ 4 + ∑ _q : Fin Q, (C₀ * τ⁻¹ ^ 4 / M_k ^ 4) * τ := by
          gcongr with q _
          exact ((integral_indicator_Icc_le (hsliv_le q)).2).trans (hsliv_w q)
      _ = C₀ * (1 + (Q : ℝ) * τ⁻¹ ^ 3) / M_k ^ 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hτ0.ne', hMk_pos.ne']
  -- Summability and tail bound via `summable_inv_add_pow_four`.
  set M₀_tail : ℝ := (δ / 2) * (N : ℝ)
  set C_tot : ℝ := C₀ * (1 + (Q : ℝ) * τ⁻¹ ^ 3)
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  obtain ⟨hsum_inv, htsum_inv⟩ := summable_inv_add_pow_four hM₀_ge1
  let fnorm : ℤ → ℝ := fun k => ‖∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t)‖
  have hneg_le : ∀ d : ℕ, fnorm (-(d + 1 : ℤ)) ≤ C_tot * (1 / (M₀_tail + (d : ℝ)) ^ 4) := by
    intro d
    rw [mul_one_div]
    refine hcoeff_bd (-(d + 1 : ℤ)) (M₀_tail + (d : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) d])
      fun t => ?_
    have h1 := (hΦ'_range t).1
    have hge : M₀_tail + (d : ℝ) ≤ Φ' t - ((-(d + 1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    exact hge.trans (le_abs_self _)
  have hpos_le : ∀ d : ℕ, fnorm ((N : ℤ) + (d : ℤ)) ≤ C_tot * (1 / (M₀_tail + (d : ℝ)) ^ 4) := by
    intro d
    rw [mul_one_div]
    refine hcoeff_bd ((N : ℤ) + (d : ℤ)) (M₀_tail + (d : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) d])
      fun t => ?_
    have h2 := (hΦ'_range t).2
    have hle : Φ' t - (((N : ℤ) + (d : ℤ) : ℤ) : ℝ) ≤ -(M₀_tail + (d : ℝ)) := by
      push_cast; dsimp only [M₀_tail]; linarith
    have hneg : M₀_tail + (d : ℝ) ≤ -(Φ' t - (((N : ℤ) + (d : ℤ) : ℤ) : ℝ)) := by linarith
    exact hneg.trans (neg_le_abs _)
  have hsum_neg : Summable (fun d : ℕ => fnorm (-(d + 1 : ℤ))) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hneg_le (hsum_inv.mul_left C_tot)
  have hsum_pos : Summable (fun d : ℕ => fnorm ((N : ℤ) + (d : ℤ))) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpos_le (hsum_inv.mul_left C_tot)
  have htsum_neg : (∑' d : ℕ, fnorm (-(d + 1 : ℤ))) ≤ 2 * C_tot / M₀_tail ^ 3 := by
    calc ∑' d : ℕ, fnorm (-(d + 1 : ℤ))
        ≤ ∑' d : ℕ, C_tot * (1 / (M₀_tail + (d : ℝ)) ^ 4) :=
          hsum_neg.tsum_le_tsum hneg_le (hsum_inv.mul_left C_tot)
      _ = C_tot * ∑' d : ℕ, 1 / (M₀_tail + (d : ℝ)) ^ 4 := tsum_mul_left
      _ ≤ C_tot * (2 / M₀_tail ^ 3) := mul_le_mul_of_nonneg_left htsum_inv hC_tot_nn
      _ = 2 * C_tot / M₀_tail ^ 3 := by ring
  have htsum_pos : (∑' d : ℕ, fnorm ((N : ℤ) + (d : ℤ))) ≤ 2 * C_tot / M₀_tail ^ 3 := by
    calc ∑' d : ℕ, fnorm ((N : ℤ) + (d : ℤ))
        ≤ ∑' d : ℕ, C_tot * (1 / (M₀_tail + (d : ℝ)) ^ 4) :=
          hsum_pos.tsum_le_tsum hpos_le (hsum_inv.mul_left C_tot)
      _ = C_tot * ∑' d : ℕ, 1 / (M₀_tail + (d : ℝ)) ^ 4 := tsum_mul_left
      _ ≤ C_tot * (2 / M₀_tail ^ 3) := mul_le_mul_of_nonneg_left htsum_inv hC_tot_nn
      _ = 2 * C_tot / M₀_tail ^ 3 := by ring
  -- Equivalence `{k : ℤ // k < 0 ∨ (N : ℤ) ≤ k} ≃ ℕ ⊕ ℕ`.
  let eTail : {k : ℤ // k < 0 ∨ (N : ℤ) ≤ k} ≃ ℕ ⊕ ℕ :=
    { toFun := fun k =>
        if k.val < 0 then Sum.inl ((-k.val - 1).toNat)
        else Sum.inr ((k.val - (N : ℤ)).toNat)
      invFun := fun
        | Sum.inl d => ⟨-(d + 1 : ℤ), Or.inl (by omega)⟩
        | Sum.inr d => ⟨(N : ℤ) + (d : ℤ), Or.inr (by omega)⟩
      left_inv := fun k => by
        rcases k with ⟨k, hk⟩
        dsimp only
        split_ifs with hlt
        · exact Subtype.ext (by dsimp only; omega)
        · exact Subtype.ext (by dsimp only; omega)
      right_inv := fun x => by
        rcases x with d | d
        · dsimp only
          rw [if_pos (by omega : -(d + 1 : ℤ) < 0)]
          congr 1; omega
        · dsimp only
          rw [if_neg (by omega : ¬ ((N : ℤ) + (d : ℤ) < 0))]
          congr 1; omega }
  have hsum_tail : Summable (fun k : {k : ℤ // k < 0 ∨ (N : ℤ) ≤ k} => fnorm k.val) := by
    rw [← eTail.symm.summable_iff]
    exact Summable.sum (fun x : ℕ ⊕ ℕ => fnorm (eTail.symm x).val) hsum_neg hsum_pos
  have htsum_tail : (∑' k : {k : ℤ // k < 0 ∨ (N : ℤ) ≤ k}, fnorm k.val) ≤ 4 * C_tot / M₀_tail ^ 3 := by
    rw [← eTail.symm.tsum_eq]
    have hsplit : (∑' x : ℕ ⊕ ℕ, fnorm (eTail.symm x).val) =
        (∑' d : ℕ, fnorm (-(d + 1 : ℤ))) + (∑' d : ℕ, fnorm ((N : ℤ) + (d : ℤ))) :=
      Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ => fnorm (eTail.symm x).val) hsum_neg hsum_pos
    rw [hsplit]
    have hadd4 : 2 * C_tot / M₀_tail ^ 3 + 2 * C_tot / M₀_tail ^ 3 = 4 * C_tot / M₀_tail ^ 3 := by ring
    linarith
  -- Full `ℤ` summability from tail summability + finite complement `[0, N)`.
  have hsum_all : Summable fnorm := by
    have hcomp_fin : ({k : ℤ | k < 0 ∨ (N : ℤ) ≤ k}ᶜ : Set ℤ).Finite := by
      have hsub : ({k : ℤ | k < 0 ∨ (N : ℤ) ≤ k}ᶜ : Set ℤ) ⊆ Set.Ico (0 : ℤ) (N : ℤ) := by
        intro k hk
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hk
        exact ⟨hk.1, hk.2⟩
      exact (Set.finite_Ico (0 : ℤ) (N : ℤ)).subset hsub
    have : Fintype ({k : ℤ | k < 0 ∨ (N : ℤ) ≤ k}ᶜ : Set ℤ) := hcomp_fin.fintype
    have hsum_comp : Summable (fun k : ({k : ℤ | k < 0 ∨ (N : ℤ) ≤ k}ᶜ : Set ℤ) => fnorm k.val) :=
      (hasSum_fintype _).summable
    exact (summable_subtype_and_compl (s := {k : ℤ | k < 0 ∨ (N : ℤ) ≤ k})).mp
      ⟨hsum_tail, hsum_comp⟩
  obtain ⟨hreal, hsum_abs, hhasSum⟩ := fourier_bridge hBc hBper hBherm hsum_all
  have htail_abs : (∑' k : {k : ℤ // k < 0 ∨ (N : ℤ) ≤ k}, |b k.val|) ≤
      4 * C₀ * (1 + (Q : ℝ) * τ⁻¹ ^ 3) / ((δ / 2) * (N : ℝ)) ^ 3 := by
    have hcongr : (fun k : {k : ℤ // k < 0 ∨ (N : ℤ) ≤ k} => |b k.val|) =
        fun k => fnorm k.val := by
      ext k
      dsimp only [fnorm]
      rw [← hreal k.val, Complex.norm_real, Real.norm_eq_abs]
    rw [hcongr]
    simpa [C_tot, M₀_tail, mul_assoc] using htsum_tail
  exact ⟨hb_half, hsum_abs, hhasSum, htail_abs⟩

/- ### Section 5B: Half-interval splitting, main-interval regimes, and gap-core bounds -/

/-- Exact decomposition of `∫_0^{1/2} F` into main intervals `[a' s, b' s]`, gap cores
`[gapL j + 2τ, gapR j - 2τ]`, and the `2(M₀ + 1)` gap-edge slivers of width `2τ`. -/
lemma integral_split_gaps_and_mains {M₀ : ℕ}
    (a' b' : Fin M₀ → ℝ) (gapL gapR : Fin (M₀ + 1) → ℝ) (τ : ℝ)
    (hgap0 : gapL 0 = 0) (hgap_end : gapR ⟨M₀, Nat.lt_succ_self M₀⟩ = 1 / 2)
    (hgapR_eq : ∀ s : Fin M₀, gapR s.castSucc = a' s)
    (hgapL_eq : ∀ s : Fin M₀, gapL s.succ = b' s)
    {F : ℝ → ℂ} (hF : Continuous F) :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F t =
      (∑ s : Fin M₀, ∫ t in (a' s)..(b' s), F t) +
      (∑ j : Fin (M₀ + 1), ∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ), F t) +
      (∑ j : Fin (M₀ + 1), ((∫ t in (gapL j)..(gapL j + 2 * τ), F t) +
        (∫ t in (gapR j - 2 * τ)..(gapR j), F t))) := by
  have hind : ∀ (m : ℕ) (hm : m ≤ M₀),
      ∫ t in (0 : ℝ)..gapR ⟨m, Nat.lt_succ_of_le hm⟩, F t =
        (∑ s ∈ Finset.univ.filter (fun s : Fin M₀ => s.val < m), ∫ t in (a' s)..(b' s), F t) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (M₀ + 1) => j.val ≤ m),
          ∫ t in (gapL j)..(gapR j), F t) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hf0 : Finset.univ.filter (fun s : Fin M₀ => s.val < 0) = ∅ := by
        ext s; simp
      have hg0 : Finset.univ.filter (fun j : Fin (M₀ + 1) => j.val ≤ 0) = {0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact Fin.ext (by change j.val = 0; omega)
        · rintro rfl; simp
      rw [hf0, hg0, Finset.sum_empty, Finset.sum_singleton, zero_add, hgap0]
      rfl
    | succ m ih =>
      intro hm1
      have hm : m ≤ M₀ := by omega
      let sm : Fin M₀ := ⟨m, by omega⟩
      let jm : Fin (M₀ + 1) := sm.castSucc
      let jn : Fin (M₀ + 1) := sm.succ
      have hsp1 : ∫ t in (0 : ℝ)..(b' sm), F t =
          (∫ t in (0 : ℝ)..(gapR jm), F t) + (∫ t in (a' sm)..(b' sm), F t) := by
        rw [hgapR_eq sm]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hF.intervalIntegrable 0 (a' sm)) (hF.intervalIntegrable (a' sm) (b' sm))).symm
      have hsp2 : ∫ t in (0 : ℝ)..(gapR jn), F t =
          (∫ t in (0 : ℝ)..(b' sm), F t) + (∫ t in (gapL jn)..(gapR jn), F t) := by
        rw [hgapL_eq sm]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hF.intervalIntegrable 0 (b' sm)) (hF.intervalIntegrable (b' sm) (gapR jn))).symm
      have hf_ins : Finset.univ.filter (fun s : Fin M₀ => s.val < m + 1) =
          insert sm (Finset.univ.filter (fun s : Fin M₀ => s.val < m)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, sm]
        omega
      have hf_not : sm ∉ Finset.univ.filter (fun s : Fin M₀ => s.val < m) := by
        simp [sm]
      have hg_ins : Finset.univ.filter (fun j : Fin (M₀ + 1) => j.val ≤ m + 1) =
          insert jn (Finset.univ.filter (fun j : Fin (M₀ + 1) => j.val ≤ m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jn, sm, Fin.val_succ]
        omega
      have hg_not : jn ∉ Finset.univ.filter (fun j : Fin (M₀ + 1) => j.val ≤ m) := by
        simp [jn, sm]
      rw [hf_ins, Finset.sum_insert hf_not, hg_ins, Finset.sum_insert hg_not]
      have hih := ih hm
      change ∫ t in (0 : ℝ)..(gapR jn), F t = _
      rw [hsp2, hsp1]
      change (∫ t in (0 : ℝ)..(gapR ⟨m, Nat.lt_succ_of_le hm⟩), F t) + _ + _ = _
      rw [hih]
      ring
  have hfull := hind M₀ le_rfl
  rw [hgap_end] at hfull
  have hf_all : Finset.univ.filter (fun s : Fin M₀ => s.val < M₀) = Finset.univ := by
    ext s; simp
  have hg_all : Finset.univ.filter (fun j : Fin (M₀ + 1) => j.val ≤ M₀) = Finset.univ := by
    ext j; simp; omega
  rw [hf_all, hg_all] at hfull
  have hgap_split : ∀ j : Fin (M₀ + 1),
      ∫ t in (gapL j)..(gapR j), F t =
        (∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ), F t) +
        ((∫ t in (gapL j)..(gapL j + 2 * τ), F t) +
          (∫ t in (gapR j - 2 * τ)..(gapR j), F t)) := by
    intro j
    have h1 : ∫ t in (gapL j)..(gapR j - 2 * τ), F t =
        (∫ t in (gapL j)..(gapL j + 2 * τ), F t) +
        (∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ), F t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
    have h2 : ∫ t in (gapL j)..(gapR j), F t =
        (∫ t in (gapL j)..(gapR j - 2 * τ), F t) +
        (∫ t in (gapR j - 2 * τ)..(gapR j), F t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
    rw [h2, h1]; ring
  rw [hfull, Finset.sum_congr rfl fun j _ => hgap_split j, Finset.sum_add_distrib]
  ring

/-- Sum of `blockAlpha` over any subset of active blocks containing `u` is at most `1 + ε₀`. -/
lemma sum_blockAlpha_active_le {δ ε₀ : ℝ} {H : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) (hH : 1 ≤ H)
    (u : ℝ) (S : Finset (Fin H))
    (hS : ∀ h ∈ S,
      2 * δ + (h.val : ℝ) * ((1 - 4 * δ) / (H : ℝ)) - (δ / 4) * ((1 - 4 * δ) / (H : ℝ)) ≤ u ∧
      u ≤ 2 * δ + ((h.val : ℝ) + 1) * ((1 - 4 * δ) / (H : ℝ)) + (δ / 4) * ((1 - 4 * δ) / (H : ℝ))) :
    ∑ h ∈ S, blockAlpha δ ε₀ H h u ≤ 1 + ε₀ := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set W := (1 - 4 * δ) / (H : ℝ)
  set Δ := (δ / 4) * W
  have hW : 0 < W := div_pos (by linarith) hH_pos
  have h2Δ : 2 * Δ < W := by dsimp only [Δ]; nlinarith
  have hclose : ∀ h₁ ∈ S, ∀ h₂ ∈ S, h₁.val ≤ h₂.val + 1 := by
    intro h₁ hh₁ h₂ hh₂
    by_contra hgt
    have hge : ((h₂.val : ℝ) + 2) ≤ (h₁.val : ℝ) := by exact_mod_cast (by omega : h₂.val + 2 ≤ h₁.val)
    have h1 := (hS h₁ hh₁).1
    have h2 := (hS h₂ hh₂).2
    have hmul : ((h₂.val : ℝ) + 2) * W ≤ (h₁.val : ℝ) * W :=
      mul_le_mul_of_nonneg_right hge hW.le
    dsimp only [W, Δ] at h1 h2 hmul h2Δ
    linarith
  by_cases hne : S.Nonempty
  · let h0 : Fin H := S.min' hne
    have hh0_mem : h0 ∈ S := Finset.min'_mem S hne
    have hh0_le : ∀ h ∈ S, h0.val ≤ h.val := fun h hh => Finset.min'_le S h hh
    by_cases hex2 : ∃ h1 ∈ S, h1 ≠ h0
    · obtain ⟨h1, hh1_mem, hh1_ne⟩ := hex2
      have hh1_val : h1.val = h0.val + 1 := by
        have hle1 := hclose h1 hh1_mem h0 hh0_mem
        have hle2 := hh0_le h1 hh1_mem
        have hne_val : h1.val ≠ h0.val := Fin.val_ne_of_ne hh1_ne
        omega
      have hSeq : S = {h0, h1} := by
        ext h
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hh
          have h1' := hh0_le h hh
          have h2' := hclose h hh h0 hh0_mem
          rcases (by omega : h.val = h0.val ∨ h.val = h0.val + 1) with heq | heq
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (Fin.ext (by omega))
        · rintro (rfl | rfl) <;> assumption
      rw [hSeq, Finset.sum_pair hh1_ne.symm]
      have hh0_lt : h0.val + 1 < H := by omega
      have hh1_eq : h1 = ⟨h0.val + 1, hh0_lt⟩ := Fin.ext hh1_val
      rw [hh1_eq]
      have hu1 : 2 * δ + ((h0.val : ℝ) + 1) * W - Δ ≤ u := by
        have h := (hS h1 hh1_mem).1
        rw [hh1_val] at h; push_cast at h; exact h
      have hu2 : u ≤ 2 * δ + ((h0.val : ℝ) + 1) * W + Δ := (hS h0 hh0_mem).2
      exact (blockAlpha_overlap_sum hδ0 hδ1 hH h0 hh0_lt hu1 hu2).le
    · push Not at hex2
      have hSeq : S = {h0} := by
        ext h
        simp only [Finset.mem_singleton]
        exact ⟨fun hh => hex2 h hh, fun heq => by rwa [heq]⟩
      rw [hSeq, Finset.sum_singleton]
      linarith [(blockAlpha_mem δ hε0 hε1 h0 u).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    linarith

/-- Interior stationary phase approximation on a single main interval `[a', b']`. -/
lemma main_interval_interior_approx
    {a' b' p sMid s_k N L κ σ_v w α_val amp γ M₃ z_y I₂ : ℝ} {c_i : ℂ}
    {g f α Φ A : ℝ → ℝ}
    (hN : 0 < N) (hL : 0 < L) (hw : 0 < w) (hw1 : w < 1)
    (hα_val0 : 0 < α_val) (hamp0 : 0 ≤ amp) (hM₃ : 0 ≤ M₃)
    (hκ : κ = 1 ∨ κ = -1) (hσv : σ_v = 1 ∨ σ_v = -1)
    (hc_polar : c_i = (‖c_i‖ : ℂ) * e γ)
    (hamp_eq : amp = ‖c_i‖ / Real.sqrt w)
    (hg : ∀ x, HasDerivAt g (κ * σ_v * w * (α x) ^ 2) x)
    (hgp : g sMid = p)
    (hfg : ∀ x, f (g x) = x)
    (hf_cd : ContDiff ℝ 4 f)
    (hf_deriv : ∀ t, HasDerivAt f ((κ * σ_v) / (w * (α (f t)) ^ 2)) t)
    (hα_bd : ∀ t, 0 < α t ∧ α t ≤ 1)
    (hα_at : α s_k = α_val)
    (haL : a' + L ≤ g s_k) (hbL : g s_k ≤ b' - L)
    (hp_in : p ∈ Icc a' b')
    (hA_eq : ∀ t ∈ Icc a' b', A t = amp)
    (hΦ_deriv : ∀ t ∈ uIcc a' b', HasDerivAt Φ (N * f t) t)
    (hM₃_bd : ∀ t ∈ Icc a' b', |iteratedDeriv 2 f t| ≤ M₃)
    (hI₂ : ∫ x in sMid..s_k, g x = p * (s_k - sMid) + (κ * σ_v * w) * I₂)
    (hphase_mod1 : ∃ q : ℤ,
      Φ p + (κ * σ_v) / 8 - N * s_k * p - N * (κ * σ_v * w) * I₂ = κ * (γ + z_y) + (q : ℝ)) :
    |(∫ t in a'..b', (A t : ℂ) * e (Φ t - N * s_k * t)).re -
        (α_val / Real.sqrt N) * (c_i * e z_y).re| ≤
      amp * (6 / (Real.pi * N * L) + (2 * Real.pi * M₃ / 3) * N * L ^ 4) := by
  have hab : a' ≤ b' := by linarith
  set σ : ℝ := κ * σ_v
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases hκ with rfl | rfl <;> rcases hσv with rfl | rfl <;> norm_num [σ]
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  -- Global antiderivative `φ` of `f` matching `Φ / N` on `[a', b']`.
  let φ : ℝ → ℝ := fun t => Φ p / N + ∫ u in p..t, f u
  have hφ_deriv : ∀ t, HasDerivAt φ (f t) t := fun t => by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hf_cd.continuous.intervalIntegrable p t)
      (hf_cd.continuous.stronglyMeasurableAtFilter _ _) hf_cd.continuous.continuousAt
    simpa [φ] using h1.const_add (Φ p / N)
  have hΦ_eq : ∀ t ∈ Icc a' b', Φ t = N * φ t := by
    intro t ht
    have hsub : uIcc p t ⊆ uIcc a' b' := by
      rw [uIcc_of_le hab]; exact uIcc_subset_Icc hp_in ht
    have hd : ∀ u ∈ uIcc p t, HasDerivAt (fun x => Φ x - N * φ x) 0 u := fun u hu => by
      have h1 := hΦ_deriv u (hsub hu)
      have h2 := (hφ_deriv u).const_mul N
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    have hp0 : φ p = Φ p / N := by simp [φ]
    rw [hp0, mul_div_cancel₀ _ hN.ne', sub_self, sub_zero] at hftc
    linarith
  -- Apply `stationary_phase_interior` on `[a', b']`.
  have hf'_cd : ContDiff ℝ 3 (deriv f) := by
    have h4 : ContDiff ℝ (((3 : ℕ) : WithTop ℕ∞) + 1) f := by
      convert hf_cd using 1; norm_cast
    exact (contDiff_succ_iff_deriv.mp h4).2.2
  have hf''_cd : ContDiff ℝ 2 (deriv (deriv f)) := by
    have h3 : ContDiff ℝ (((2 : ℕ) : WithTop ℕ∞) + 1) (deriv f) := by
      convert hf'_cd using 1; norm_cast
    exact (contDiff_succ_iff_deriv.mp h3).2.2
  have hf_eq_deriv : ∀ t, deriv f t = σ / (w * (α (f t)) ^ 2) := fun t => (hf_deriv t).deriv
  have hcurv : ∀ t ∈ Icc a' b', (1 : ℝ) ≤ σ * deriv f t := by
    intro t _
    rw [hf_eq_deriv t]
    have hαt1 : 0 < α (f t) := (hα_bd (f t)).1
    have hαt2 : α (f t) ≤ 1 := (hα_bd (f t)).2
    have hden_pos : 0 < w * (α (f t)) ^ 2 := by positivity
    have hden_le1 : w * (α (f t)) ^ 2 ≤ 1 := by
      have hsq : (α (f t)) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have heq : σ * (σ / (w * (α (f t)) ^ 2)) = 1 / (w * (α (f t)) ^ 2) := by
      rw [← mul_div_assoc, hσ2]
    rw [heq]
    exact (one_le_div hden_pos).mpr hden_le1
  have hbd3 : ∀ t ∈ Icc a' b', |deriv (deriv f) t| ≤ M₃ := by
    intro t ht
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hM₃_bd t ht
  have hsp := stationary_phase_interior (a := a') (b := b') (t_star := g s_k) (s := s_k)
    (N := N) (L := L) (σ := σ) (c_lo := 1) (M₃ := M₃)
    hN hL zero_lt_one hM₃ hσ haL hbL
    (fun t _ => hφ_deriv t)
    (fun t _ => (hf_cd.differentiable (by norm_num) t).hasDerivAt)
    (fun t _ => (hf'_cd.differentiable (by norm_num) t).hasDerivAt)
    hf''_cd.continuous.continuousOn
    (hfg s_k) hcurv hbd3
  -- Compute the main stationary phase term via `legendre_identity`.
  have hleg := legendre_identity (g := g) (g' := fun x => σ * w * (α x) ^ 2)
    (f := f) (φ := φ) (p := p) (sMid := sMid) (u := s_k)
    hg hfg hgp hφ_deriv
  have hφ_p : φ p = Φ p / N := by simp [φ]
  have hleg_val : N * φ (g s_k) - N * s_k * g s_k + σ / 8 =
      Φ p + σ / 8 - N * s_k * p - N * (σ * w) * I₂ := by
    have h1 : φ (g s_k) - s_k * g s_k = Φ p / N - s_k * p - (σ * w) * I₂ := by
      rw [hleg, hφ_p, hI₂]; ring
    have h2 : N * (φ (g s_k) - s_k * g s_k) = N * (Φ p / N - s_k * p - (σ * w) * I₂) :=
      congrArg (N * ·) h1
    rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ hN.ne'] at h2
    linarith
  obtain ⟨q, hq⟩ := hphase_mod1
  have hphase_e : e (σ / 8) * e (N * φ (g s_k) - N * s_k * g s_k) = e (κ * (γ + z_y)) := by
    rw [← OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add,
      show σ / 8 + (N * φ (g s_k) - N * s_k * g s_k) =
        N * φ (g s_k) - N * s_k * g s_k + σ / 8 by ring,
      hleg_val, hq, OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add, e_int, mul_one]
  have hcurv_star : |deriv f (g s_k)| = 1 / (w * α_val ^ 2) := by
    rw [hf_eq_deriv (g s_k), hfg s_k, hα_at, abs_div, abs_of_pos (by positivity : 0 < w * α_val ^ 2)]
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have hamp_fac : amp / Real.sqrt (N * |deriv f (g s_k)|) = (α_val / Real.sqrt N) * ‖c_i‖ := by
    rw [hcurv_star, hamp_eq]
    have hsq : Real.sqrt (N * (1 / (w * α_val ^ 2))) = Real.sqrt N / (Real.sqrt w * α_val) := by
      rw [mul_one_div, Real.sqrt_div hN.le, Real.sqrt_mul hw.le, Real.sqrt_sq hα_val0.le]
    rw [hsq]
    have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    have hsqw : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
    field_simp [hsqN, hsqw, hα_val0.ne']
  have hrew_int : ∫ t in a'..b', (A t : ℂ) * e (Φ t - N * s_k * t) =
      (amp : ℂ) * ∫ t in a'..b', e (N * φ t - N * s_k * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    rw [hA_eq t ht, hΦ_eq t ht]
  have hmain_eq : (amp : ℂ) * ((e (σ / 8) / (Real.sqrt (N * |deriv f (g s_k)|) : ℂ)) *
      e (N * φ (g s_k) - N * s_k * g s_k)) =
      ((α_val / Real.sqrt N : ℝ) : ℂ) * ((‖c_i‖ : ℂ) * e (κ * (γ + z_y))) := by
    have h1 : (amp : ℂ) * ((e (σ / 8) / (Real.sqrt (N * |deriv f (g s_k)|) : ℂ)) *
        e (N * φ (g s_k) - N * s_k * g s_k)) =
        ((amp / Real.sqrt (N * |deriv f (g s_k)|) : ℝ) : ℂ) *
          (e (σ / 8) * e (N * φ (g s_k) - N * s_k * g s_k)) := by
      push_cast; ring
    rw [h1, hamp_fac, hphase_e]; push_cast; ring
  have hre_eq : (((α_val / Real.sqrt N : ℝ) : ℂ) * ((‖c_i‖ : ℂ) * e (κ * (γ + z_y)))).re =
      (α_val / Real.sqrt N) * (c_i * e z_y).re := by
    rw [Complex.re_ofReal_mul]
    congr 1
    rcases hκ with rfl | rfl
    · rw [one_mul, OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add, ← mul_assoc,
        ← hc_polar]
    · rw [neg_one_mul, e_neg, ← Complex.conj_ofReal ‖c_i‖, ← map_mul, Complex.conj_re,
        OMA.R_Green84_green_84_variants_littlewood_R1.additiveChar_add, ← mul_assoc, ← hc_polar]
  have hnorm_diff : ‖(∫ t in a'..b', (A t : ℂ) * e (Φ t - N * s_k * t)) -
      ((α_val / Real.sqrt N : ℝ) : ℂ) * ((‖c_i‖ : ℂ) * e (κ * (γ + z_y)))‖ ≤
      amp * (6 / (Real.pi * N * L) + (2 * Real.pi * M₃ / 3) * N * L ^ 4) := by
    rw [hrew_int, ← hmain_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hamp0]
    have hsp' : ‖(∫ t in a'..b', e (N * φ t - N * s_k * t)) -
        (e (σ / 8) / (Real.sqrt (N * |deriv f (g s_k)|) : ℂ)) *
          e (N * φ (g s_k) - N * s_k * g s_k)‖ ≤
        6 / (Real.pi * N * L) + (2 * Real.pi * M₃ / 3) * N * L ^ 4 := by
      simpa [mul_one] using hsp
    exact mul_le_mul_of_nonneg_left hsp' hamp0
  rw [← hre_eq, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hnorm_diff

/-- Near-endpoint bound on a single main interval `[a', b']` when `s_k` is within `ρ_end` of
`uLo` or `uHi` and `α ≤ 2 * ε₀` on the end-zone of width `2 * ρ_end`. -/
lemma main_interval_endpoint_bound
    {a' b' uLo uHi s_k N ρ_end w ε₀ amp σ : ℝ} {g f α Φ A : ℝ → ℝ}
    (hN : 0 < N) (hρ : 0 < ρ_end) (hw : 0 < w) (hε0 : 0 < ε₀) (hamp0 : 0 ≤ amp)
    (hσ : σ = 1 ∨ σ = -1)
    (hu_gap : 2 * ρ_end < uHi - uLo)
    (hfg : ∀ x, f (g x) = x)
    (hf_cd : ContDiff ℝ 2 f)
    (hf_deriv : ∀ t, HasDerivAt f (σ / (w * (α (f t)) ^ 2)) t)
    (hα_pos : ∀ u, 0 < α u)
    (hend : (a' = g uLo ∧ b' = g uHi ∧ σ = 1) ∨ (a' = g uHi ∧ b' = g uLo ∧ σ = -1))
    (hab : a' ≤ b')
    (hf_range : ∀ t ∈ Icc a' b', f t ∈ Icc uLo uHi)
    (hA_eq : ∀ t ∈ Icc a' b', A t = amp)
    (hΦ_deriv : ∀ t ∈ uIcc a' b', HasDerivAt Φ (N * f t) t)
    (hnear : (|s_k - uLo| ≤ ρ_end ∧ ∀ u ∈ Icc uLo (uLo + 2 * ρ_end), α u ≤ 2 * ε₀) ∨
      (|s_k - uHi| ≤ ρ_end ∧ ∀ u ∈ Icc (uHi - 2 * ρ_end) uHi, α u ≤ 2 * ε₀)) :
    ‖∫ t in a'..b', (A t : ℂ) * e (Φ t - N * s_k * t)‖ ≤
      amp * (8 * Real.sqrt w * ε₀ / Real.sqrt N + 2 / (Real.pi * ρ_end * N)) := by
  have hrew : ∫ t in a'..b', (A t : ℂ) * e (Φ t - N * s_k * t) =
      (amp : ℂ) * ∫ t in a'..b', e (Φ t - N * s_k * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    rw [hA_eq t ht]
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hamp0]
  refine mul_le_mul_of_nonneg_left ?_ hamp0
  let ψ : ℝ → ℝ := fun t => Φ t - N * s_k * t
  let ψ' : ℝ → ℝ := fun t => N * f t - N * s_k
  let ψ'' : ℝ → ℝ := fun t => N * (σ / (w * (α (f t)) ^ 2))
  have hψ1 : ∀ t ∈ uIcc a' b', HasDerivAt ψ (ψ' t) t := fun t ht =>
    (hΦ_deriv t ht).fun_sub (by simpa using (hasDerivAt_id t).const_mul (N * s_k))
  have hψ2 : ∀ t, HasDerivAt ψ' (ψ'' t) t := fun t =>
    ((hf_deriv t).const_mul N).fun_sub (hasDerivAt_const t (N * s_k)) |>.congr_deriv (by ring)
  have hψ''c : Continuous ψ'' := by
    have heq : ψ'' = fun t => N * deriv f t := funext fun t => by
      dsimp only [ψ'']; rw [(hf_deriv t).deriv]
    rw [heq]
    exact continuous_const.mul (hf_cd.continuous_deriv (by norm_num))
  have hsign : (∀ t : ℝ, 0 ≤ ψ'' t) ∨ (∀ t : ℝ, ψ'' t ≤ 0) := by
    rcases hσ with rfl | rfl
    · left; intro t; dsimp only [ψ'']; have := hα_pos (f t); positivity
    · right; intro t; dsimp only [ψ'']
      have hpos : 0 < N * (1 / (w * (α (f t)) ^ 2)) := by have := hα_pos (f t); positivity
      have : N * (-1 / (w * (α (f t)) ^ 2)) = -(N * (1 / (w * (α (f t)) ^ 2))) := by ring
      linarith
  have hf_mono_inc : σ = 1 → Monotone f := fun h1 =>
    monotone_of_deriv_nonneg (hf_cd.differentiable (by norm_num)) fun t => by
      rw [(hf_deriv t).deriv, h1]; have := hα_pos (f t); positivity
  have hf_mono_dec : σ = -1 → Antitone f := fun h1 =>
    antitone_of_deriv_nonpos (hf_cd.differentiable (by norm_num)) fun t => by
      rw [(hf_deriv t).deriv, h1]
      have hpos : 0 < 1 / (w * (α (f t)) ^ 2) := by have := hα_pos (f t); positivity
      have : -1 / (w * (α (f t)) ^ 2) = -(1 / (w * (α (f t)) ^ 2)) := by ring
      linarith
  have he_int : ∀ x y, x ∈ Icc a' b' → y ∈ Icc a' b' →
      IntervalIntegrable (fun t => e (ψ t)) volume x y := by
    intro x y hx hy
    have hψc : ContinuousOn ψ (uIcc a' b') := fun t ht => (hψ1 t ht).continuousAt.continuousWithinAt
    refine (continuous_e.comp_continuousOn (hψc.mono ?_)).intervalIntegrable
    rw [uIcc_of_le hab]; exact uIcc_subset_Icc hx hy
  -- Helper: on any subinterval `[x, y] ⊆ [a', b']` where `α (f t) ≤ 2 * ε₀`, apply van der Corput.
  have hvdc : ∀ x y, a' ≤ x → x ≤ y → y ≤ b' → (∀ t ∈ Icc x y, α (f t) ≤ 2 * ε₀) →
      ‖∫ t in x..y, e (ψ t)‖ ≤ 8 * Real.sqrt w * ε₀ / Real.sqrt N := by
    intro x y hax hxy hyb hα_le
    set lam : ℝ := N / (4 * w * ε₀ ^ 2)
    have hlam : 0 < lam := by positivity
    have hsub : uIcc x y ⊆ uIcc a' b' := by
      rw [uIcc_of_le hxy, uIcc_of_le hab]; exact Icc_subset_Icc hax hyb
    have hbd2 : (∀ t ∈ Icc x y, lam ≤ ψ'' t) ∨ (∀ t ∈ Icc x y, ψ'' t ≤ -lam) := by
      have hmag : ∀ t ∈ Icc x y, lam ≤ N / (w * (α (f t)) ^ 2) := by
        intro t ht
        have h1 : 0 < α (f t) := hα_pos (f t)
        have h2 : α (f t) ≤ 2 * ε₀ := hα_le t ht
        have hsq : (α (f t)) ^ 2 ≤ (2 * ε₀) ^ 2 := by nlinarith
        have hden : w * (α (f t)) ^ 2 ≤ 4 * w * ε₀ ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_left hN.le (by positivity) hden
      rcases hσ with rfl | rfl
      · left; intro t ht; dsimp only [ψ'']; rw [mul_one_div]; exact hmag t ht
      · right; intro t ht; dsimp only [ψ'']
        have h1 : N * (-1 / (w * (α (f t)) ^ 2)) = -(N / (w * (α (f t)) ^ 2)) := by ring
        linarith [hmag t ht]
    have hres := van_der_corput_second hxy hlam
      (fun t ht => hψ1 t (hsub ht)) (fun t _ => hψ2 t) hψ''c.continuousOn hbd2
    have hsq_eq : 4 / Real.sqrt lam = 8 * Real.sqrt w * ε₀ / Real.sqrt N := by
      have hsq : Real.sqrt lam = Real.sqrt N / (2 * Real.sqrt w * ε₀) := by
        dsimp only [lam]
        rw [Real.sqrt_div hN.le, show 4 * w * ε₀ ^ 2 = (2 * Real.sqrt w * ε₀) ^ 2 by
          rw [mul_pow, mul_pow, Real.sq_sqrt hw.le]; ring,
          Real.sqrt_sq (by positivity)]
      rw [hsq]
      have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
      field_simp [hsqN]
      ring
    linarith
  -- Helper: on any subinterval `[x, y] ⊆ [a', b']` where `ρ_end ≤ |f t - s_k|`, apply 1st deriv bound.
  have h1st : ∀ x y, a' ≤ x → x ≤ y → y ≤ b' → (∀ t ∈ Icc x y, ρ_end ≤ |f t - s_k|) →
      ‖∫ t in x..y, e (ψ t)‖ ≤ 2 / (Real.pi * ρ_end * N) := by
    intro x y hax hxy hyb hdist
    have hsub : uIcc x y ⊆ uIcc a' b' := by
      rw [uIcc_of_le hxy, uIcc_of_le hab]; exact Icc_subset_Icc hax hyb
    have hres := norm_integral_e_le_of_deriv_ge hxy (by positivity : 0 < ρ_end * N)
      (fun t ht => hψ1 t (hsub ht)) (fun t _ => hψ2 t) hψ''c.continuousOn
      (hsign.imp (fun h t _ => h t) (fun h t _ => h t))
      (fun t ht => by
        dsimp only [ψ']
        rw [show N * f t - N * s_k = N * (f t - s_k) by ring, abs_mul, abs_of_pos hN]
        have := hdist t ht; nlinarith)
    simpa [mul_assoc] using hres
  -- Helper: if `u ∈ [uLo, uHi]` then `g u ∈ [a', b']`.
  have hg_mem : ∀ u ∈ Icc uLo uHi, g u ∈ Icc a' b' := by
    intro u hu
    rcases hend with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩
    · have hmono : Monotone f := hf_mono_inc h1
      have hg_mono : Monotone g := by
        intro x y hxy
        by_contra hlt; push Not at hlt
        have := hmono hlt.le; rw [hfg x, hfg y] at this
        have : g y = g x := by
          have : x = y := le_antisymm hxy this; rw [this]
        linarith
      exact ⟨hg_mono hu.1, hg_mono hu.2⟩
    · have hanti : Antitone f := hf_mono_dec h1
      have hg_anti : Antitone g := by
        intro x y hxy
        by_contra hlt; push Not at hlt
        have := hanti hlt.le; rw [hfg x, hfg y] at this
        have : g y = g x := by
          have : x = y := le_antisymm hxy this; rw [this]
        linarith
      exact ⟨hg_anti hu.2, hg_anti hu.1⟩
  -- Split `[a', b']` at `t_sp` in each of the 2 × 2 cases (`left/right` × `σ = ±1`).
  rcases hnear with ⟨hsk, hα_end⟩ | ⟨hsk, hα_end⟩
  · let t_sp := g (uLo + 2 * ρ_end)
    have ht_mem : t_sp ∈ Icc a' b' := hg_mem (uLo + 2 * ρ_end) ⟨by linarith, by linarith⟩
    have hsp : ∫ t in a'..b', e (ψ t) = (∫ t in a'..t_sp, e (ψ t)) + (∫ t in t_sp..b', e (ψ t)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (he_int a' t_sp ⟨le_rfl, hab⟩ ht_mem) (he_int t_sp b' ht_mem ⟨hab, le_rfl⟩)).symm
    rw [hsp]
    refine (norm_add_le _ _).trans ?_
    rcases hend with ⟨ha_eq, hb_eq, h1⟩ | ⟨ha_eq, hb_eq, h1⟩
    · have hmono := hf_mono_inc h1
      have hI1 := hvdc a' t_sp le_rfl ht_mem.1 ht_mem.2 fun t ht => by
        have hlo := (hf_range t ⟨ht.1, ht.2.trans ht_mem.2⟩).1
        have hhi : f t ≤ uLo + 2 * ρ_end := by simpa [t_sp, hfg] using hmono ht.2
        exact hα_end (f t) ⟨hlo, hhi⟩
      have hI2 := h1st t_sp b' ht_mem.1 ht_mem.2 le_rfl fun t ht => by
        have hge : uLo + 2 * ρ_end ≤ f t := by simpa [t_sp, hfg] using hmono ht.1
        have hsk_le : s_k ≤ uLo + ρ_end := by linarith [(abs_le.mp hsk).2]
        exact (by linarith : ρ_end ≤ f t - s_k).trans (le_abs_self _)
      linarith
    · have hanti := hf_mono_dec h1
      have hI1 := h1st a' t_sp le_rfl ht_mem.1 ht_mem.2 fun t ht => by
        have hge : uLo + 2 * ρ_end ≤ f t := by simpa [t_sp, hfg] using hanti ht.2
        have hsk_le : s_k ≤ uLo + ρ_end := by linarith [(abs_le.mp hsk).2]
        exact (by linarith : ρ_end ≤ f t - s_k).trans (le_abs_self _)
      have hI2 := hvdc t_sp b' ht_mem.1 ht_mem.2 le_rfl fun t ht => by
        have hlo := (hf_range t ⟨ht_mem.1.trans ht.1, ht.2⟩).1
        have hhi : f t ≤ uLo + 2 * ρ_end := by simpa [t_sp, hfg] using hanti ht.1
        exact hα_end (f t) ⟨hlo, hhi⟩
      linarith
  · let t_sp := g (uHi - 2 * ρ_end)
    have ht_mem : t_sp ∈ Icc a' b' := hg_mem (uHi - 2 * ρ_end) ⟨by linarith, by linarith⟩
    have hsp : ∫ t in a'..b', e (ψ t) = (∫ t in a'..t_sp, e (ψ t)) + (∫ t in t_sp..b', e (ψ t)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (he_int a' t_sp ⟨le_rfl, hab⟩ ht_mem) (he_int t_sp b' ht_mem ⟨hab, le_rfl⟩)).symm
    rw [hsp]
    refine (norm_add_le _ _).trans ?_
    rcases hend with ⟨ha_eq, hb_eq, h1⟩ | ⟨ha_eq, hb_eq, h1⟩
    · have hmono := hf_mono_inc h1
      have hI1 := h1st a' t_sp le_rfl ht_mem.1 ht_mem.2 fun t ht => by
        have hle : f t ≤ uHi - 2 * ρ_end := by simpa [t_sp, hfg] using hmono ht.2
        have hsk_ge : uHi - ρ_end ≤ s_k := by linarith [(abs_le.mp hsk).1]
        have hneg : ρ_end ≤ -(f t - s_k) := by linarith
        exact hneg.trans (neg_le_abs _)
      have hI2 := hvdc t_sp b' ht_mem.1 ht_mem.2 le_rfl fun t ht => by
        have hlo : uHi - 2 * ρ_end ≤ f t := by simpa [t_sp, hfg] using hmono ht.1
        have hhi := (hf_range t ⟨ht_mem.1.trans ht.1, ht.2⟩).2
        exact hα_end (f t) ⟨hlo, hhi⟩
      linarith
    · have hanti := hf_mono_dec h1
      have hI1 := hvdc a' t_sp le_rfl ht_mem.1 ht_mem.2 fun t ht => by
        have hlo : uHi - 2 * ρ_end ≤ f t := by simpa [t_sp, hfg] using hanti ht.2
        have hhi := (hf_range t ⟨ht.1, ht.2.trans ht_mem.2⟩).2
        exact hα_end (f t) ⟨hlo, hhi⟩
      have hI2 := h1st t_sp b' ht_mem.1 ht_mem.2 le_rfl fun t ht => by
        have hle : f t ≤ uHi - 2 * ρ_end := by simpa [t_sp, hfg] using hanti ht.1
        have hsk_ge : uHi - ρ_end ≤ s_k := by linarith [(abs_le.mp hsk).1]
        have hneg : ρ_end ≤ -(f t - s_k) := by linarith
        exact hneg.trans (neg_le_abs _)
      linarith

/-- Far-block bound on a single main interval `[a', b']` when `s_k` is at distance `≥ ρ_end` from `[uLo, uHi]`. -/
lemma main_interval_far_bound
    {a' b' uLo uHi s_k N ρ_end w amp σ : ℝ} {f α Φ A : ℝ → ℝ}
    (hN : 0 < N) (hρ : 0 < ρ_end) (hw : 0 < w) (hamp0 : 0 ≤ amp)
    (hσ : σ = 1 ∨ σ = -1) (hab : a' ≤ b')
    (hf_cd : ContDiff ℝ 2 f)
    (hf_deriv : ∀ t, HasDerivAt f (σ / (w * (α (f t)) ^ 2)) t)
    (hα_pos : ∀ u, 0 < α u)
    (hf_range : ∀ t ∈ Icc a' b', f t ∈ Icc uLo uHi)
    (hA_eq : ∀ t ∈ Icc a' b', A t = amp)
    (hΦ_deriv : ∀ t ∈ uIcc a' b', HasDerivAt Φ (N * f t) t)
    (hfar : s_k ≤ uLo - ρ_end ∨ uHi + ρ_end ≤ s_k) :
    ‖∫ t in a'..b', (A t : ℂ) * e (Φ t - N * s_k * t)‖ ≤
      amp * (2 / (Real.pi * ρ_end * N)) := by
  have hrew : ∫ t in a'..b', (A t : ℂ) * e (Φ t - N * s_k * t) =
      (amp : ℂ) * ∫ t in a'..b', e (Φ t - N * s_k * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    rw [hA_eq t ht]
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hamp0]
  refine mul_le_mul_of_nonneg_left ?_ hamp0
  let ψ : ℝ → ℝ := fun t => Φ t - N * s_k * t
  let ψ' : ℝ → ℝ := fun t => N * f t - N * s_k
  let ψ'' : ℝ → ℝ := fun t => N * (σ / (w * (α (f t)) ^ 2))
  have hψ1 : ∀ t ∈ uIcc a' b', HasDerivAt ψ (ψ' t) t := fun t ht =>
    (hΦ_deriv t ht).fun_sub (by simpa using (hasDerivAt_id t).const_mul (N * s_k))
  have hψ2 : ∀ t, HasDerivAt ψ' (ψ'' t) t := fun t =>
    ((hf_deriv t).const_mul N).fun_sub (hasDerivAt_const t (N * s_k)) |>.congr_deriv (by ring)
  have hψ''c : Continuous ψ'' := by
    have heq : ψ'' = fun t => N * deriv f t := funext fun t => by
      dsimp only [ψ'']; rw [(hf_deriv t).deriv]
    rw [heq]
    exact continuous_const.mul (hf_cd.continuous_deriv (by norm_num))
  have hsign : (∀ t ∈ Icc a' b', 0 ≤ ψ'' t) ∨ (∀ t ∈ Icc a' b', ψ'' t ≤ 0) := by
    rcases hσ with rfl | rfl
    · left; intro t _; dsimp only [ψ'']; have := hα_pos (f t); positivity
    · right; intro t _; dsimp only [ψ'']
      have hpos : 0 < N * (1 / (w * (α (f t)) ^ 2)) := by have := hα_pos (f t); positivity
      have : N * (-1 / (w * (α (f t)) ^ 2)) = -(N * (1 / (w * (α (f t)) ^ 2))) := by ring
      linarith
  have hbd : ∀ t ∈ Icc a' b', ρ_end * N ≤ |ψ' t| := by
    intro t ht
    have hft := hf_range t ht
    dsimp only [ψ']
    rw [show N * f t - N * s_k = N * (f t - s_k) by ring, abs_mul, abs_of_pos hN]
    have hdist : ρ_end ≤ |f t - s_k| := by
      rcases hfar with hlo | hhi
      · exact (by linarith [hft.1] : ρ_end ≤ f t - s_k).trans (le_abs_self _)
      · exact (by linarith [hft.2] : ρ_end ≤ -(f t - s_k)).trans (neg_le_abs _)
    nlinarith
  have hres := norm_integral_e_le_of_deriv_ge hab (by positivity : 0 < ρ_end * N)
    hψ1 (fun t _ => hψ2 t) hψ''c.continuousOn hsign hbd
  rw [show Real.pi * (ρ_end * N) = Real.pi * ρ_end * N by ring] at hres
  exact hres

/-- Total bound over all `M₀ + 1` gap cores `[gapL j + 2τ, gapR j - 2τ]` (at most 2 close gaps
bounded by van der Corput, remaining far gaps bounded by 1st-derivative IBP). -/
lemma gap_core_bounds {M₀ : ℕ}
    {gapL gapR uL uR : Fin (M₀ + 1) → ℝ}
    {τ C₁ δ N c_gap s_k : ℝ}
    {A Φ Φ' Φ'' : ℝ → ℝ}
    (hδ0 : 0 < δ) (hC₁ : 0 ≤ C₁) (hC₁δ : C₁ * δ ≤ 1 / 3)
    (hN : 0 < N) (hc_gap : 0 < c_gap)
    (hgap_core : ∀ j, gapL j + 2 * τ ≤ gapR j - 2 * τ)
    (hu_len : ∀ j : Fin (M₀ + 1), 4 * c_gap ≤ uR j - uL j)
    (hu_adj : ∀ s : Fin M₀, uR s.castSucc = uL s.succ)
    (hA_cd : ContDiff ℝ 1 A)
    (hA_tv : ∀ j, |A (gapR j - 2 * τ)| +
      ∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ), |deriv A t| ≤ 1 + 3 * C₁ * δ)
    (hΦ1 : ∀ t, HasDerivAt Φ (Φ' t) t)
    (hΦ2 : ∀ t, HasDerivAt Φ' (Φ'' t) t)
    (hΦ2c : Continuous Φ'')
    (hΦ_curv : ∀ j, ∀ t ∈ Icc (gapL j + 2 * τ) (gapR j - 2 * τ),
      N / (2 * (C₁ + 5) * δ) ≤ Φ'' t)
    (hΦ_range : ∀ j, ∀ t ∈ Icc (gapL j + 2 * τ) (gapR j - 2 * τ),
      N * uL j - (c_gap / 2) * N ≤ Φ' t ∧ Φ' t ≤ N * uR j + (c_gap / 2) * N) :
    ‖∑ j : Fin (M₀ + 1), ∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ),
        (A t : ℂ) * e (Φ t - N * s_k * t)‖ ≤
      24 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N +
        ((M₀ + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * N)) := by
  have hu_mono : ∀ j₁ j₂ : Fin (M₀ + 1), j₁.val ≤ j₂.val → uL j₁ ≤ uL j₂ := by
    have hstep : ∀ k : ℕ, ∀ hk : k + 1 < M₀ + 1,
        uL ⟨k, by omega⟩ ≤ uL ⟨k + 1, hk⟩ := by
      intro k hk
      let s : Fin M₀ := ⟨k, by omega⟩
      have h1 : uL s.castSucc ≤ uR s.castSucc := by linarith [hu_len s.castSucc]
      rw [hu_adj s] at h1; exact h1
    intro j₁ j₂ hle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    induction d generalizing j₂ with
    | zero =>
      have : j₁ = j₂ := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      have hj_prev : j₁.val + d < M₀ + 1 := by omega
      let j_prev : Fin (M₀ + 1) := ⟨j₁.val + d, hj_prev⟩
      have h1 : uL j₁ ≤ uL j_prev := ih j_prev (by simp [j_prev]) rfl
      have h2 : uL j_prev ≤ uL j₂ := by
        have heq : j₂ = ⟨j₁.val + d + 1, by omega⟩ := Fin.ext (by omega)
        rw [heq]; exact hstep (j₁.val + d) (by omega)
      exact h1.trans h2
  let S_close : Finset (Fin (M₀ + 1)) :=
    Finset.univ.filter (fun j => uL j - c_gap < s_k ∧ s_k < uR j + c_gap)
  have hclose_adj : ∀ j₁ ∈ S_close, ∀ j₂ ∈ S_close, j₁.val ≤ j₂.val + 1 := by
    intro j₁ hj₁ j₂ hj₂
    by_contra hgt
    have hj_mid_lt : j₂.val + 1 < M₀ + 1 := by omega
    let s₂ : Fin M₀ := ⟨j₂.val, by omega⟩
    let j_mid : Fin (M₀ + 1) := s₂.succ
    have h1 : uR j₂ = uL j_mid := by
      have : j₂ = s₂.castSucc := Fin.ext rfl
      rw [this]; exact hu_adj s₂
    have h2 : uL j_mid + 4 * c_gap ≤ uR j_mid := by linarith [hu_len j_mid]
    let s_mid : Fin M₀ := ⟨j₂.val + 1, by omega⟩
    have h3 : uR j_mid = uL s_mid.succ := by
      have : j_mid = s_mid.castSucc := Fin.ext rfl
      rw [this]; exact hu_adj s_mid
    have h4 : uL s_mid.succ ≤ uL j₁ := hu_mono s_mid.succ j₁ (by simp [s_mid]; omega)
    have hm1 := (Finset.mem_filter.mp hj₁).2
    have hm2 := (Finset.mem_filter.mp hj₂).2
    linarith
  have hS_card : S_close.card ≤ 2 := by
    by_cases hne : S_close.Nonempty
    · let j0 := S_close.min' hne
      have hj0_mem : j0 ∈ S_close := Finset.min'_mem S_close hne
      by_cases hex : ∃ j1 ∈ S_close, j1 ≠ j0
      · obtain ⟨j1, hj1_mem, hj1_ne⟩ := hex
        have hsub : S_close ⊆ {j0, j1} := by
          intro j hj
          have h1 : j0.val ≤ j.val := Finset.min'_le S_close j hj
          have h2 : j.val ≤ j0.val + 1 := hclose_adj j hj j0 hj0_mem
          have h3 : j0.val ≤ j1.val := Finset.min'_le S_close j1 hj1_mem
          have h4 : j1.val ≤ j0.val + 1 := hclose_adj j1 hj1_mem j0 hj0_mem
          have hj1v : j1.val = j0.val + 1 := by
            have := Fin.val_ne_of_ne hj1_ne; omega
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases (by omega : j.val = j0.val ∨ j.val = j0.val + 1) with heq | heq
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (Fin.ext (by omega))
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · push Not at hex
        have hsub : S_close ⊆ {j0} := fun j hj => Finset.mem_singleton.mpr (hex j hj)
        exact (Finset.card_le_card hsub).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  let ψ : ℝ → ℝ := fun t => Φ t - N * s_k * t
  let ψ' : ℝ → ℝ := fun t => Φ' t - N * s_k
  have hψ1 : ∀ t, HasDerivAt ψ (ψ' t) t := fun t =>
    (hΦ1 t).fun_sub (by simpa using (hasDerivAt_id t).const_mul (N * s_k))
  have hψ2 : ∀ t, HasDerivAt ψ' (Φ'' t) t := fun t =>
    (hΦ2 t).fun_sub (hasDerivAt_const t (N * s_k)) |>.congr_deriv (by ring)
  have hψc : Continuous (fun t => e (ψ t)) :=
    continuous_e.comp (continuous_iff_continuousAt.mpr fun t => (hψ1 t).continuousAt)
  have hA_tv2 : ∀ j, |A (gapR j - 2 * τ)| +
      ∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ), |deriv A t| ≤ 2 := fun j => by
    linarith [hA_tv j]
  have hterm_bd : ∀ j : Fin (M₀ + 1),
      ‖∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ), (A t : ℂ) * e (ψ t)‖ ≤
        (if j ∈ S_close then 12 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N else 0) +
          8 / (Real.pi * c_gap * N) := by
    intro j
    set a := gapL j + 2 * τ
    set b := gapR j - 2 * τ
    have hab : a ≤ b := hgap_core j
    by_cases hcl : j ∈ S_close
    · rw [if_pos hcl]
      set lam : ℝ := N / (2 * (C₁ + 5) * δ)
      have hlam : 0 < lam := by positivity
      have hprim : ∀ x ∈ Icc a b, ‖∫ t in a..x, e (ψ t)‖ ≤ 6 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N := by
        intro x hx
        have hv := van_der_corput_second hx.1 hlam (fun t _ => hψ1 t) (fun t _ => hψ2 t)
          hΦ2c.continuousOn (Or.inl fun t ht => hΦ_curv j t ⟨ht.1, ht.2.trans hx.2⟩)
        have h4le : 4 / Real.sqrt lam ≤ 6 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N := by
          have hsq : Real.sqrt lam = Real.sqrt N / Real.sqrt (2 * (C₁ + 5) * δ) := by
            dsimp only [lam]; rw [Real.sqrt_div hN.le]
          rw [hsq, div_div_eq_mul_div,
            show 2 * (C₁ + 5) * δ = 2 * ((C₁ + 5) * δ) by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have h42 : 4 * Real.sqrt 2 ≤ 6 := by
            have h1 : (4 * Real.sqrt 2) ^ 2 ≤ 6 ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
            nlinarith [Real.sqrt_nonneg 2]
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg N)
          calc 4 * (Real.sqrt 2 * Real.sqrt ((C₁ + 5) * δ))
              = (4 * Real.sqrt 2) * Real.sqrt ((C₁ + 5) * δ) := by ring
            _ ≤ 6 * Real.sqrt ((C₁ + 5) * δ) :=
                mul_le_mul_of_nonneg_right h42 (Real.sqrt_nonneg _)
        exact hv.trans h4le
      have hmul := norm_integral_mul_le_of_primitive hab (by positivity)
        (fun t _ => (hA_cd.differentiable (by norm_num) t).hasDerivAt)
        (hA_cd.continuous_deriv (by norm_num)).continuousOn hψc hprim
      have h1 : (|A b| + ∫ t in a..b, |deriv A t|) * (6 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N) ≤
          2 * (6 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N) :=
        mul_le_mul_of_nonneg_right (hA_tv2 j) (by positivity)
      have h2 : (0 : ℝ) ≤ 8 / (Real.pi * c_gap * N) := by positivity
      have hring : 2 * (6 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N) =
          12 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N := by ring
      linarith
    · rw [if_neg hcl, zero_add]
      have hfar : s_k ≤ uL j - c_gap ∨ uR j + c_gap ≤ s_k := by
        have hnot : ¬ (uL j - c_gap < s_k ∧ s_k < uR j + c_gap) := fun h =>
          hcl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        by_cases h1 : uL j - c_gap < s_k
        · exact Or.inr (not_lt.mp fun h2 => hnot ⟨h1, h2⟩)
        · exact Or.inl (not_lt.mp h1)
      have hprim : ∀ x ∈ Icc a b, ‖∫ t in a..x, e (ψ t)‖ ≤ 4 / (Real.pi * c_gap * N) := by
        intro x hx
        have h1st := norm_integral_e_le_of_deriv_ge hx.1 (by positivity : 0 < (c_gap / 2) * N)
          (fun t _ => hψ1 t) (fun t _ => hψ2 t) hΦ2c.continuousOn
          (Or.inl fun t ht => by
            have := hΦ_curv j t ⟨ht.1, ht.2.trans hx.2⟩
            have : (0 : ℝ) < N / (2 * (C₁ + 5) * δ) := by positivity
            linarith)
          (fun t ht => by
            have hr := hΦ_range j t ⟨ht.1, ht.2.trans hx.2⟩
            dsimp only [ψ']
            rcases hfar with hlo | hhi
            · exact (by nlinarith : (c_gap / 2) * N ≤ Φ' t - N * s_k).trans (le_abs_self _)
            · exact (by nlinarith : (c_gap / 2) * N ≤ -(Φ' t - N * s_k)).trans (neg_le_abs _))
        have heq : 2 / (Real.pi * ((c_gap / 2) * N)) = 4 / (Real.pi * c_gap * N) := by
          field_simp [Real.pi_ne_zero, hc_gap.ne', hN.ne']; ring
        linarith
      have hmul := norm_integral_mul_le_of_primitive hab (by positivity)
        (fun t _ => (hA_cd.differentiable (by norm_num) t).hasDerivAt)
        (hA_cd.continuous_deriv (by norm_num)).continuousOn hψc hprim
      have h1 : (|A b| + ∫ t in a..b, |deriv A t|) * (4 / (Real.pi * c_gap * N)) ≤
          2 * (4 / (Real.pi * c_gap * N)) :=
        mul_le_mul_of_nonneg_right (hA_tv2 j) (by positivity)
      have hring : 2 * (4 / (Real.pi * c_gap * N)) = 8 / (Real.pi * c_gap * N) := by ring
      linarith
  calc ‖∑ j : Fin (M₀ + 1), ∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ),
          (A t : ℂ) * e (ψ t)‖
      ≤ ∑ j : Fin (M₀ + 1), ‖∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ), (A t : ℂ) * e (ψ t)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin (M₀ + 1),
          ((if j ∈ S_close then 12 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N else 0) +
            8 / (Real.pi * c_gap * N)) := Finset.sum_le_sum fun j _ => hterm_bd j
    _ = (∑ j : Fin (M₀ + 1),
          if j ∈ S_close then 12 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N else 0) +
        (∑ _j : Fin (M₀ + 1), 8 / (Real.pi * c_gap * N)) := Finset.sum_add_distrib
    _ = (S_close.card : ℝ) * (12 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N) +
        ((M₀ + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * N)) := by
        simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2 * (12 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N) +
        ((M₀ + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * N)) := by
        have hc2 : (S_close.card : ℝ) ≤ 2 := by exact_mod_cast hS_card
        nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (Real.sqrt_nonneg ((C₁ + 5) * δ)))
          (Real.sqrt_nonneg N)]
    _ = 24 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt N +
        ((M₀ + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * N)) := by ring

/- ### Section 5B.5: Half-interval telescoping blend assembly -/

/-- Local characterization of `teleBlend`: off all closed windows `[c k, c k + τ]`, it agrees on a
neighborhood of `t` with a single piece `h m`; inside a window `[c k₀, c k₀ + τ]`, it agrees on a
neighborhood of `t` with the single `chi`-blend between `h k₀.castSucc` and `h k₀.succ`. -/
lemma teleBlend_local_deriv_bounds {P : ℕ} {h : Fin (P + 1) → ℝ → ℝ} {c : Fin P → ℝ}
    {τ t C_h C_chi : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hCh : 0 ≤ C_h) (hCchi : 1 ≤ C_chi)
    (hsep : ∀ k₁ k₂ : Fin P, k₁.val < k₂.val → c k₁ + τ < c k₂)
    (hh_cd : ∀ i : Fin (P + 1), ContDiff ℝ 4 (h i))
    (hchi_bd : ∀ u : ℝ, ∀ j ≤ 4, |iteratedDeriv j chi u| ≤ C_chi)
    (hh_bd : ∀ i : Fin (P + 1), ∀ j ≤ 4, |iteratedDeriv j (h i) t| ≤ C_h) :
    ((∀ k : Fin P, t ∉ Icc (c k) (c k + τ)) →
      ∀ j ≤ 4, |iteratedDeriv j (teleBlend P h c τ) t| ≤ C_h) ∧
    (∀ j ≤ 4, |iteratedDeriv j (teleBlend P h c τ) t| ≤ 64 * C_chi * C_h * τ⁻¹ ^ j) := by
  have h1le : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have hoff_lemma : (∀ k : Fin P, t ∉ Icc (c k) (c k + τ)) →
      ∀ j ≤ 4, |iteratedDeriv j (teleBlend P h c τ) t| ≤ C_h := by
    intro hoff j hj
    let S : Finset (Fin P) := Finset.univ.filter (fun k => c k + τ < t)
    have hS_down : ∀ k₁ k₂ : Fin P, k₁.val < k₂.val → k₂ ∈ S → k₁ ∈ S := by
      intro k₁ k₂ hlt hk₂
      have h2 := (Finset.mem_filter.mp hk₂).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, by linarith [hsep k₁ k₂ hlt]⟩
    have hm_le : S.card ≤ P := by
      simpa using Finset.card_le_univ S
    let m : Fin (P + 1) := ⟨S.card, Nat.lt_succ_of_le hm_le⟩
    have hS_iff : ∀ k : Fin P, k ∈ S ↔ k.val < m.val := by
      intro k
      constructor
      · intro hk
        have hsub : Finset.univ.filter (fun i : Fin P => i.val ≤ k.val) ⊆ S := by
          intro i hi
          have hle : i.val ≤ k.val := (Finset.mem_filter.mp hi).2
          rcases eq_or_lt_of_le hle with heq | hlt
          · have : i = k := Fin.ext heq; rwa [this]
          · exact hS_down i k hlt hk
        have hcard : (Finset.univ.filter (fun i : Fin P => i.val ≤ k.val)).card = k.val + 1 := by
          have heq : Finset.univ.filter (fun i : Fin P => i.val ≤ k.val) = Finset.Iic k := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
          rw [heq, Fin.card_Iic]
        have hle := Finset.card_le_card hsub
        rw [hcard] at hle; dsimp only [m]; omega
      · intro hlt
        by_contra hk
        have hsub : S ⊆ Finset.univ.filter (fun i : Fin P => i.val < k.val) := by
          intro i hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          by_contra hge
          have hle : k.val ≤ i.val := not_lt.mp hge
          rcases eq_or_lt_of_le hle with heq | hlt'
          · have : k = i := Fin.ext heq; exact hk (this ▸ hi)
          · exact hk (hS_down k i hlt' hi)
        have hcard : (Finset.univ.filter (fun i : Fin P => i.val < k.val)).card = k.val := by
          have heq : Finset.univ.filter (fun i : Fin P => i.val < k.val) = Finset.Iio k := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
          rw [heq, Fin.card_Iio]
        have hle := Finset.card_le_card hsub
        rw [hcard] at hle; dsimp only [m] at hlt; omega
    have hlo_t : ∀ k : Fin P, k.val < m.val → c k + τ < t := fun k hk =>
      (Finset.mem_filter.mp ((hS_iff k).mpr hk)).2
    have hhi_t : ∀ k : Fin P, m.val ≤ k.val → t < c k := by
      intro k hk
      have hnotS : k ∉ S := fun h => by have := (hS_iff k).mp h; omega
      have hle : t ≤ c k + τ := not_lt.mp fun hgt => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩)
      by_contra hge
      exact hoff k ⟨not_lt.mp hge, hle⟩
    have hev : teleBlend P h c τ =ᶠ[𝓝 t] h m := by
      have h1 : ∀ k : Fin P, ∀ᶠ s in 𝓝 t, (k.val < m.val → c k + τ ≤ s) ∧ (m.val ≤ k.val → s ≤ c k) := by
        intro k
        by_cases hlt : k.val < m.val
        · filter_upwards [Ioi_mem_nhds (hlo_t k hlt)] with s hs
          exact ⟨fun _ => (Set.mem_Ioi.mp hs).le, fun hge => by omega⟩
        · have hge : m.val ≤ k.val := not_lt.mp hlt
          filter_upwards [Iio_mem_nhds (hhi_t k hge)] with s hs
          exact ⟨fun hlt' => by omega, fun _ => (Set.mem_Iio.mp hs).le⟩
      have hall := Filter.eventually_all.mpr h1
      filter_upwards [hall] with s hs
      exact teleBlend_eq_of_split hτ0 m.val (Nat.le_of_lt_succ m.isLt)
        (fun k hk => (hs k).1 hk) (fun k hk => (hs k).2 hk)
    rw [hev.iteratedDeriv_eq j]
    exact hh_bd m j hj
  refine ⟨hoff_lemma, fun j hj => ?_⟩
  by_cases hoff : ∀ k : Fin P, t ∉ Icc (c k) (c k + τ)
  · have h1 := hoff_lemma hoff j hj
    have hpow : 1 ≤ τ⁻¹ ^ j := one_le_pow₀ h1le
    calc |iteratedDeriv j (teleBlend P h c τ) t| ≤ C_h := h1
      _ = 1 * 1 * C_h * 1 := by ring
      _ ≤ 64 * C_chi * C_h * τ⁻¹ ^ j := by
          have h12 : 1 * 1 ≤ 64 * C_chi := by linarith
          have h13 : (1 * 1) * C_h ≤ (64 * C_chi) * C_h := mul_le_mul_of_nonneg_right h12 hCh
          exact mul_le_mul h13 hpow zero_le_one (by positivity)
  · push Not at hoff
    obtain ⟨k₀, hk₀⟩ := hoff
    have hev : teleBlend P h c τ =ᶠ[𝓝 t] fun s =>
        (1 - chi ((s - c k₀) / τ)) * h k₀.castSucc s +
        chi ((s - c k₀) / τ) * h k₀.succ s := by
      have h1 : ∀ k : Fin P, ∀ᶠ s in 𝓝 t,
          (k.val < k₀.val → c k + τ ≤ s) ∧ (k₀.val < k.val → s ≤ c k) := by
        intro k
        by_cases hlt : k.val < k₀.val
        · have hlt_t : c k + τ < t := lt_of_lt_of_le (hsep k k₀ hlt) hk₀.1
          filter_upwards [Ioi_mem_nhds hlt_t] with s hs
          exact ⟨fun _ => (Set.mem_Ioi.mp hs).le, fun hgt => by omega⟩
        · by_cases hgt : k₀.val < k.val
          · have hgt_t : t < c k := lt_of_le_of_lt hk₀.2 (hsep k₀ k hgt)
            filter_upwards [Iio_mem_nhds hgt_t] with s hs
            exact ⟨fun hlt' => by omega, fun _ => (Set.mem_Iio.mp hs).le⟩
          · exact Filter.Eventually.of_forall fun _ => ⟨fun h => absurd h hlt, fun h => absurd h hgt⟩
      have hall := Filter.eventually_all.mpr h1
      filter_upwards [hall] with s hs
      exact teleBlend_eq_on_window hτ0 k₀ (fun k hk => (hs k).1 hk) (fun k hk => (hs k).2 hk)
    rw [hev.iteratedDeriv_eq j]
    exact iteratedDeriv_chi_blend_bound hτ0 hτ1 hCh hCchi
      (hh_cd k₀.castSucc) (hh_cd k₀.succ) hchi_bd (hh_bd k₀.castSucc) (hh_bd k₀.succ) j hj

/-- Constructs the `C^4` half-interval frequency profile `F₀_half` joining `[0, τ]`, all `M₀ + 1`
gap affine chirps `qGap j`, all `M₀` main-interval profiles `f s`, and `[1/2 - τ, 1/2]`. -/
lemma teleBlend_half_props {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    (a' b' : Fin M₀ → ℝ) (gapL gapR uL uR : Fin (M₀ + 1) → ℝ)
    (f : Fin M₀ → ℝ → ℝ) (qGap : Fin (M₀ + 1) → ℝ → ℝ)
    (δ τ C_piece C_chi : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hC_piece : 1 ≤ C_piece) (hC_chi : 1 ≤ C_chi)
    (hgap0 : gapL 0 = 0) (hgap_end : gapR ⟨M₀, Nat.lt_succ_self M₀⟩ = 1 / 2)
    (hgapR_eq : ∀ s : Fin M₀, gapR s.castSucc = a' s)
    (hgapL_eq : ∀ s : Fin M₀, gapL s.succ = b' s)
    (hab' : ∀ s : Fin M₀, a' s < b' s)
    (hτ_gap : ∀ j : Fin (M₀ + 1), 6 * τ < gapR j - gapL j)
    (hchi_bd : ∀ u : ℝ, ∀ j ≤ 4, |iteratedDeriv j chi u| ≤ C_chi)
    (hf_cd : ∀ s, ContDiff ℝ 4 (f s))
    (hq_cd : ∀ j, ContDiff ℝ 4 (qGap j))
    (hf_bd : ∀ s, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ j ≤ 4, |iteratedDeriv j (f s) t| ≤ C_piece)
    (hq_bd : ∀ j, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ k ≤ 4, |iteratedDeriv k (qGap j) t| ≤ C_piece)
    (hu_bd : |uL 0| ≤ C_piece ∧ |uR ⟨M₀, Nat.lt_succ_self M₀⟩| ≤ C_piece)
    (hu0_range : δ ≤ uL 0 ∧ uL 0 ≤ 1 - δ)
    (huend_range : δ ≤ uR ⟨M₀, Nat.lt_succ_self M₀⟩ ∧ uR ⟨M₀, Nat.lt_succ_self M₀⟩ ≤ 1 - δ)
    (hq_range : ∀ j, ∀ t ∈ Icc (gapL j) (gapR j), δ ≤ qGap j t ∧ qGap j t ≤ 1 - δ)
    (hf_range : ∀ s, ∀ t ∈ Icc (a' s - τ) (b' s + τ), δ ≤ f s t ∧ f s t ≤ 1 - δ) :
    ∃ (F₀_half : ℝ → ℝ) (c_win : Fin (2 * M₀ + 2) → ℝ),
      ContDiff ℝ 4 F₀_half ∧
      (∀ t ∈ Icc (0 : ℝ) τ, F₀_half t = uL 0) ∧
      (∀ t ∈ Icc (1 / 2 - τ) (1 / 2), F₀_half t = uR ⟨M₀, Nat.lt_succ_self M₀⟩) ∧
      (∀ s : Fin M₀, ∀ t ∈ Icc (a' s) (b' s), F₀_half t = f s t) ∧
      (∀ j : Fin (M₀ + 1), ∀ t ∈ Icc (gapL j + 2 * τ) (gapR j - 2 * τ), F₀_half t = qGap j t) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), δ ≤ F₀_half t ∧ F₀_half t ≤ 1 - δ) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), (∀ p : Fin (2 * M₀ + 2), t ∉ Icc (c_win p) (c_win p + τ)) →
        ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j F₀_half t| ≤ C_piece) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2),
        ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j F₀_half t| ≤ 64 * C_chi * C_piece * τ⁻¹ ^ j) := by
  let P : ℕ := 2 * M₀ + 2
  let c_win : Fin P → ℝ := fun p =>
    if hp0 : p.val = 0 then τ
    else if hpl : p.val = 2 * M₀ + 1 then 1 / 2 - 2 * τ
    else if hp1 : p.val % 2 = 1 then a' ⟨(p.val - 1) / 2, by dsimp only [P] at p; omega⟩ - τ
    else b' ⟨(p.val - 2) / 2, by dsimp only [P] at p; omega⟩
  let h_piece : Fin (P + 1) → ℝ → ℝ := fun i =>
    if hi0 : i.val = 0 then fun _ => uL 0
    else if hil : i.val = 2 * M₀ + 2 then fun _ => uR ⟨M₀, Nat.lt_succ_self M₀⟩
    else if hi1 : i.val % 2 = 1 then qGap ⟨(i.val - 1) / 2, by dsimp only [P] at i; omega⟩
    else f ⟨(i.val - 2) / 2, by dsimp only [P] at i; omega⟩
  have hc_zero : c_win ⟨0, by dsimp only [P]; omega⟩ = τ := by simp [c_win]
  have hc_last : c_win ⟨2 * M₀ + 1, by dsimp only [P]; omega⟩ = 1 / 2 - 2 * τ := by
    dsimp only [c_win]; rw [dif_neg (by omega), dif_pos rfl]
  have hc_odd : ∀ s : Fin M₀, c_win ⟨2 * s.val + 1, by dsimp only [P]; omega⟩ = a' s - τ := by
    intro s
    dsimp only [c_win]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    congr 2; exact Fin.ext (by dsimp only; omega)
  have hc_even : ∀ s : Fin M₀, c_win ⟨2 * s.val + 2, by dsimp only [P]; omega⟩ = b' s := by
    intro s
    dsimp only [c_win]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hp_zero : h_piece ⟨0, by dsimp only [P]; omega⟩ = fun _ => uL 0 := by simp [h_piece]
  have hp_last : h_piece ⟨2 * M₀ + 2, by dsimp only [P]; omega⟩ = fun _ => uR ⟨M₀, Nat.lt_succ_self M₀⟩ := by
    dsimp only [h_piece]; rw [dif_neg (by omega), dif_pos rfl]
  have hp_odd : ∀ j : Fin (M₀ + 1), h_piece ⟨2 * j.val + 1, by dsimp only [P]; omega⟩ = qGap j := by
    intro j
    dsimp only [h_piece]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hp_even : ∀ s : Fin M₀, h_piece ⟨2 * s.val + 2, by dsimp only [P]; omega⟩ = f s := by
    intro s
    dsimp only [h_piece]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  -- Basic adjacent separation: `c_win ⟨k, _⟩ + τ < c_win ⟨k + 1, _⟩`.
  have hc_step : ∀ k : ℕ, ∀ hk : k + 1 < P,
      c_win ⟨k, by omega⟩ + τ < c_win ⟨k + 1, hk⟩ := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      let s0 : Fin M₀ := ⟨0, by omega⟩
      have h1 : (⟨0 + 1, hk⟩ : Fin P) = ⟨2 * s0.val + 1, by dsimp only [P]; omega⟩ :=
        Fin.ext rfl
      rw [hc_zero, h1, hc_odd s0]
      have h0 := hτ_gap 0
      have hr0 : gapR 0 = a' s0 := hgapR_eq s0
      rw [hgap0, hr0] at h0
      linarith
    · by_cases hklast : k + 1 = 2 * M₀ + 1
      · let sL : Fin M₀ := ⟨M₀ - 1, by omega⟩
        have h1 : (⟨k, by omega⟩ : Fin P) = ⟨2 * sL.val + 2, by dsimp only [P]; omega⟩ :=
          Fin.ext (by dsimp only [sL]; omega)
        have h2 : (⟨k + 1, hk⟩ : Fin P) = ⟨2 * M₀ + 1, by dsimp only [P]; omega⟩ :=
          Fin.ext hklast
        rw [h1, hc_even sL, h2, hc_last]
        have hlast := hτ_gap ⟨M₀, Nat.lt_succ_self M₀⟩
        have hl : gapL ⟨M₀, Nat.lt_succ_self M₀⟩ = b' sL := by
          have := hgapL_eq sL
          have heq : sL.succ = ⟨M₀, Nat.lt_succ_self M₀⟩ := Fin.ext (by simp [sL]; omega)
          rwa [heq] at this
        rw [hgap_end, hl] at hlast
        linarith
      · by_cases hmod : k % 2 = 1
        · let s : Fin M₀ := ⟨(k - 1) / 2, by dsimp only [P] at hk; omega⟩
          have h1 : (⟨k, by omega⟩ : Fin P) = ⟨2 * s.val + 1, by dsimp only [P]; omega⟩ :=
            Fin.ext (by dsimp only [s]; omega)
          have h2 : (⟨k + 1, hk⟩ : Fin P) = ⟨2 * s.val + 2, by dsimp only [P]; omega⟩ :=
            Fin.ext (by dsimp only [s]; omega)
          rw [h1, hc_odd s, h2, hc_even s]
          linarith [hab' s]
        · let s : Fin M₀ := ⟨(k - 2) / 2, by dsimp only [P] at hk; omega⟩
          let s1 : Fin M₀ := ⟨(k - 2) / 2 + 1, by dsimp only [P] at hk; omega⟩
          have h1 : (⟨k, by omega⟩ : Fin P) = ⟨2 * s.val + 2, by dsimp only [P]; omega⟩ :=
            Fin.ext (by dsimp only [s]; omega)
          have h2 : (⟨k + 1, hk⟩ : Fin P) = ⟨2 * s1.val + 1, by dsimp only [P]; omega⟩ :=
            Fin.ext (by dsimp only [s1]; omega)
          rw [h1, hc_even s, h2, hc_odd s1]
          have hs_succ : s.succ = s1.castSucc := Fin.ext (by simp [s, s1])
          have hg := hτ_gap s.succ
          rw [hgapL_eq s, hs_succ, hgapR_eq s1] at hg
          linarith
  have hc_sep : ∀ k₁ k₂ : Fin P, k₁.val < k₂.val → c_win k₁ + τ < c_win k₂ := by
    intro k₁ k₂ hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    induction d generalizing k₂ with
    | zero =>
      have hk1 : k₁.val + 1 < P := by omega
      have h2 : k₂ = ⟨k₁.val + 1, hk1⟩ := Fin.ext (by omega)
      rw [h2]; exact hc_step k₁.val hk1
    | succ d ih =>
      have hk_prev : k₁.val + 1 + d < P := by omega
      let k_prev : Fin P := ⟨k₁.val + 1 + d, hk_prev⟩
      have h1 : c_win k₁ + τ < c_win k_prev :=
        ih k_prev (by dsimp only [k_prev]; omega) rfl
      have h2 : c_win k_prev + τ < c_win k₂ := by
        have heq : k₂ = ⟨k₁.val + 1 + d + 1, by omega⟩ := Fin.ext (by omega)
        rw [heq]; exact hc_step (k₁.val + 1 + d) (by omega)
      linarith
  let F₀_half : ℝ → ℝ := teleBlend P h_piece c_win τ
  have hh_cd : ∀ i : Fin (P + 1), ContDiff ℝ 4 (h_piece i) := by
    intro i; dsimp only [h_piece]
    split_ifs
    · exact contDiff_const
    · exact contDiff_const
    · exact hq_cd _
    · exact hf_cd _
  have hF_cd : ContDiff ℝ 4 F₀_half := contDiff_teleBlend (n := 4) (by norm_num) hh_cd
  have hh_bd : ∀ i : Fin (P + 1), ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ j ≤ 4,
      |iteratedDeriv j (h_piece i) t| ≤ C_piece := by
    intro i t ht j hj
    dsimp only [h_piece]
    split_ifs
    · cases j with
      | zero => simpa using hu_bd.1
      | succ k =>
        have hcz : ∀ (r : ℕ) (c0 : ℝ), iteratedDeriv (r + 1) (fun _ : ℝ => c0) = fun _ => 0 := by
          intro r c0; induction r with
          | zero => ext _; simp [iteratedDeriv_succ]
          | succ r ih => ext _; rw [iteratedDeriv_succ, ih]; simp
        rw [hcz k (uL 0), abs_zero]; linarith
    · cases j with
      | zero => simpa using hu_bd.2
      | succ k =>
        have hcz : ∀ (r : ℕ) (c0 : ℝ), iteratedDeriv (r + 1) (fun _ : ℝ => c0) = fun _ => 0 := by
          intro r c0; induction r with
          | zero => ext _; simp [iteratedDeriv_succ]
          | succ r ih => ext _; rw [iteratedDeriv_succ, ih]; simp
        rw [hcz k (uR ⟨M₀, Nat.lt_succ_self M₀⟩), abs_zero]; linarith
    · exact hq_bd _ t ht j hj
    · exact hf_bd _ t ht j hj
  -- Helper: monotonicity of `c_win` from `hc_sep`.
  have hc_le : ∀ k₁ k₂ : Fin P, k₁.val ≤ k₂.val → c_win k₁ ≤ c_win k₂ := by
    intro k₁ k₂ hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [Fin.ext heq]
    · linarith [hc_sep k₁ k₂ hlt]
  have hleft_const : ∀ t ∈ Icc (0 : ℝ) τ, F₀_half t = uL 0 := by
    intro t ht
    have heq := teleBlend_eq_of_split (h := h_piece) (c := c_win) (t := t) hτ0 0 (Nat.zero_le P)
      (fun k hk => by omega)
      (fun k _ => by
        have hle := hc_le ⟨0, by dsimp only [P]; omega⟩ k (Nat.zero_le _)
        linarith [ht.2, hc_zero])
    have hp0 : h_piece ⟨0, Nat.lt_succ_of_le (Nat.zero_le P)⟩ t = uL 0 := by
      rw [hp_zero]
    dsimp only [F₀_half]
    rw [heq, hp0]
  have hright_const : ∀ t ∈ Icc (1 / 2 - τ) (1 / 2), F₀_half t = uR ⟨M₀, Nat.lt_succ_self M₀⟩ := by
    intro t ht
    have heq := teleBlend_eq_of_split (h := h_piece) (c := c_win) (t := t) hτ0 P le_rfl
      (fun k _ => by
        have hle := hc_le k ⟨2 * M₀ + 1, by dsimp only [P]; omega⟩
          (by dsimp only [P] at k ⊢; omega)
        linarith [ht.1, hc_last])
      (fun k hk => by omega)
    have hpl : h_piece ⟨P, Nat.lt_succ_self P⟩ t = uR ⟨M₀, Nat.lt_succ_self M₀⟩ := by
      have : (⟨P, Nat.lt_succ_self P⟩ : Fin (P + 1)) = ⟨2 * M₀ + 2, by dsimp only [P]; omega⟩ :=
        Fin.ext rfl
      rw [this, hp_last]
    simpa [F₀_half, hpl] using heq
  have hmain_eq : ∀ s : Fin M₀, ∀ t ∈ Icc (a' s) (b' s), F₀_half t = f s t := by
    intro s t ht
    have hm_le : 2 * s.val + 2 ≤ P := by dsimp only [P]; omega
    have heq := teleBlend_eq_of_split (h := h_piece) (c := c_win) (t := t) hτ0 (2 * s.val + 2) hm_le
      (fun k hk => by
        have hle := hc_le k ⟨2 * s.val + 1, by dsimp only [P]; omega⟩ (by dsimp only; omega)
        linarith [ht.1, hc_odd s])
      (fun k hk => by
        have hle := hc_le ⟨2 * s.val + 2, by dsimp only [P]; omega⟩ k (by dsimp only; omega)
        linarith [ht.2, hc_even s])
    have hp_eq : h_piece ⟨2 * s.val + 2, Nat.lt_succ_of_le hm_le⟩ t = f s t := by
      rw [hp_even s]
    simpa [F₀_half, hp_eq] using heq
  have hgap_eq : ∀ j : Fin (M₀ + 1), ∀ t ∈ Icc (gapL j + 2 * τ) (gapR j - 2 * τ),
      F₀_half t = qGap j t := by
    intro j t ht
    have hm_le : 2 * j.val + 1 ≤ P := by dsimp only [P]; omega
    have hlo_c : c_win ⟨2 * j.val, by dsimp only [P]; omega⟩ + τ ≤ gapL j + 2 * τ := by
      by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0
        have hidx : (⟨2 * j.val, by dsimp only [P]; omega⟩ : Fin P) =
            ⟨0, by dsimp only [P]; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx, hc_zero, hj, hgap0]; linarith
      · let s : Fin M₀ := ⟨j.val - 1, by omega⟩
        have hs_eq : s.succ = j := Fin.ext (by simp [s]; omega)
        have hidx : (⟨2 * j.val, by dsimp only [P]; omega⟩ : Fin P) =
            ⟨2 * s.val + 2, by dsimp only [P]; omega⟩ := Fin.ext (by dsimp only [s]; omega)
        rw [hidx, hc_even s, ← hgapL_eq s, hs_eq]; linarith
    have hhi_c : gapR j - 2 * τ ≤ c_win ⟨2 * j.val + 1, by dsimp only [P]; omega⟩ := by
      by_cases hjl : j.val = M₀
      · have hj : j = ⟨M₀, Nat.lt_succ_self M₀⟩ := Fin.ext hjl
        have hidx : (⟨2 * j.val + 1, by dsimp only [P]; omega⟩ : Fin P) =
            ⟨2 * M₀ + 1, by dsimp only [P]; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx, hc_last, hj, hgap_end]
      · let s : Fin M₀ := ⟨j.val, by omega⟩
        have hs_eq : s.castSucc = j := Fin.ext rfl
        have hidx : (⟨2 * j.val + 1, by dsimp only [P]; omega⟩ : Fin P) =
            ⟨2 * s.val + 1, by dsimp only [P]; omega⟩ := Fin.ext rfl
        rw [hidx, hc_odd s, ← hgapR_eq s, hs_eq]; linarith
    have heq := teleBlend_eq_of_split (h := h_piece) (c := c_win) (t := t) hτ0 (2 * j.val + 1) hm_le
      (fun k hk => by
        have hle := hc_le k ⟨2 * j.val, by dsimp only [P]; omega⟩ (by dsimp only; omega)
        linarith [ht.1, hlo_c])
      (fun k hk => by
        have hle := hc_le ⟨2 * j.val + 1, by dsimp only [P]; omega⟩ k (by dsimp only; omega)
        linarith [ht.2, hhi_c])
    have hp_eq : h_piece ⟨2 * j.val + 1, Nat.lt_succ_of_le hm_le⟩ t = qGap j t := by
      rw [hp_odd j]
    simpa [F₀_half, hp_eq] using heq
  -- Value range `F₀_half t ∈ [δ, 1 - δ]` for all `t ∈ [0, 1/2]`.
  have hrange : ∀ t ∈ Icc (0 : ℝ) (1 / 2), δ ≤ F₀_half t ∧ F₀_half t ≤ 1 - δ := by
    intro t ht
    have hpiece_in : ∀ (i : Fin (P + 1)),
        (∀ k : Fin P, k.val + 1 = i.val → c_win k ≤ t) →
        (∀ k : Fin P, k.val = i.val → t ≤ c_win k + τ) →
        δ ≤ h_piece i t ∧ h_piece i t ≤ 1 - δ := by
      intro i hlo hhi
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by dsimp only [P]; omega⟩ := Fin.ext hi0
        rw [this, hp_zero]; exact hu0_range
      · by_cases hil : i.val = 2 * M₀ + 2
        · have : i = ⟨2 * M₀ + 2, by dsimp only [P]; omega⟩ := Fin.ext hil
          rw [this, hp_last]; exact huend_range
        · by_cases hmod : i.val % 2 = 1
          · let j : Fin (M₀ + 1) := ⟨(i.val - 1) / 2, by dsimp only [P] at i; omega⟩
            have hi_eq : i = ⟨2 * j.val + 1, by dsimp only [P]; omega⟩ :=
              Fin.ext (by dsimp only [j]; omega)
            rw [hi_eq, hp_odd j]
            have hge : gapL j ≤ t := by
              by_cases hj0 : j.val = 0
              · have : j = 0 := Fin.ext hj0; rw [this, hgap0]; exact ht.1
              · let s : Fin M₀ := ⟨j.val - 1, by omega⟩
                have hs : s.succ = j := Fin.ext (by simp [s]; omega)
                let k : Fin P := ⟨2 * s.val + 2, by dsimp only [P]; omega⟩
                have hj_pos : 0 < (i.val - 1) / 2 := by dsimp only [j] at hj0; omega
                have hk := hlo k (by dsimp only [k, s, j]; omega)
                rw [hc_even s, ← hgapL_eq s, hs] at hk; exact hk
            have hle : t ≤ gapR j := by
              by_cases hjl : j.val = M₀
              · have : j = ⟨M₀, Nat.lt_succ_self M₀⟩ := Fin.ext hjl; rw [this, hgap_end]; exact ht.2
              · let s : Fin M₀ := ⟨j.val, by omega⟩
                have hs : s.castSucc = j := Fin.ext rfl
                let k : Fin P := ⟨2 * s.val + 1, by dsimp only [P]; omega⟩
                have hk := hhi k (by dsimp only [k, s, j]; omega)
                rw [hc_odd s, ← hgapR_eq s, hs] at hk; linarith
            exact hq_range j t ⟨hge, hle⟩
          · let s : Fin M₀ := ⟨(i.val - 2) / 2, by dsimp only [P] at i; omega⟩
            have hi_eq : i = ⟨2 * s.val + 2, by dsimp only [P]; omega⟩ :=
              Fin.ext (by dsimp only [s]; omega)
            rw [hi_eq, hp_even s]
            let k1 : Fin P := ⟨2 * s.val + 1, by dsimp only [P]; omega⟩
            let k2 : Fin P := ⟨2 * s.val + 2, by dsimp only [P]; omega⟩
            have hk1 := hlo k1 (by dsimp only [k1, s]; omega)
            have hk2 := hhi k2 (by dsimp only [k2, s]; omega)
            rw [hc_odd s] at hk1
            rw [hc_even s] at hk2
            exact hf_range s t ⟨hk1, hk2⟩
    by_cases hon : ∃ k₀ : Fin P, t ∈ Icc (c_win k₀) (c_win k₀ + τ)
    · obtain ⟨k₀, hk₀⟩ := hon
      have hwin := teleBlend_eq_on_window (h := h_piece) (c := c_win) hτ0 k₀
        (fun k hlt => le_trans (hc_sep k k₀ hlt).le hk₀.1)
        (fun k hgt => le_trans hk₀.2 (hc_sep k₀ k hgt).le)
      have hb1 := hpiece_in k₀.castSucc
        (fun k hk => by
          have hlt : k.val < k₀.val := by simp at hk; omega
          linarith [hc_sep k k₀ hlt, hk₀.1])
        (fun k hk => by
          have : k = k₀ := Fin.ext (by simpa using hk)
          rw [this]; exact hk₀.2)
      have hb2 := hpiece_in k₀.succ
        (fun k hk => by
          have : k = k₀ := Fin.ext (by simp at hk; omega)
          rw [this]; exact hk₀.1)
        (fun k hk => by
          have hgt : k₀.val < k.val := by simp at hk; omega
          linarith [hc_sep k₀ k hgt, hk₀.2])
      have hχ := chi_mem_Icc ((t - c_win k₀) / τ)
      change δ ≤ teleBlend P h_piece c_win τ t ∧ teleBlend P h_piece c_win τ t ≤ 1 - δ
      rw [hwin]
      exact ⟨by nlinarith [hχ.1, hχ.2, hb1.1, hb2.1], by nlinarith [hχ.1, hχ.2, hb1.2, hb2.2]⟩
    · push Not at hon
      let S : Finset (Fin P) := Finset.univ.filter (fun k => c_win k + τ < t)
      have hS_down : ∀ k₁ k₂ : Fin P, k₁.val < k₂.val → k₂ ∈ S → k₁ ∈ S := by
        intro k₁ k₂ hlt hk₂
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k₁,
          lt_trans (hc_sep k₁ k₂ hlt) (lt_trans (by linarith) (Finset.mem_filter.mp hk₂).2)⟩
      let m : Fin (P + 1) := ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩
      have hS_iff : ∀ k : Fin P, k ∈ S ↔ k.val < m.val := by
        intro k; constructor
        · intro hk
          have hsub : Finset.univ.filter (fun i : Fin P => i.val ≤ k.val) ⊆ S := by
            intro i hi
            rcases eq_or_lt_of_le (Finset.mem_filter.mp hi).2 with heq | hlt
            · rwa [Fin.ext heq]
            · exact hS_down i k hlt hk
          have hcard : (Finset.univ.filter (fun i : Fin P => i.val ≤ k.val)).card = k.val + 1 := by
            have heq : Finset.univ.filter (fun i : Fin P => i.val ≤ k.val) = Finset.Iic k := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
            rw [heq, Fin.card_Iic]
          have := Finset.card_le_card hsub; rw [hcard] at this; dsimp only [m]; omega
        · intro hlt; by_contra hk
          have hsub : S ⊆ Finset.univ.filter (fun i : Fin P => i.val < k.val) := by
            intro i hi; refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt'
            · exact hk ((Fin.ext heq : k = i) ▸ hi)
            · exact hk (hS_down k i hlt' hi)
          have hcard : (Finset.univ.filter (fun i : Fin P => i.val < k.val)).card = k.val := by
            have heq : Finset.univ.filter (fun i : Fin P => i.val < k.val) = Finset.Iio k := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
            rw [heq, Fin.card_Iio]
          have := Finset.card_le_card hsub; rw [hcard] at this; dsimp only [m] at hlt; omega
      have hlo_t : ∀ k : Fin P, k.val < m.val → c_win k + τ ≤ t := fun k hk =>
        (Finset.mem_filter.mp ((hS_iff k).mpr hk)).2.le
      have hhi_t : ∀ k : Fin P, m.val ≤ k.val → t ≤ c_win k := by
        intro k hk
        have hnotS : k ∉ S := fun h => by have := (hS_iff k).mp h; omega
        have hle : t ≤ c_win k + τ := not_lt.mp fun hgt =>
          hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩)
        by_contra hgt
        exact hon k ⟨(not_le.mp hgt).le, hle⟩
      have heq := teleBlend_eq_of_split (h := h_piece) (c := c_win) (t := t) hτ0 m.val
        (Nat.le_of_lt_succ m.isLt) hlo_t hhi_t
      change δ ≤ teleBlend P h_piece c_win τ t ∧ teleBlend P h_piece c_win τ t ≤ 1 - δ
      rw [heq]
      exact hpiece_in m
        (fun k hk => by linarith [hlo_t k (by omega)])
        (fun k hk => by linarith [hhi_t k (by omega)])
  refine ⟨F₀_half, c_win, hF_cd, hleft_const, hright_const, hmain_eq, hgap_eq, hrange, ?_, ?_⟩
  · intro t ht hoff j _ hj4
    exact (teleBlend_local_deriv_bounds hτ0 hτ1 (by linarith) hC_chi hc_sep hh_cd hchi_bd
      (fun i => hh_bd i t ht)).1 hoff j hj4
  · intro t ht j _ hj4
    exact (teleBlend_local_deriv_bounds hτ0 hτ1 (by linarith) hC_chi hc_sep hh_cd hchi_bd
      (fun i => hh_bd i t ht)).2 j hj4

/- ### Section 5B.6: Bump derivative bounds and main proof assembly -/

/-- Linearity of `iteratedDeriv` over finite sums of smooth functions. -/
lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (k : ℕ)
    (hf : ∀ i ∈ s, ContDiff ℝ (k : WithTop ℕ∞) (f i)) (x : ℝ) :
    iteratedDeriv k (fun t => ∑ i ∈ s, f i t) x = ∑ i ∈ s, iteratedDeriv k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction k with
    | zero => simp
    | succ m ih =>
      have h0 : ∀ n, iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
        intro n; induction n with
        | zero => ext _; simp
        | succ r ihr => ext _; rw [iteratedDeriv_succ, ihr]; simp
      rw [h0 (m + 1)]
  | @insert a s ha ih =>
    have hf_a : ContDiff ℝ (k : WithTop ℕ∞) (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, ContDiff ℝ (k : WithTop ℕ∞) (f i) := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have hsum_cd : ContDiff ℝ (k : WithTop ℕ∞) (fun t => ∑ i ∈ s, f i t) :=
      ContDiff.sum fun i hi => hf_s i hi
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    change iteratedDeriv k (f a + fun t => ∑ i ∈ s, f i t) x = _
    rw [iteratedDeriv_add (n := k) (x := x) hf_a.contDiffAt hsum_cd.contDiffAt, ih hf_s]

/-- Uniform `C^4` derivative bound on the sequential phase bump sum `∑ j, μ j * ψ_gap j`
independent of `μ ∈ [0, 1)`. -/
lemma phase_bump_deriv_bounds {M₀ : ℕ} (gapL gapR : Fin (M₀ + 1) → ℝ)
    (hgap_pos : ∀ j, gapL j < gapR j) :
    let ψ_gap : Fin (M₀ + 1) → ℝ → ℝ := fun j t =>
      let ℓ := gapR j - gapL j
      (3 / ℓ) * betaBump ((t - (gapL j + ℓ / 3)) / (ℓ / 3))
    ∃ C_bump : ℝ, 1 ≤ C_bump ∧
      (∀ j, ContDiff ℝ 4 (ψ_gap j)) ∧
      (∀ (μ : Fin (M₀ + 1) → ℝ), (∀ j, 0 ≤ μ j ∧ μ j < 1) →
        ContDiff ℝ 4 (fun t => ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ k ≤ 4,
          |iteratedDeriv k (fun s => ∑ j : Fin (M₀ + 1), μ j * ψ_gap j s) t| ≤ C_bump) ∧
        (∀ t, 0 ≤ ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t)) := by
  intro ψ_gap
  have hψ_cd : ∀ j : Fin (M₀ + 1), ContDiff ℝ 4 (ψ_gap j) := fun j =>
    contDiff_const.mul (contDiff_betaBump.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hex : ∀ j : Fin (M₀ + 1), ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ k ≤ 4, |iteratedDeriv k (ψ_gap j) t| ≤ C := fun j =>
    exists_deriv_bound_on_Icc (hψ_cd j) 0 (1 / 2)
  choose Cj hCj0 hCj using hex
  let C_bump : ℝ := 1 + ∑ j : Fin (M₀ + 1), Cj j
  have hCb1 : 1 ≤ C_bump := by
    dsimp only [C_bump]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hCj0 j]
  refine ⟨C_bump, hCb1, hψ_cd, fun μ hμ => ?_⟩
  have hcd : ContDiff ℝ 4 (fun t => ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t) :=
    ContDiff.sum fun j _ => contDiff_const.mul (hψ_cd j)
  refine ⟨hcd, ?_, ?_⟩
  · intro t ht k hk
    have hlin := iteratedDeriv_finset_sum Finset.univ (fun j s => μ j * ψ_gap j s) k
      (fun j _ => (contDiff_const.mul (hψ_cd j)).of_le (by exact_mod_cast hk)) t
    rw [hlin]
    calc |∑ j : Fin (M₀ + 1), iteratedDeriv k (fun s => μ j * ψ_gap j s) t|
        ≤ ∑ j : Fin (M₀ + 1), |iteratedDeriv k (fun s => μ j * ψ_gap j s) t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (M₀ + 1), Cj j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (hμ j).1]
          have h1 := hCj j t ht k hk
          nlinarith [(hμ j).1, (hμ j).2, hCj0 j, abs_nonneg (iteratedDeriv k (ψ_gap j) t)]
      _ ≤ C_bump := by dsimp only [C_bump]; linarith
  · intro t
    refine Finset.sum_nonneg fun j _ => ?_
    have hℓ : 0 < gapR j - gapL j := sub_pos.mpr (hgap_pos j)
    exact mul_nonneg (hμ j).1 (mul_nonneg (by positivity) (betaBump_nonneg _))

/-- Helper: if two continuous functions agree on an open interval `(a, b)` with `a < b`, they agree on `[a, b]`. -/
lemma eq_on_Icc_of_eq_on_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hg : Continuous g) (heq : ∀ t ∈ Ioo a b, f t = g t) :
    ∀ t ∈ Icc a b, f t = g t := by
  have hcl : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hab.ne]
  have hclosed : IsClosed {t : ℝ | f t = g t} := isClosed_eq hf hg
  have hsub : closure (Ioo a b) ⊆ {t : ℝ | f t = g t} :=
    closure_minimal heq hclosed
  exact fun t ht => hsub (hcl ht)

/-- Helper: negative real power bound from a natural power threshold: for `N ≥ 1`, `x > 0`,
`p > 0`, `m : ℕ` with `1 / m ≤ p`, if `x ^ m ≤ N` then `N ^ (-p) ≤ x⁻¹`. -/
lemma rpow_neg_le_inv_of_pow_le {N x p : ℝ} {m : ℕ} (hm : 0 < m)
    (hN1 : 1 ≤ N) (hx : 0 < x) (hp : (1 : ℝ) / (m : ℝ) ≤ p) (hpow : x ^ m ≤ N) :
    N ^ (-p) ≤ x⁻¹ := by
  have hN0 : 0 < N := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : x ≤ N ^ ((1 : ℝ) / (m : ℝ)) := by
    have hr := Real.rpow_le_rpow (pow_nonneg hx.le m) hpow (by positivity : 0 ≤ (1 : ℝ) / (m : ℝ))
    rw [← Real.rpow_natCast x m, ← Real.rpow_mul hx.le, mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hr
    exact hr
  have h2 : N ^ ((1 : ℝ) / (m : ℝ)) ≤ N ^ p := Real.rpow_le_rpow_of_exponent_le hN1 hp
  have h3 : x ≤ N ^ p := h1.trans h2
  rw [Real.rpow_neg hN0.le]
  exact inv_anti₀ hx h3

/-- Main-band Fourier coefficient bound `√N * |b k| ≤ 1 + C₂ * √δ` for `0 ≤ k < N`,
combining the half-interval decomposition, interior stationary phase, near-endpoint van der Corput,
far-block IBP, gap-core bounds, and transition sliver bounds. -/
lemma main_coeff_estimate {r m H : ℕ} (hH : 1 ≤ H)
    {C₁ C₂ δ ε₀ ρ_end c_gap C_piece : ℝ}
    (hδ0 : 0 < δ) (hδ_small : δ < 1 / 100) (hC₁0 : 0 < C₁) (hC₁δ : C₁ * δ < 1 / 100)
    (hC₂_ge : 50 * Real.sqrt (C₁ + 5) + 10 ≤ C₂)
    (hε0 : 0 < ε₀) (hε_r : ε₀ ≤ Real.sqrt δ / (100 * (r : ℝ))) (hε_δ : ε₀ ≤ δ / 10)
    (hρ : 0 < ρ_end) (hρ_Δ : ρ_end < (δ / 4) * ((1 - 4 * δ) / (H : ℝ)) / 4)
    (hc_gap : 0 < c_gap) (hC_piece0 : 0 ≤ C_piece)
    {a : Fin r → Fin m → ℤ} {c : Fin r → ℂ} {v : Fin m → ℝ} {θ : Fin H → Fin m → ℝ}
    (hsup : ∀ y : Fin m → ℝ, 2 * |(∑ i : Fin r, c i * e (zdot (a i) y)).re| ≤ 1 + δ)
    {w σ_v γ : Fin r → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_lt1 : ∀ i, w i < 1)
    (hσv_pm : ∀ i, σ_v i = 1 ∨ σ_v i = -1)
    (hσv_eq : ∀ i, σ_v i * w i = zdot (a i) v)
    (hc_polar : ∀ i, c i = (‖c i‖ : ℂ) * e (γ i))
    {ord : Fin (r * H) ≃ Fin r × Fin H}
    {p κ a' b' amp : Fin (r * H) → ℝ}
    {gapL gapR uL uR : Fin (r * H + 1) → ℝ}
    {g f : Fin (r * H) → ℝ → ℝ}
    (hκ_pm : ∀ s, κ s = 1 ∨ κ s = -1)
    (hκ_rep : ∀ s, ∃ q : ℤ, p s = κ s * zdot (a (ord s).1) (θ (ord s).2) + (q : ℝ))
    (hamp_eq : ∀ s, amp s = ‖c (ord s).1‖ / Real.sqrt (w (ord s).1))
    (hamp_bd : ∀ s, 1 ≤ amp s ∧ amp s ≤ 1 + C₁ * δ)
    (hab' : ∀ s, a' s ≤ b' s)
    (hp_in : ∀ s, p s ∈ Icc (a' s) (b' s))
    (hgap0 : gapL 0 = 0) (hgap_end : gapR ⟨r * H, Nat.lt_succ_self (r * H)⟩ = 1 / 2)
    (hgapR_eq : ∀ s : Fin (r * H), gapR s.castSucc = a' s)
    (hgapL_eq : ∀ s : Fin (r * H), gapL s.succ = b' s)
    (hu_len : ∀ j : Fin (r * H + 1), 4 * c_gap ≤ uR j - uL j)
    (hu_adj : ∀ s : Fin (r * H), uR s.castSucc = uL s.succ)
    (hα_end : ∀ h : Fin H, ∀ u : ℝ,
      let W := (1 - 4 * δ) / (H : ℝ)
      let Δ := (δ / 4) * W
      let sLo := 2 * δ + (h.val : ℝ) * W
      let sHi := 2 * δ + ((h.val : ℝ) + 1) * W
      (|u - (sLo - Δ)| ≤ 2 * ρ_end ∨ |u - (sHi + Δ)| ≤ 2 * ρ_end) →
        blockAlpha δ ε₀ H h u ≤ 2 * ε₀)
    (hg_def : ∀ s u,
      let W := (1 - 4 * δ) / (H : ℝ)
      let sMid := 2 * δ + (((ord s).2.val : ℝ) + 1 / 2) * W
      g s u = p s + (κ s * σ_v (ord s).1 * w (ord s).1) *
        ∫ ξ in sMid..u, (blockAlpha δ ε₀ H (ord s).2 ξ) ^ 2)
    (hg_deriv : ∀ s u, HasDerivAt (g s)
      (κ s * σ_v (ord s).1 * w (ord s).1 * (blockAlpha δ ε₀ H (ord s).2 u) ^ 2) u)
    (hfg : ∀ s x, f s (g s x) = x)
    (hf_cd : ∀ s, ContDiff ℝ 4 (f s))
    (hf_deriv : ∀ s t, HasDerivAt (f s)
      ((κ s * σ_v (ord s).1) / (w (ord s).1 * (blockAlpha δ ε₀ H (ord s).2 (f s t)) ^ 2)) t)
    (hend : ∀ s,
      let W := (1 - 4 * δ) / (H : ℝ)
      let Δ := (δ / 4) * W
      let sLo := 2 * δ + ((ord s).2.val : ℝ) * W
      let sHi := 2 * δ + (((ord s).2.val : ℝ) + 1) * W
      (a' s = g s (sLo - Δ) ∧ b' s = g s (sHi + Δ) ∧ κ s * σ_v (ord s).1 = 1) ∨
      (a' s = g s (sHi + Δ) ∧ b' s = g s (sLo - Δ) ∧ κ s * σ_v (ord s).1 = -1))
    (hf_range : ∀ s, ∀ t ∈ Icc (a' s) (b' s),
      let W := (1 - 4 * δ) / (H : ℝ)
      let Δ := (δ / 4) * W
      let sLo := 2 * δ + ((ord s).2.val : ℝ) * W
      let sHi := 2 * δ + (((ord s).2.val : ℝ) + 1) * W
      f s t ∈ Icc (sLo - Δ) (sHi + Δ))
    (hM₃_bd : ∀ s, ∀ t ∈ Icc (a' s) (b' s), |iteratedDeriv 2 (f s) t| ≤ C_piece)
    {N : ℕ} {τ L : ℝ} {A Φ Φ' Φ'' : ℝ → ℝ} {b_k : ℝ} {k : ℕ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hτ0 : 0 < τ) (hL0 : 0 < L)
    (hgap_core : ∀ j : Fin (r * H + 1), gapL j + 2 * τ ≤ gapR j - 2 * τ)
    (hL_end : ∀ s, ∀ u : ℝ,
      let W := (1 - 4 * δ) / (H : ℝ)
      let Δ := (δ / 4) * W
      let sLo := 2 * δ + ((ord s).2.val : ℝ) * W
      let sHi := 2 * δ + (((ord s).2.val : ℝ) + 1) * W
      sLo - Δ + ρ_end ≤ u → u ≤ sHi + Δ - ρ_end → a' s + L ≤ g s u ∧ g s u ≤ b' s - L)
    (hA_cd : ContDiff ℝ 1 A)
    (hA_bd : ∀ t, 1 ≤ A t ∧ A t ≤ 1 + C₁ * δ)
    (hA_amp : ∀ s, ∀ t ∈ Icc (a' s) (b' s), A t = amp s)
    (hA_tv : ∀ j : Fin (r * H + 1), |A (gapR j - 2 * τ)| +
      ∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ), |deriv A t| ≤ 1 + 3 * C₁ * δ)
    (hΦ1 : ∀ t, HasDerivAt Φ (Φ' t) t)
    (hΦ2 : ∀ t, HasDerivAt Φ' (Φ'' t) t)
    (hΦ2c : Continuous Φ'')
    (hΦ_main : ∀ s, ∀ t ∈ Icc (a' s) (b' s), Φ' t = (N : ℝ) * f s t)
    (hΦ_phase : ∀ s, ∃ q : ℤ, Φ (p s) = κ s * (γ (ord s).1 - σ_v (ord s).1 / 8) + (q : ℝ))
    (hΦ_curv : ∀ j : Fin (r * H + 1), ∀ t ∈ Icc (gapL j + 2 * τ) (gapR j - 2 * τ),
      (N : ℝ) / (2 * (C₁ + 5) * δ) ≤ Φ'' t)
    (hΦ_gap_range : ∀ j : Fin (r * H + 1), ∀ t ∈ Icc (gapL j + 2 * τ) (gapR j - 2 * τ),
      (N : ℝ) * uL j - (c_gap / 2) * (N : ℝ) ≤ Φ' t ∧
        Φ' t ≤ (N : ℝ) * uR j + (c_gap / 2) * (N : ℝ))
    (hb_eq : b_k = 2 * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), (A t : ℂ) * e (Φ t - (k : ℝ) * t)).re)
    (herr_small :
      2 * Real.sqrt (N : ℝ) *
        (2 * ((r * H : ℕ) : ℝ) *
          (6 / (Real.pi * (N : ℝ) * L) + (2 * Real.pi * C_piece / 3) * (N : ℝ) * L ^ 4 +
            2 / (Real.pi * ρ_end * (N : ℝ))) +
         ((r * H + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * (N : ℝ))) +
         8 * ((r * H + 1 : ℕ) : ℝ) * τ) ≤ Real.sqrt δ) :
    Real.sqrt (N : ℝ) * |b_k| ≤ 1 + C₂ * Real.sqrt δ := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  set W : ℝ := (1 - 4 * δ) / (H : ℝ)
  set Δ : ℝ := (δ / 4) * W
  have hW : 0 < W := div_pos (by linarith) hH_pos
  have hΔ : 0 < Δ := mul_pos (by linarith) hW
  let sLo : Fin H → ℝ := fun h => 2 * δ + (h.val : ℝ) * W
  let sHi : Fin H → ℝ := fun h => 2 * δ + ((h.val : ℝ) + 1) * W
  let sMid : Fin H → ℝ := fun h => 2 * δ + ((h.val : ℝ) + 1 / 2) * W
  let α : Fin H → ℝ → ℝ := fun h => blockAlpha δ ε₀ H h
  set s_k : ℝ := (k : ℝ) / (N : ℝ)
  have hNsk : (N : ℝ) * s_k = (k : ℝ) := mul_div_cancel₀ _ hN_pos.ne'
  let F : ℝ → ℂ := fun t => (A t : ℂ) * e (Φ t - (N : ℝ) * s_k * t)
  have hFc : Continuous F :=
    (Complex.continuous_ofReal.comp hA_cd.continuous).mul
      (continuous_e.comp ((continuous_iff_continuousAt.mpr fun t => (hΦ1 t).continuousAt).sub
        (continuous_const.mul continuous_id)))
  have hb_eq' : b_k = 2 * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), F t).re := by
    rw [hb_eq]; congr 2; refine intervalIntegral.integral_congr fun t _ => ?_; dsimp only [F]; rw [hNsk]
  have hsplit := integral_split_gaps_and_mains a' b' gapL gapR τ hgap0 hgap_end hgapR_eq hgapL_eq hFc
  -- Bound the transition slivers.
  have hsliv_bd : ‖∑ j : Fin (r * H + 1),
      ((∫ t in (gapL j)..(gapL j + 2 * τ), F t) + (∫ t in (gapR j - 2 * τ)..(gapR j), F t))‖ ≤
      8 * ((r * H + 1 : ℕ) : ℝ) * τ := by
    have hF_norm : ∀ t, ‖F t‖ ≤ 2 := fun t => by
      dsimp only [F]
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [(hA_bd t).1])]
      linarith [(hA_bd t).2]
    have hpiece : ∀ x y : ℝ, x ≤ y → ‖∫ t in x..y, F t‖ ≤ 2 * (y - x) := fun x y hxy => by
      calc ‖∫ t in x..y, F t‖
          ≤ ∫ t in x..y, ‖F t‖ := intervalIntegral.norm_integral_le_integral_norm hxy
        _ ≤ ∫ _ in x..y, (2 : ℝ) := intervalIntegral.integral_mono_on hxy
              (hFc.norm.intervalIntegrable x y) intervalIntegrable_const (fun t _ => hF_norm t)
        _ = 2 * (y - x) := by simp [mul_comm]
    calc ‖∑ j : Fin (r * H + 1),
            ((∫ t in (gapL j)..(gapL j + 2 * τ), F t) + (∫ t in (gapR j - 2 * τ)..(gapR j), F t))‖
        ≤ ∑ j : Fin (r * H + 1),
            ‖(∫ t in (gapL j)..(gapL j + 2 * τ), F t) + (∫ t in (gapR j - 2 * τ)..(gapR j), F t)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin (r * H + 1), (8 * τ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := hpiece (gapL j) (gapL j + 2 * τ) (by linarith)
          have h2 := hpiece (gapR j - 2 * τ) (gapR j) (by linarith)
          have h3 := norm_add_le (∫ t in (gapL j)..(gapL j + 2 * τ), F t)
            (∫ t in (gapR j - 2 * τ)..(gapR j), F t)
          linarith
      _ = 8 * ((r * H + 1 : ℕ) : ℝ) * τ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Bound the gap cores.
  have hgap_bd := gap_core_bounds hδ0 hC₁0.le (by linarith) hN_pos hc_gap hgap_core hu_len hu_adj
    hA_cd hA_tv hΦ1 hΦ2 hΦ2c hΦ_curv hΦ_gap_range (s_k := s_k)
  -- Partition blocks `h : Fin H` into interior, near-endpoint, and far.
  let H_int : Finset (Fin H) :=
    Finset.univ.filter (fun h => sLo h - Δ + ρ_end ≤ s_k ∧ s_k ≤ sHi h + Δ - ρ_end)
  let H_end : Finset (Fin H) :=
    Finset.univ.filter (fun h =>
      (|s_k - (sLo h - Δ)| ≤ ρ_end ∨ |s_k - (sHi h + Δ)| ≤ ρ_end) ∧ h ∉ H_int)
  let H_far : Finset (Fin H) :=
    Finset.univ.filter (fun h => h ∉ H_int ∧ h ∉ H_end)
  have hH_end_card : H_end.card ≤ 2 := by
    let HL := Finset.univ.filter (fun h : Fin H => |s_k - (sLo h - Δ)| ≤ ρ_end)
    let HR := Finset.univ.filter (fun h : Fin H => |s_k - (sHi h + Δ)| ≤ ρ_end)
    have hHL1 : HL.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun h₁ hh₁ h₂ hh₂ => ?_
      by_contra hne
      have h1 := (Finset.mem_filter.mp hh₁).2
      have h2 := (Finset.mem_filter.mp hh₂).2
      have hdist : W ≤ |sLo h₁ - sLo h₂| := by
        dsimp only [sLo]
        rw [show (2 * δ + (h₁.val : ℝ) * W) - (2 * δ + (h₂.val : ℝ) * W) =
          ((h₁.val : ℝ) - (h₂.val : ℝ)) * W by ring, abs_mul, abs_of_pos hW]
        have h1le : (1 : ℝ) ≤ |(h₁.val : ℝ) - (h₂.val : ℝ)| := by
          have hv := Fin.val_ne_of_ne hne
          rcases lt_or_gt_of_ne hv with hlt | hgt
          · have : (h₁.val : ℝ) + 1 ≤ (h₂.val : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : (h₂.val : ℝ) + 1 ≤ (h₁.val : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        linarith [mul_le_mul_of_nonneg_right h1le hW.le]
      have htri : |sLo h₁ - sLo h₂| ≤ 2 * ρ_end := by
        have : sLo h₁ - sLo h₂ = (s_k - (sLo h₂ - Δ)) - (s_k - (sLo h₁ - Δ)) := by ring
        rw [this]
        exact (abs_sub _ _).trans (by linarith)
      have hW_big : 2 * ρ_end < W := by
        have hΔW : Δ < W := by dsimp only [Δ]; nlinarith only [hδ_small, hW]
        linarith only [hρ_Δ, hΔW, hρ]
      linarith
    have hHR1 : HR.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun h₁ hh₁ h₂ hh₂ => ?_
      by_contra hne
      have h1 := (Finset.mem_filter.mp hh₁).2
      have h2 := (Finset.mem_filter.mp hh₂).2
      have hdist : W ≤ |sHi h₁ - sHi h₂| := by
        dsimp only [sHi]
        rw [show (2 * δ + ((h₁.val : ℝ) + 1) * W) - (2 * δ + ((h₂.val : ℝ) + 1) * W) =
          ((h₁.val : ℝ) - (h₂.val : ℝ)) * W by ring, abs_mul, abs_of_pos hW]
        have h1le : (1 : ℝ) ≤ |(h₁.val : ℝ) - (h₂.val : ℝ)| := by
          have hv := Fin.val_ne_of_ne hne
          rcases lt_or_gt_of_ne hv with hlt | hgt
          · have : (h₁.val : ℝ) + 1 ≤ (h₂.val : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : (h₂.val : ℝ) + 1 ≤ (h₁.val : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        linarith [mul_le_mul_of_nonneg_right h1le hW.le]
      have htri : |sHi h₁ - sHi h₂| ≤ 2 * ρ_end := by
        have : sHi h₁ - sHi h₂ = (s_k - (sHi h₂ + Δ)) - (s_k - (sHi h₁ + Δ)) := by ring
        rw [this]
        exact (abs_sub _ _).trans (by linarith)
      have hW_big : 2 * ρ_end < W := by
        have hΔW : Δ < W := by dsimp only [Δ]; nlinarith only [hδ_small, hW]
        linarith only [hρ_Δ, hΔW, hρ]
      linarith
    have hsub : H_end ⊆ HL ∪ HR := by
      intro h hh
      rcases (Finset.mem_filter.mp hh).2.1 with hL | hR
      · exact Finset.mem_union_left HR (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hL⟩)
      · exact Finset.mem_union_right HL (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hR⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le HL HR).trans (by omega))
  -- Define double integral `I₂ h := ∫ x in (sMid h)..s_k, ∫ ξ in (sMid h)..x, (α h ξ)^2` and `y_kh`.
  let I₂ : Fin H → ℝ := fun h => ∫ x in (sMid h)..s_k, ∫ ξ in (sMid h)..x, (α h ξ) ^ 2
  let y_kh : Fin H → Fin m → ℝ := fun h j => -(k : ℝ) * θ h j - (N : ℝ) * I₂ h * v j
  have hg_int : ∀ s : Fin (r * H),
      ∫ x in (sMid (ord s).2)..s_k, g s x =
        p s * (s_k - sMid (ord s).2) + (κ s * σ_v (ord s).1 * w (ord s).1) * I₂ (ord s).2 := by
    intro s
    have hcongr : ∫ x in (sMid (ord s).2)..s_k, g s x =
        ∫ x in (sMid (ord s).2)..s_k, (p s + (κ s * σ_v (ord s).1 * w (ord s).1) *
          ∫ ξ in (sMid (ord s).2)..x, (α (ord s).2 ξ) ^ 2) :=
      intervalIntegral.integral_congr fun x _ => hg_def s x
    rw [hcongr]
    have hint2 : Continuous (fun x => ∫ ξ in (sMid (ord s).2)..x, (α (ord s).2 ξ) ^ 2) := by
      have hα2 : Continuous (fun ξ => (α (ord s).2 ξ) ^ 2) :=
        ((contDiff_blockAlpha δ ε₀ H (ord s).2).continuous).pow 2
      exact continuous_iff_continuousAt.mpr fun x =>
        (intervalIntegral.integral_hasDerivAt_right (hα2.intervalIntegrable _ _)
          (hα2.stronglyMeasurableAtFilter _ _) hα2.continuousAt).continuousAt
    have hcmul : IntervalIntegrable
        (fun x => (κ s * σ_v (ord s).1 * w (ord s).1) *
          ∫ ξ in (sMid (ord s).2)..x, (α (ord s).2 ξ) ^ 2)
        volume (sMid (ord s).2) s_k :=
      (continuous_const.mul hint2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const hcmul,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    dsimp only [I₂]; ring
  -- Reindex main sum by `ord.symm : Fin r × Fin H ≃ Fin (r * H)` as `∑ h : Fin H, ∑ i : Fin r`.
  let mainBlk : Fin H → ℂ := fun h => ∑ i : Fin r, ∫ t in (a' (ord.symm (i, h)))..(b' (ord.symm (i, h))), F t
  have hmain_reindex : (∑ s : Fin (r * H), ∫ t in (a' s)..(b' s), F t) = ∑ h : Fin H, mainBlk h := by
    rw [← Equiv.sum_comp ord.symm (fun s => ∫ t in (a' s)..(b' s), F t)]
    rw [Fintype.sum_prod_type_right]
  -- Split `∑ h : Fin H, (mainBlk h).re` into `H_int`, `H_end`, `H_far`.
  have hblk_split : (∑ h : Fin H, mainBlk h).re =
      (∑ h ∈ H_int, (mainBlk h).re) + (∑ h ∈ H_end, (mainBlk h).re) +
      (∑ h ∈ H_far, (mainBlk h).re) := by
    rw [Complex.re_sum]
    have hterm : ∀ h : Fin H, (mainBlk h).re =
        (if h ∈ H_int then (mainBlk h).re else 0) +
        (if h ∈ H_end then (mainBlk h).re else 0) +
        (if h ∈ H_far then (mainBlk h).re else 0) := by
      intro h
      by_cases h1 : h ∈ H_int
      · have h2 : h ∉ H_end := fun he => (Finset.mem_filter.mp he).2.2 h1
        have h3 : h ∉ H_far := fun hf => (Finset.mem_filter.mp hf).2.1 h1
        simp [h1, h2, h3]
      · by_cases h2 : h ∈ H_end
        · have h3 : h ∉ H_far := fun hf => (Finset.mem_filter.mp hf).2.2 h2
          simp [h1, h2, h3]
        · have h3 : h ∈ H_far := Finset.mem_filter.mpr ⟨Finset.mem_univ h, h1, h2⟩
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl fun h _ => hterm h, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  set E_sp : ℝ := 6 / (Real.pi * (N : ℝ) * L) + (2 * Real.pi * C_piece / 3) * (N : ℝ) * L ^ 4
  set E_far : ℝ := 2 / (Real.pi * ρ_end * (N : ℝ))
  have hEsp_nn : 0 ≤ E_sp := by positivity
  have hEfar_nn : 0 ≤ E_far := by positivity
  -- Bound 1: Interior blocks `H_int`.
  have hInt_bd : |∑ h ∈ H_int, (mainBlk h).re| ≤
      (1 + δ) * (1 + δ) / (2 * Real.sqrt (N : ℝ)) +
        ∑ h ∈ H_int, ∑ _i : Fin r, 2 * E_sp := by
    have hper_h : ∀ h ∈ H_int,
        |(mainBlk h).re - (α h s_k / Real.sqrt (N : ℝ)) *
          (∑ i : Fin r, c i * e (zdot (a i) (y_kh h))).re| ≤
          ∑ _i : Fin r, 2 * E_sp := by
      intro h hh
      have hmem := (Finset.mem_filter.mp hh).2
      dsimp only [mainBlk]
      rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      let s : Fin (r * H) := ord.symm (i, h)
      have hord_s : ord s = (i, h) := ord.apply_symm_apply (i, h)
      have hord1 : (ord s).1 = i := by rw [hord_s]
      have hord2 : (ord s).2 = h := by rw [hord_s]
      have hL_s : a' s + L ≤ g s s_k ∧ g s s_k ≤ b' s - L := by
        have := hL_end s s_k
        rw [hord2] at this
        exact this hmem.1 hmem.2
      have hgp : g s (sMid h) = p s := by
        have := hg_def s (sMid h)
        rw [hord2] at this
        simpa [sMid, intervalIntegral.integral_same] using this
      have hphase_s : ∃ q : ℤ,
          Φ (p s) + (κ s * σ_v i) / 8 - (N : ℝ) * s_k * p s -
            (N : ℝ) * (κ s * σ_v i * w i) * I₂ h =
          κ s * (γ i + zdot (a i) (y_kh h)) + (q : ℝ) := by
        obtain ⟨q1, hq1⟩ := hΦ_phase s
        obtain ⟨q2, hq2⟩ := hκ_rep s
        rw [hord1] at hq1
        rw [hord1, hord2] at hq2
        have hzy : zdot (a i) (y_kh h) =
            -(k : ℝ) * zdot (a i) (θ h) - (N : ℝ) * I₂ h * zdot (a i) v := by
          unfold zdot y_kh
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
        refine ⟨q1 - (k : ℤ) * q2, ?_⟩
        rw [hq1, hq2, hNsk, hzy, ← hσv_eq i]
        push_cast; ring
      have hε1 : ε₀ ≤ 1 := by linarith only [hε_δ, hδ_small]
      have hα_bd : ∀ t, 0 < α h t ∧ α h t ≤ 1 := fun t =>
        ⟨lt_of_lt_of_le hε0 (blockAlpha_mem δ hε0 hε1 h t).1,
         (blockAlpha_mem δ hε0 hε1 h t).2⟩
      have happrox := main_interval_interior_approx
        (a' := a' s) (b' := b' s) (p := p s) (sMid := sMid h) (s_k := s_k)
        (N := (N : ℝ)) (L := L) (κ := κ s) (σ_v := σ_v i) (w := w i)
        (α_val := α h s_k) (amp := amp s) (γ := γ i) (M₃ := C_piece)
        (z_y := zdot (a i) (y_kh h)) (I₂ := I₂ h) (c_i := c i)
        (g := g s) (f := f s) (α := α h) (Φ := Φ) (A := A)
        hN_pos hL0 (hw_pos i) (hw_lt1 i) (hα_bd s_k).1 (by linarith only [(hamp_bd s).1]) hC_piece0
        (hκ_pm s) (hσv_pm i) (hc_polar i) (by simpa [hord1] using hamp_eq s)
        (fun x => by simpa [hord1, hord2] using hg_deriv s x)
        hgp (hfg s) (hf_cd s)
        (fun t => by simpa [hord1, hord2] using hf_deriv s t)
        hα_bd rfl hL_s.1 hL_s.2 (hp_in s) (hA_amp s)
        (fun t ht => by
          rw [uIcc_of_le (hab' s)] at ht
          simpa [hΦ_main s t ht] using hΦ1 t)
        (hM₃_bd s)
        (by simpa [hord1, hord2] using hg_int s)
        hphase_s
      refine happrox.trans ?_
      have hamp2 : amp s ≤ 2 := by linarith only [(hamp_bd s).2, hC₁δ]
      exact mul_le_mul_of_nonneg_right hamp2 hEsp_nn
    have hmain_sum_bd : |∑ h ∈ H_int, (α h s_k / Real.sqrt (N : ℝ)) *
        (∑ i : Fin r, c i * e (zdot (a i) (y_kh h))).re| ≤
        (1 + δ) * (1 + δ) / (2 * Real.sqrt (N : ℝ)) := by
      have hε1 : ε₀ ≤ 1 := by linarith only [hε_δ, hδ_small]
      calc |∑ h ∈ H_int, (α h s_k / Real.sqrt (N : ℝ)) *
              (∑ i : Fin r, c i * e (zdot (a i) (y_kh h))).re|
          ≤ ∑ h ∈ H_int, |(α h s_k / Real.sqrt (N : ℝ)) *
              (∑ i : Fin r, c i * e (zdot (a i) (y_kh h))).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ h ∈ H_int, (α h s_k / Real.sqrt (N : ℝ)) * ((1 + δ) / 2) := by
            refine Finset.sum_le_sum fun h _ => ?_
            have hαnn : 0 ≤ α h s_k / Real.sqrt (N : ℝ) :=
              div_nonneg (lt_of_lt_of_le hε0 (blockAlpha_mem δ hε0 hε1 h s_k).1).le (Real.sqrt_nonneg _)
            rw [abs_mul, abs_of_nonneg hαnn]
            exact mul_le_mul_of_nonneg_left (by linarith only [hsup (y_kh h)]) hαnn
        _ = (∑ h ∈ H_int, α h s_k) * ((1 + δ) / (2 * Real.sqrt (N : ℝ))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun h _ => by ring
        _ ≤ (1 + ε₀) * ((1 + δ) / (2 * Real.sqrt (N : ℝ))) := by
            have hact : ∑ h ∈ H_int, α h s_k ≤ 1 + ε₀ :=
              sum_blockAlpha_active_le hδ0 (by linarith only [hδ_small]) hε0 hε1 hH s_k H_int
                fun h hh => by
                  have hm := (Finset.mem_filter.mp hh).2
                  dsimp only [sLo, sHi, Δ, W] at hm
                  exact ⟨by linarith only [hm.1, hρ], by linarith only [hm.2, hρ]⟩
            exact mul_le_mul_of_nonneg_right hact (by positivity)
        _ ≤ (1 + δ) * ((1 + δ) / (2 * Real.sqrt (N : ℝ))) := by
            exact mul_le_mul_of_nonneg_right (by linarith only [hε_δ, hδ0]) (by positivity)
        _ = (1 + δ) * (1 + δ) / (2 * Real.sqrt (N : ℝ)) := by ring
    have hdiff_sum : |(∑ h ∈ H_int, (mainBlk h).re) -
        ∑ h ∈ H_int, (α h s_k / Real.sqrt (N : ℝ)) *
          (∑ i : Fin r, c i * e (zdot (a i) (y_kh h))).re| ≤
        ∑ h ∈ H_int, ∑ _i : Fin r, 2 * E_sp := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hper_h)
    have htri := abs_add_le
      ((∑ h ∈ H_int, (mainBlk h).re) -
        ∑ h ∈ H_int, (α h s_k / Real.sqrt (N : ℝ)) *
          (∑ i : Fin r, c i * e (zdot (a i) (y_kh h))).re)
      (∑ h ∈ H_int, (α h s_k / Real.sqrt (N : ℝ)) *
        (∑ i : Fin r, c i * e (zdot (a i) (y_kh h))).re)
    rw [sub_add_cancel] at htri
    linarith only [htri, hdiff_sum, hmain_sum_bd]
  -- Bound 2: Near-endpoint blocks `H_end`.
  have hEnd_bd : |∑ h ∈ H_end, (mainBlk h).re| ≤
      0.32 * Real.sqrt δ / Real.sqrt (N : ℝ) + ∑ h ∈ H_end, ∑ _i : Fin r, 2 * E_far := by
    have hε1 : ε₀ ≤ 1 := by linarith only [hε_δ, hδ_small]
    have hper_h : ∀ h ∈ H_end, |(mainBlk h).re| ≤
        ∑ _i : Fin r, (16 * ε₀ / Real.sqrt (N : ℝ) + 2 * E_far) := by
      intro h hh
      dsimp only [mainBlk]
      rw [Complex.re_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      let s : Fin (r * H) := ord.symm (i, h)
      have hord_s : ord s = (i, h) := ord.apply_symm_apply (i, h)
      have hord1 : (ord s).1 = i := by rw [hord_s]
      have hord2 : (ord s).2 = h := by rw [hord_s]
      have hσ : κ s * σ_v i = 1 ∨ κ s * σ_v i = -1 := by
        rcases hκ_pm s with h1 | h1 <;> rcases hσv_pm i with h2 | h2 <;> rw [h1, h2] <;> norm_num
      have hnear : (|s_k - (sLo h - Δ)| ≤ ρ_end ∧
            ∀ u ∈ Icc (sLo h - Δ) (sLo h - Δ + 2 * ρ_end), α h u ≤ 2 * ε₀) ∨
          (|s_k - (sHi h + Δ)| ≤ ρ_end ∧
            ∀ u ∈ Icc (sHi h + Δ - 2 * ρ_end) (sHi h + Δ), α h u ≤ 2 * ε₀) := by
        rcases (Finset.mem_filter.mp hh).2.1 with hL | hR
        · left
          refine ⟨hL, fun u hu => hα_end h u (Or.inl ?_)⟩
          dsimp only [sLo, Δ, W] at hu
          rw [abs_le]; exact ⟨by linarith only [hu.1, hρ], by linarith only [hu.2]⟩
        · right
          refine ⟨hR, fun u hu => hα_end h u (Or.inr ?_)⟩
          dsimp only [sHi, Δ, W] at hu
          rw [abs_le]; exact ⟨by linarith only [hu.1], by linarith only [hu.2, hρ]⟩
      have hu_gap : 2 * ρ_end < (sHi h + Δ) - (sLo h - Δ) := by
        have hsub : (sHi h + Δ) - (sLo h - Δ) = W + 2 * Δ := by dsimp only [sHi, sLo]; ring
        rw [hsub]
        have hΔW : Δ < W := by dsimp only [Δ]; nlinarith only [hδ_small, hW]
        linarith only [hρ_Δ, hΔW, hΔ]
      have hbd_s := main_interval_endpoint_bound
        (a' := a' s) (b' := b' s) (uLo := sLo h - Δ) (uHi := sHi h + Δ)
        (s_k := s_k) (N := (N : ℝ)) (ρ_end := ρ_end) (w := w i) (ε₀ := ε₀)
        (amp := amp s) (σ := κ s * σ_v i)
        (g := g s) (f := f s) (α := α h) (Φ := Φ) (A := A)
        hN_pos hρ (hw_pos i) hε0 (by linarith only [(hamp_bd s).1]) hσ hu_gap
        (hfg s) ((hf_cd s).of_le (by norm_num))
        (fun t => by simpa [hord1, hord2] using hf_deriv s t)
        (fun u => lt_of_lt_of_le hε0 (blockAlpha_mem δ hε0 hε1 h u).1)
        (by simpa [hord1, hord2, sLo, sHi, Δ, W] using hend s)
        (hab' s)
        (by simpa [hord2, sLo, sHi, Δ, W] using hf_range s)
        (hA_amp s)
        (fun t ht => by
          rw [uIcc_of_le (hab' s)] at ht
          simpa [hΦ_main s t ht] using hΦ1 t)
        hnear
      have hamp2 : amp s ≤ 2 := by linarith only [(hamp_bd s).2, hC₁δ]
      have hsqw : Real.sqrt (w i) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hw_lt1 i).le
      have h1 : amp s * (8 * Real.sqrt (w i) * ε₀ / Real.sqrt (N : ℝ) + E_far) ≤
          2 * (8 * 1 * ε₀ / Real.sqrt (N : ℝ) + E_far) := by
        have hinner : 8 * Real.sqrt (w i) * ε₀ / Real.sqrt (N : ℝ) + E_far ≤
            8 * 1 * ε₀ / Real.sqrt (N : ℝ) + E_far := by
          gcongr
        refine mul_le_mul hamp2 hinner (by positivity) (by norm_num)
      have h2 : 2 * (8 * 1 * ε₀ / Real.sqrt (N : ℝ) + E_far) =
          16 * ε₀ / Real.sqrt (N : ℝ) + 2 * E_far := by ring
      exact ((Complex.abs_re_le_norm _).trans hbd_s).trans (by linarith only [h1, h2])
    calc |∑ h ∈ H_end, (mainBlk h).re|
        ≤ ∑ h ∈ H_end, |(mainBlk h).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ H_end, ∑ _i : Fin r, (16 * ε₀ / Real.sqrt (N : ℝ) + 2 * E_far) :=
          Finset.sum_le_sum hper_h
      _ = (∑ _h ∈ H_end, ∑ _i : Fin r, (16 * ε₀ / Real.sqrt (N : ℝ))) +
          ∑ h ∈ H_end, ∑ _i : Fin r, 2 * E_far := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib
      _ ≤ 0.32 * Real.sqrt δ / Real.sqrt (N : ℝ) + ∑ h ∈ H_end, ∑ _i : Fin r, 2 * E_far := by
          gcongr
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcard2 : (H_end.card : ℝ) ≤ 2 := by exact_mod_cast hH_end_card
          have hrε : (r : ℝ) * ε₀ ≤ Real.sqrt δ / 100 := by
            by_cases hr0 : r = 0
            · subst hr0; simp; positivity
            · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
              have h1 := mul_le_mul_of_nonneg_left hε_r hr_pos.le
              have h2 : (r : ℝ) * (Real.sqrt δ / (100 * (r : ℝ))) = Real.sqrt δ / 100 := by
                field_simp [hr_pos.ne']
              linarith only [h1, h2]
          have h3 : (H_end.card : ℝ) * ((r : ℝ) * (16 * ε₀ / Real.sqrt (N : ℝ))) =
              (H_end.card : ℝ) * (16 * ((r : ℝ) * ε₀) / Real.sqrt (N : ℝ)) := by ring
          rw [h3]
          calc (H_end.card : ℝ) * (16 * ((r : ℝ) * ε₀) / Real.sqrt (N : ℝ))
              ≤ 2 * (16 * (Real.sqrt δ / 100) / Real.sqrt (N : ℝ)) := by
                refine mul_le_mul hcard2 ?_ (by positivity) (by norm_num)
                gcongr
            _ = 0.32 * Real.sqrt δ / Real.sqrt (N : ℝ) := by ring
  -- Bound 3: Far blocks `H_far`.
  have hFar_bd : |∑ h ∈ H_far, (mainBlk h).re| ≤ ∑ h ∈ H_far, ∑ _i : Fin r, 2 * E_far := by
    have hε1 : ε₀ ≤ 1 := by linarith only [hε_δ, hδ_small]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh => ?_)
    dsimp only [mainBlk]
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    let s : Fin (r * H) := ord.symm (i, h)
    have hord_s : ord s = (i, h) := ord.apply_symm_apply (i, h)
    have hord1 : (ord s).1 = i := by rw [hord_s]
    have hord2 : (ord s).2 = h := by rw [hord_s]
    have hσ : κ s * σ_v i = 1 ∨ κ s * σ_v i = -1 := by
      rcases hκ_pm s with h1 | h1 <;> rcases hσv_pm i with h2 | h2 <;> rw [h1, h2] <;> norm_num
    have hfar : s_k ≤ sLo h - Δ - ρ_end ∨ sHi h + Δ + ρ_end ≤ s_k := by
      have hnot_int : ¬ (sLo h - Δ + ρ_end ≤ s_k ∧ s_k ≤ sHi h + Δ - ρ_end) := fun h1 =>
        (Finset.mem_filter.mp hh).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ h, h1⟩)
      have hnot_end : ¬ (|s_k - (sLo h - Δ)| ≤ ρ_end ∨ |s_k - (sHi h + Δ)| ≤ ρ_end) := fun h1 =>
        (Finset.mem_filter.mp hh).2.2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ h, h1, (Finset.mem_filter.mp hh).2.1⟩)
      push Not at hnot_end
      rcases le_or_gt (sLo h - Δ + ρ_end) s_k with hge | hlt
      · have hgt : sHi h + Δ - ρ_end < s_k := not_le.mp fun hle => hnot_int ⟨hge, hle⟩
        have hgt2 : ρ_end < |s_k - (sHi h + Δ)| := hnot_end.2
        rcases lt_or_ge (s_k - (sHi h + Δ)) 0 with hneg | hpos
        · rw [abs_of_neg hneg] at hgt2; linarith only [hgt, hgt2]
        · rw [abs_of_nonneg hpos] at hgt2; exact Or.inr (by linarith only [hgt2])
      · have hgt1 : ρ_end < |s_k - (sLo h - Δ)| := hnot_end.1
        rcases lt_or_ge (s_k - (sLo h - Δ)) 0 with hneg | hpos
        · rw [abs_of_neg hneg] at hgt1; exact Or.inl (by linarith only [hgt1])
        · rw [abs_of_nonneg hpos] at hgt1; linarith only [hlt, hgt1]
    have hbd_s := main_interval_far_bound
      (a' := a' s) (b' := b' s) (uLo := sLo h - Δ) (uHi := sHi h + Δ)
      (s_k := s_k) (N := (N : ℝ)) (ρ_end := ρ_end) (w := w i)
      (amp := amp s) (σ := κ s * σ_v i)
      (f := f s) (α := α h) (Φ := Φ) (A := A)
      hN_pos hρ (hw_pos i) (by linarith only [(hamp_bd s).1]) hσ (hab' s)
      ((hf_cd s).of_le (by norm_num))
      (fun t => by simpa [hord1, hord2] using hf_deriv s t)
      (fun u => lt_of_lt_of_le hε0 (blockAlpha_mem δ hε0 hε1 h u).1)
      (by simpa [hord2, sLo, sHi, Δ, W] using hf_range s)
      (hA_amp s)
      (fun t ht => by
        rw [uIcc_of_le (hab' s)] at ht
        simpa [hΦ_main s t ht] using hΦ1 t)
      hfar
    have hamp2 : amp s ≤ 2 := by linarith only [(hamp_bd s).2, hC₁δ]
    exact ((Complex.abs_re_le_norm _).trans hbd_s).trans (mul_le_mul_of_nonneg_right hamp2 hEfar_nn)
  -- Sum the `O(N^{-3/5}) + O(N^{-1})` block errors over `H_int, H_end, H_far`.
  have hblk_err :
      (∑ h ∈ H_int, ∑ _i : Fin r, 2 * E_sp) +
      (∑ h ∈ H_end, ∑ _i : Fin r, 2 * E_far) +
      (∑ h ∈ H_far, ∑ _i : Fin r, 2 * E_far) ≤
      2 * ((r * H : ℕ) : ℝ) * (E_sp + E_far) := by
    have h1 : ∑ h ∈ H_int, ∑ _i : Fin r, 2 * E_sp ≤
        ∑ _h : Fin H, ∑ _i : Fin r, 2 * E_sp :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => by positivity
    have h2 : (∑ h ∈ H_end, ∑ _i : Fin r, 2 * E_far) +
        (∑ h ∈ H_far, ∑ _i : Fin r, 2 * E_far) ≤
        ∑ _h : Fin H, ∑ _i : Fin r, 2 * E_far := by
      have hdisj : Disjoint H_end H_far := Finset.disjoint_left.mpr fun h he hf =>
        (Finset.mem_filter.mp hf).2.2 he
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => by positivity
    have h3 : (∑ _h : Fin H, ∑ _i : Fin r, 2 * E_sp) +
        (∑ _h : Fin H, ∑ _i : Fin r, 2 * E_far) =
        2 * ((r * H : ℕ) : ℝ) * (E_sp + E_far) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring
    linarith
  -- Combine all parts for `|b_k|`.
  have hbk_abs : |b_k| ≤
      2 * ((1 + δ) * (1 + δ) / (2 * Real.sqrt (N : ℝ)) +
        0.32 * Real.sqrt δ / Real.sqrt (N : ℝ) +
        24 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt (N : ℝ) +
        (2 * ((r * H : ℕ) : ℝ) * (E_sp + E_far) +
         ((r * H + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * (N : ℝ))) +
         8 * ((r * H + 1 : ℕ) : ℝ) * τ)) := by
    rw [hb_eq', hsplit, hmain_reindex, Complex.add_re, Complex.add_re, hblk_split, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri1 := abs_add_le
      (((∑ h ∈ H_int, (mainBlk h).re) + (∑ h ∈ H_end, (mainBlk h).re) +
        (∑ h ∈ H_far, (mainBlk h).re)) +
       (∑ j : Fin (r * H + 1), ∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ), F t).re)
      (∑ j : Fin (r * H + 1), ((∫ t in (gapL j)..(gapL j + 2 * τ), F t) +
        (∫ t in (gapR j - 2 * τ)..(gapR j), F t))).re
    have htri2 := abs_add_le
      ((∑ h ∈ H_int, (mainBlk h).re) + (∑ h ∈ H_end, (mainBlk h).re) +
        (∑ h ∈ H_far, (mainBlk h).re))
      (∑ j : Fin (r * H + 1), ∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ), F t).re
    have htri3 := abs_add_le
      ((∑ h ∈ H_int, (mainBlk h).re) + (∑ h ∈ H_end, (mainBlk h).re))
      (∑ h ∈ H_far, (mainBlk h).re)
    have htri4 := abs_add_le (∑ h ∈ H_int, (mainBlk h).re) (∑ h ∈ H_end, (mainBlk h).re)
    have hgap_re : |(∑ j : Fin (r * H + 1), ∫ t in (gapL j + 2 * τ)..(gapR j - 2 * τ), F t).re| ≤
        24 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt (N : ℝ) +
        ((r * H + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * (N : ℝ))) :=
      (Complex.abs_re_le_norm _).trans hgap_bd
    have hsliv_re : |(∑ j : Fin (r * H + 1), ((∫ t in (gapL j)..(gapL j + 2 * τ), F t) +
        (∫ t in (gapR j - 2 * τ)..(gapR j), F t))).re| ≤ 8 * ((r * H + 1 : ℕ) : ℝ) * τ :=
      (Complex.abs_re_le_norm _).trans hsliv_bd
    linarith
  -- Multiply by `√N` and conclude `≤ 1 + C₂ * √δ`.
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hmul := mul_le_mul_of_nonneg_left hbk_abs hsqN_pos.le
  have hsimp : Real.sqrt (N : ℝ) *
      (2 * ((1 + δ) * (1 + δ) / (2 * Real.sqrt (N : ℝ)) +
        0.32 * Real.sqrt δ / Real.sqrt (N : ℝ) +
        24 * Real.sqrt ((C₁ + 5) * δ) / Real.sqrt (N : ℝ) +
        (2 * ((r * H : ℕ) : ℝ) * (E_sp + E_far) +
         ((r * H + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * (N : ℝ))) +
         8 * ((r * H + 1 : ℕ) : ℝ) * τ))) =
      (1 + δ) * (1 + δ) + 0.64 * Real.sqrt δ + 48 * Real.sqrt ((C₁ + 5) * δ) +
      2 * Real.sqrt (N : ℝ) *
        (2 * ((r * H : ℕ) : ℝ) * (E_sp + E_far) +
         ((r * H + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * (N : ℝ))) +
         8 * ((r * H + 1 : ℕ) : ℝ) * τ) := by
    field_simp [hsqN_pos.ne']
    ring
  rw [hsimp] at hmul
  have hsq_split : Real.sqrt ((C₁ + 5) * δ) = Real.sqrt (C₁ + 5) * Real.sqrt δ :=
    Real.sqrt_mul (by linarith) δ
  have hδ_le_sq : δ ≤ Real.sqrt δ := by
    have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0.le
    have hle1 : Real.sqrt δ ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hδ_small])
    nlinarith only [hsq, hle1, Real.sqrt_nonneg δ]
  have h1δ2 : (1 + δ) * (1 + δ) ≤ 1 + 3 * Real.sqrt δ := by
    nlinarith only [hδ0, hδ_small, hδ_le_sq]
  have hfinal : (1 + δ) * (1 + δ) + 0.64 * Real.sqrt δ + 48 * Real.sqrt ((C₁ + 5) * δ) +
      Real.sqrt δ ≤ 1 + C₂ * Real.sqrt δ := by
    rw [hsq_split]
    have hcoef : 3 + 0.64 + 48 * Real.sqrt (C₁ + 5) + 1 ≤ C₂ := by
      linarith only [hC₂_ge, Real.sqrt_nonneg (C₁ + 5)]
    have hnn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
    nlinarith only [h1δ2, hcoef, hnn]
  have herr' : 2 * Real.sqrt (N : ℝ) *
      (2 * ((r * H : ℕ) : ℝ) * (E_sp + E_far) +
       ((r * H + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * (N : ℝ))) +
       8 * ((r * H + 1 : ℕ) : ℝ) * τ) ≤ Real.sqrt δ := by
    simpa [E_sp, E_far, add_assoc] using herr_small
  linarith

/-- Bundled fixed (`N`-independent) wave geometry, intervals, gaps, amplitude, and `C^4` bounds. -/
structure H4FixedData (r m H : ℕ) (C₁ δ : ℝ)
    (a : Fin r → Fin m → ℤ) (c : Fin r → ℂ) (v : Fin m → ℝ) (θ : Fin H → Fin m → ℝ) where
  w : Fin r → ℝ
  σ_v : Fin r → ℝ
  γ : Fin r → ℝ
  hw_pos : ∀ i, 0 < w i
  hw_lt1 : ∀ i, w i < 1
  hσv_pm : ∀ i, σ_v i = 1 ∨ σ_v i = -1
  hσv_eq : ∀ i, σ_v i * w i = zdot (a i) v
  hc_polar : ∀ i, c i = (‖c i‖ : ℂ) * e (γ i)
  ord : Fin (r * H) ≃ Fin r × Fin H
  p : Fin (r * H) → ℝ
  κ : Fin (r * H) → ℝ
  hκ_pm : ∀ s, κ s = 1 ∨ κ s = -1
  hκ_rep : ∀ s, ∃ q : ℤ, p s = κ s * zdot (a (ord s).1) (θ (ord s).2) + (q : ℝ)
  amp : Fin (r * H) → ℝ
  hamp_eq : ∀ s, amp s = ‖c (ord s).1‖ / Real.sqrt (w (ord s).1)
  hamp_bd : ∀ s, 1 ≤ amp s ∧ amp s ≤ 1 + C₁ * δ
  ε₀ : ℝ
  hε0 : 0 < ε₀
  hε_r : ε₀ ≤ Real.sqrt δ / (100 * (r : ℝ))
  hε_δ : ε₀ ≤ δ / 10
  g : Fin (r * H) → ℝ → ℝ
  f : Fin (r * H) → ℝ → ℝ
  hg_def : ∀ s u,
    let W := (1 - 4 * δ) / (H : ℝ)
    let sMid := 2 * δ + (((ord s).2.val : ℝ) + 1 / 2) * W
    g s u = p s + (κ s * σ_v (ord s).1 * w (ord s).1) *
      ∫ ξ in sMid..u, (blockAlpha δ ε₀ H (ord s).2 ξ) ^ 2
  hg_deriv : ∀ s u, HasDerivAt (g s)
    (κ s * σ_v (ord s).1 * w (ord s).1 * (blockAlpha δ ε₀ H (ord s).2 u) ^ 2) u
  hfg : ∀ s x, f s (g s x) = x
  hf_cd : ∀ s, ContDiff ℝ 4 (f s)
  hf_deriv : ∀ s t, HasDerivAt (f s)
    ((κ s * σ_v (ord s).1) / (w (ord s).1 * (blockAlpha δ ε₀ H (ord s).2 (f s t)) ^ 2)) t
  a' : Fin (r * H) → ℝ
  b' : Fin (r * H) → ℝ
  ha'_pos : ∀ s, 0 < a' s
  hb'_half : ∀ s, b' s < 1 / 2
  hab'_lt : ∀ s, a' s < b' s
  hp_in : ∀ s, p s ∈ Icc (a' s) (b' s)
  hab'_sep : ∀ s₁ s₂ : Fin (r * H), s₁.val < s₂.val → b' s₁ < a' s₂
  hend : ∀ s,
    let W := (1 - 4 * δ) / (H : ℝ)
    let Δ := (δ / 4) * W
    let sLo := 2 * δ + ((ord s).2.val : ℝ) * W
    let sHi := 2 * δ + (((ord s).2.val : ℝ) + 1) * W
    (a' s = g s (sLo - Δ) ∧ b' s = g s (sHi + Δ) ∧ κ s * σ_v (ord s).1 = 1) ∨
    (a' s = g s (sHi + Δ) ∧ b' s = g s (sLo - Δ) ∧ κ s * σ_v (ord s).1 = -1)
  hf_range : ∀ s, ∀ t ∈ Icc (a' s) (b' s),
    let W := (1 - 4 * δ) / (H : ℝ)
    let Δ := (δ / 4) * W
    let sLo := 2 * δ + ((ord s).2.val : ℝ) * W
    let sHi := 2 * δ + (((ord s).2.val : ℝ) + 1) * W
    f s t ∈ Icc (sLo - Δ) (sHi + Δ)
  gapL : Fin (r * H + 1) → ℝ
  gapR : Fin (r * H + 1) → ℝ
  hgap0 : gapL 0 = 0
  hgap_end : gapR ⟨r * H, Nat.lt_succ_self (r * H)⟩ = 1 / 2
  hgapR_eq : ∀ s : Fin (r * H), gapR s.castSucc = a' s
  hgapL_eq : ∀ s : Fin (r * H), gapL s.succ = b' s
  hgap_pos : ∀ j : Fin (r * H + 1), gapL j < gapR j
  hgap_order : ∀ s : Fin (r * H), gapR s.castSucc < p s ∧ p s < gapL s.succ
  hgap_mono : ∀ j₁ j₂ : Fin (r * H + 1), j₁.val < j₂.val → gapR j₁ < gapL j₂
  L_gap : ℝ
  hLgap_pos : 0 < L_gap
  hslope_ge : 1 / ((C₁ + 5) * δ) ≤ (1 - 4 * δ) / L_gap
  uL : Fin (r * H + 1) → ℝ
  uR : Fin (r * H + 1) → ℝ
  qGap : Fin (r * H + 1) → ℝ → ℝ
  hq_def : ∀ j t, qGap j t = uL j + ((1 - 4 * δ) / L_gap) * (t - gapL j)
  hq_cd : ∀ j, ContDiff ℝ 4 (qGap j)
  huL0 : uL 0 = 2 * δ
  huR_end : uR ⟨r * H, Nat.lt_succ_self (r * H)⟩ = 1 - 2 * δ
  hu_adj : ∀ s : Fin (r * H), uR s.castSucc = uL s.succ
  hq_range_u : ∀ j, ∀ t ∈ Icc (gapL j) (gapR j), uL j ≤ qGap j t ∧ qGap j t ≤ uR j
  hq_range_δ : ∀ j, ∀ t ∈ Icc (gapL j) (gapR j), δ ≤ qGap j t ∧ qGap j t ≤ 1 - δ
  ℓ_min : ℝ
  hℓ_min_pos : 0 < ℓ_min
  hℓ_min_le : ∀ j : Fin (r * H + 1), ℓ_min ≤ gapR j - gapL j
  c_gap : ℝ
  hc_gap_pos : 0 < c_gap
  hu_len : ∀ j : Fin (r * H + 1), 4 * c_gap ≤ uR j - uL j
  A : ℝ → ℝ
  C_A : ℝ
  hCA1 : 1 ≤ C_A
  hA_cd : ContDiff ℝ 4 A
  hA_per : Function.Periodic A 1
  hA_symm : ∀ t, A (1 - t) = A t
  hA_bounds : ∀ t, 1 ≤ A t ∧ A t ≤ 1 + C₁ * δ
  hA_amp : ∀ s, ∀ t ∈ Icc (a' s) (b' s), A t = amp s
  hA_deriv_bd : ∀ t, ∀ j ≤ 4, |iteratedDeriv j A t| ≤ C_A
  hA_tv_all : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / 2 →
    (∀ s : Fin (r * H), y ≤ a' s ∨ b' s ≤ x) →
    |A y| + ∫ t in x..y, |deriv A t| ≤ 1 + 3 * C₁ * δ
  ρ_end : ℝ
  hρ_end0 : 0 < ρ_end
  hρ_end_Δ : ρ_end < (δ / 4) * ((1 - 4 * δ) / (H : ℝ)) / 4
  hα_end : ∀ h : Fin H, ∀ u : ℝ,
    let W := (1 - 4 * δ) / (H : ℝ)
    let Δ := (δ / 4) * W
    let sLo := 2 * δ + (h.val : ℝ) * W
    let sHi := 2 * δ + ((h.val : ℝ) + 1) * W
    (|u - (sLo - Δ)| ≤ 2 * ρ_end ∨ |u - (sHi + Δ)| ≤ 2 * ρ_end) →
      blockAlpha δ ε₀ H h u ≤ 2 * ε₀
  d_end : ℝ
  hd_end_pos : 0 < d_end
  hd_end_prop : ∀ s : Fin (r * H), ∀ u : ℝ,
    let W := (1 - 4 * δ) / (H : ℝ)
    let Δ := (δ / 4) * W
    let sLo := 2 * δ + ((ord s).2.val : ℝ) * W
    let sHi := 2 * δ + (((ord s).2.val : ℝ) + 1) * W
    sLo - Δ + ρ_end ≤ u → u ≤ sHi + Δ - ρ_end →
      a' s + d_end ≤ g s u ∧ g s u ≤ b' s - d_end
  C_chi : ℝ
  hCchi1 : 1 ≤ C_chi
  hchi_bd : ∀ u, ∀ j ≤ 4, |iteratedDeriv j chi u| ≤ C_chi
  C_piece : ℝ
  hCpiece1 : 1 ≤ C_piece
  hf_bd : ∀ s, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ j ≤ 4, |iteratedDeriv j (f s) t| ≤ C_piece
  hq_bd : ∀ j, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ k ≤ 4, |iteratedDeriv k (qGap j) t| ≤ C_piece
  hu_bd : |uL 0| ≤ C_piece ∧ |uR ⟨r * H, Nat.lt_succ_self (r * H)⟩| ≤ C_piece

/-- Construct the `N`-independent wave geometry and smooth amplitude from the `H4` hypotheses. -/
lemma build_h4_fixed_data {r m H : ℕ} {C₁ δ : ℝ}
    (hC₁ : 0 < C₁) (hδ0 : 0 < δ) (hδ_100 : δ < 1 / 100) (hC₁δ : C₁ * δ < 1 / 100)
    (hr2 : 2 ≤ r) (hH : 1 ≤ H)
    (a : Fin r → Fin m → ℤ) (c : Fin r → ℂ) (v : Fin m → ℝ) (θ : Fin H → Fin m → ℝ)
    (hw_pos_raw : ∀ i, 0 < |zdot (a i) v|)
    (hsum_lo : 1 - C₁ * δ ≤ 2 * ∑ i, |zdot (a i) v|)
    (hsum_hi : 2 * ∑ i, |zdot (a i) v| < 1)
    (hamp_raw : ∀ i, 1 ≤ ‖c i‖ / Real.sqrt |zdot (a i) v| ∧
      ‖c i‖ / Real.sqrt |zdot (a i) v| ≤ 1 + C₁ * δ)
    (hpack_raw : ∀ e₁ e₂ : Bool, ∀ i j : Fin r, ∀ h s : Fin H, (e₁, i, h) ≠ (e₂, j, s) →
      ∀ q : ℤ, (|zdot (a i) v| + |zdot (a j) v|) / (2 * (H : ℝ)) <
        |(if e₁ then (1 : ℝ) else -1) * zdot (a i) (θ h) -
         (if e₂ then (1 : ℝ) else -1) * zdot (a j) (θ s) - (q : ℝ)|) :
    Nonempty (H4FixedData r m H C₁ δ a c v θ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let M₀ : ℕ := r * H
  have hM₀ : 1 ≤ M₀ := Nat.mul_pos (by omega) (by omega)
  let w : Fin r → ℝ := fun i => |zdot (a i) v|
  have hw_pos : ∀ i, 0 < w i := hw_pos_raw
  have hw_lt1 : ∀ i, w i < 1 := by
    intro i
    have h1 : w i ≤ ∑ j : Fin r, w j :=
      Finset.single_le_sum (fun j _ => (hw_pos j).le) (Finset.mem_univ i)
    have h2 : 2 * ∑ j : Fin r, w j < 1 := hsum_hi
    linarith only [h1, h2, hw_pos i]
  let σ_v : Fin r → ℝ := fun i => if 0 < zdot (a i) v then 1 else -1
  have hσv_pm : ∀ i, σ_v i = 1 ∨ σ_v i = -1 := fun i => by dsimp only [σ_v]; split_ifs <;> simp
  have hσv_eq : ∀ i, σ_v i * w i = zdot (a i) v := by
    intro i; dsimp only [σ_v, w]
    split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · have hne : zdot (a i) v ≠ 0 := abs_pos.mp (hw_pos i)
      have hlt : zdot (a i) v < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
      rw [abs_of_neg hlt]; ring
  let γ : Fin r → ℝ := fun i => Complex.arg (c i) / (2 * Real.pi)
  have hc_polar : ∀ i, c i = (‖c i‖ : ℂ) * e (γ i) := by
    intro i
    have he : e (γ i) = Complex.exp (Complex.arg (c i) * Complex.I) := by
      rw [e_def]; congr 1
      dsimp only [γ]
      have h1 : 2 * Real.pi * (Complex.arg (c i) / (2 * Real.pi)) = Complex.arg (c i) :=
        mul_div_cancel₀ _ (by positivity)
      rw [h1]
    rw [he]
    exact (Complex.norm_mul_exp_arg_mul_I (c i)).symm
  obtain ⟨ord, p, κ, hκ_pm, hκ_rep, hp_lo, hp_hi, hp_sep⟩ :=
    canonical_interval_packing hH a v θ hw_pos hpack_raw
  let σ : Fin M₀ → ℝ := fun s => κ s * σ_v (ord s).1
  have hσ_pm : ∀ s, σ s = 1 ∨ σ s = -1 := fun s => by
    rcases hκ_pm s with h1 | h1 <;> rcases hσv_pm (ord s).1 with h2 | h2 <;>
      dsimp only [σ] <;> rw [h1, h2] <;> norm_num
  have hσ2 : ∀ s, σ s * σ s = 1 := fun s => by rcases hσ_pm s with h | h <;> rw [h] <;> norm_num
  let amp : Fin M₀ → ℝ := fun s => ‖c (ord s).1‖ / Real.sqrt (w (ord s).1)
  have hamp_bd : ∀ s, 1 ≤ amp s ∧ amp s ≤ 1 + C₁ * δ := fun s => hamp_raw (ord s).1
  set W : ℝ := (1 - 4 * δ) / (H : ℝ)
  set Δ : ℝ := (δ / 4) * W
  set ε₀ : ℝ := min (Real.sqrt δ / (100 * (r : ℝ))) (δ / 10)
  have hW : 0 < W := div_pos (by linarith only [hδ_100]) hH_pos
  have hΔ : 0 < Δ := mul_pos (by linarith only [hδ0]) hW
  have hε0 : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hε_r : ε₀ ≤ Real.sqrt δ / (100 * (r : ℝ)) := min_le_left _ _
  have hε_δ : ε₀ ≤ δ / 10 := min_le_right _ _
  have hε1 : ε₀ ≤ 1 := by linarith only [hε_δ, hδ_100]
  let sLo : Fin H → ℝ := fun h => 2 * δ + (h.val : ℝ) * W
  let sHi : Fin H → ℝ := fun h => 2 * δ + ((h.val : ℝ) + 1) * W
  let sMid : Fin H → ℝ := fun h => 2 * δ + ((h.val : ℝ) + 1 / 2) * W
  let α : Fin H → ℝ → ℝ := fun h => blockAlpha δ ε₀ H h
  let I_h : Fin H → ℝ := fun h => ∫ u in (sLo h - Δ)..(sHi h + Δ), (α h u) ^ 2
  have hIh_props : ∀ h : Fin H,
      (1 - 5 * δ) / (H : ℝ) ≤ I_h h ∧ I_h h ≤ (1 - 2 * δ) / (H : ℝ) ∧
      (∫ u in (sMid h)..(sHi h + Δ), (α h u) ^ 2) = (1 / 2 : ℝ) * I_h h ∧
      (∫ u in (sLo h - Δ)..(sMid h), (α h u) ^ 2) = (1 / 2 : ℝ) * I_h h :=
    fun h => blockAlpha_sq_integral_props hδ0 (by linarith only [hδ_100]) hε0 hε1 hH h
  let g : Fin M₀ → ℝ → ℝ := fun s u =>
    p s + (σ s * w (ord s).1) * ∫ ξ in (sMid (ord s).2)..u, (α (ord s).2 ξ) ^ 2
  have hg_deriv : ∀ s u, HasDerivAt (g s) (σ s * w (ord s).1 * (α (ord s).2 u) ^ 2) u := by
    intro s u
    have hα2 : Continuous (fun ξ => (α (ord s).2 ξ) ^ 2) :=
      ((contDiff_blockAlpha δ ε₀ H (ord s).2).continuous).pow 2
    have h1 := intervalIntegral.integral_hasDerivAt_right (hα2.intervalIntegrable (sMid (ord s).2) u)
      (hα2.stronglyMeasurableAtFilter volume (𝓝 u)) hα2.continuousAt
    have h2 := (h1.const_mul (σ s * w (ord s).1)).const_add (p s)
    exact h2.congr_deriv (by ring)
  have hex_f : ∀ s : Fin M₀, ∃ f_s : ℝ → ℝ,
      (∀ x, f_s (g s x) = x) ∧ (∀ y, g s (f_s y) = y) ∧ ContDiff ℝ 4 f_s ∧
      (∀ y, HasDerivAt f_s ((σ s) / (w (ord s).1 * (α (ord s).2 (f_s y)) ^ 2)) y) := by
    intro s
    have hcd4 : ContDiff ℝ 4 (fun u => σ s * w (ord s).1 * (α (ord s).2 u) ^ 2) :=
      contDiff_const.mul (((contDiff_blockAlpha δ ε₀ H (ord s).2).of_le (by norm_num)).pow 2)
    have hlo : ∀ u, w (ord s).1 * ε₀ ^ 2 ≤ σ s * (σ s * w (ord s).1 * (α (ord s).2 u) ^ 2) := by
      intro u
      rw [show σ s * (σ s * w (ord s).1 * (α (ord s).2 u) ^ 2) =
          (σ s * σ s) * (w (ord s).1 * (α (ord s).2 u) ^ 2) by ring, hσ2 s, one_mul]
      have hα := (blockAlpha_mem δ hε0 hε1 (ord s).2 u).1
      have hsq : ε₀ ^ 2 ≤ (α (ord s).2 u) ^ 2 := by nlinarith only [hε0, hα]
      exact mul_le_mul_of_nonneg_left hsq (hw_pos _).le
    obtain ⟨f_s, hfg_s, hgf_s, hcd_s, hderiv_s⟩ :=
      exists_global_inv_contDiff4 (hσ_pm s) (by have := hw_pos (ord s).1; positivity)
        (hg_deriv s) hcd4 hlo
    refine ⟨f_s, hfg_s, hgf_s, hcd_s, fun y => (hderiv_s y).congr_deriv ?_⟩
    rw [mul_assoc, mul_inv, div_eq_mul_inv]
    congr 1
    rcases hσ_pm s with h | h <;> rw [h] <;> norm_num
  choose f hfg hgf hf_cd hf_deriv using hex_f
  let hw' : Fin M₀ → ℝ := fun s => w (ord s).1 * (I_h (ord s).2 / 2)
  let a' : Fin M₀ → ℝ := fun s => p s - hw' s
  let b' : Fin M₀ → ℝ := fun s => p s + hw' s
  have hhw'_pos : ∀ s, 0 < hw' s := fun s => by
    have h1 := (hIh_props (ord s).2).1
    have h2 : 0 < I_h (ord s).2 := lt_of_lt_of_le (div_pos (by linarith only [hδ_100]) hH_pos) h1
    have h3 := hw_pos (ord s).1
    dsimp only [hw']; positivity
  have hhw'_lt : ∀ s, hw' s < w (ord s).1 / (2 * (H : ℝ)) := fun s => by
    have h1 := (hIh_props (ord s).2).2.1
    have h2 : I_h (ord s).2 / 2 < 1 / (2 * (H : ℝ)) := by
      have h3 : (1 - 2 * δ) / (H : ℝ) < 1 / (H : ℝ) :=
        div_lt_div_of_pos_right (by linarith only [hδ0]) hH_pos
      have h4 : I_h (ord s).2 < 1 / (H : ℝ) := lt_of_le_of_lt h1 h3
      have h5 : I_h (ord s).2 / 2 < (1 / (H : ℝ)) / 2 := div_lt_div_of_pos_right h4 (by norm_num)
      have h6 : (1 / (H : ℝ)) / 2 = 1 / (2 * (H : ℝ)) := by ring
      linarith only [h5, h6]
    have h3 := hw_pos (ord s).1
    dsimp only [hw']
    calc w (ord s).1 * (I_h (ord s).2 / 2) < w (ord s).1 * (1 / (2 * (H : ℝ))) :=
          mul_lt_mul_of_pos_left h2 h3
      _ = w (ord s).1 / (2 * (H : ℝ)) := by ring
  have ha'_pos : ∀ s, 0 < a' s := fun s => by dsimp only [a']; linarith only [hp_lo s, hhw'_lt s]
  have hb'_half : ∀ s, b' s < 1 / 2 := fun s => by dsimp only [b']; linarith only [hp_hi s, hhw'_lt s]
  have hab'_lt : ∀ s, a' s < b' s := fun s => by dsimp only [a', b']; linarith only [hhw'_pos s]
  have hp_in : ∀ s, p s ∈ Icc (a' s) (b' s) := fun s => by
    dsimp only [a', b']; exact ⟨by linarith only [hhw'_pos s], by linarith only [hhw'_pos s]⟩
  have hab'_sep : ∀ s₁ s₂ : Fin M₀, s₁.val < s₂.val → b' s₁ < a' s₂ := fun s₁ s₂ hlt => by
    dsimp only [a', b']; linarith only [hp_sep s₁ s₂ hlt, hhw'_lt s₁, hhw'_lt s₂]
  have hend : ∀ s,
      (a' s = g s (sLo (ord s).2 - Δ) ∧ b' s = g s (sHi (ord s).2 + Δ) ∧ σ s = 1) ∨
      (a' s = g s (sHi (ord s).2 + Δ) ∧ b' s = g s (sLo (ord s).2 - Δ) ∧ σ s = -1) := by
    intro s
    have hhi : g s (sHi (ord s).2 + Δ) = p s + σ s * hw' s := by
      dsimp only [g, hw']
      rw [(hIh_props (ord s).2).2.2.1]; ring
    have hlo : g s (sLo (ord s).2 - Δ) = p s - σ s * hw' s := by
      dsimp only [g, hw']
      rw [intervalIntegral.integral_symm, (hIh_props (ord s).2).2.2.2]; ring
    rcases hσ_pm s with h1 | h1
    · left; rw [hhi, hlo, h1]; dsimp only [a', b']; refine ⟨by ring, by ring, rfl⟩
    · right; rw [hhi, hlo, h1]; dsimp only [a', b']; refine ⟨by ring, by ring, rfl⟩
  have hf_range : ∀ s, ∀ t ∈ Icc (a' s) (b' s), f s t ∈ Icc (sLo (ord s).2 - Δ) (sHi (ord s).2 + Δ) := by
    intro s t ht
    rcases hend s with ⟨ha, hb, h1⟩ | ⟨ha, hb, h1⟩
    · have hmono : Monotone (f s) := monotone_of_deriv_nonneg ((hf_cd s).differentiable (by norm_num))
        fun u => by
          rw [(hf_deriv s u).deriv, h1]
          have hαp : 0 < α (ord s).2 (f s u) :=
            lt_of_lt_of_le hε0 (blockAlpha_mem δ hε0 hε1 (ord s).2 _).1
          have := hw_pos (ord s).1; positivity
      exact ⟨by simpa [ha, hfg s] using hmono ht.1, by simpa [hb, hfg s] using hmono ht.2⟩
    · have hanti : Antitone (f s) := antitone_of_deriv_nonpos ((hf_cd s).differentiable (by norm_num))
        fun u => by
          rw [(hf_deriv s u).deriv, h1]
          have hαp : 0 < α (ord s).2 (f s u) :=
            lt_of_lt_of_le hε0 (blockAlpha_mem δ hε0 hε1 (ord s).2 _).1
          have := hw_pos (ord s).1
          have hpos : 0 < 1 / (w (ord s).1 * (α (ord s).2 (f s u)) ^ 2) := by positivity
          have hneg : -1 / (w (ord s).1 * (α (ord s).2 (f s u)) ^ 2) =
              -(1 / (w (ord s).1 * (α (ord s).2 (f s u)) ^ 2)) := by ring
          linarith only [hpos, hneg]
      exact ⟨by simpa [hb, hfg s] using hanti ht.2, by simpa [ha, hfg s] using hanti ht.1⟩
  let gapL : Fin (M₀ + 1) → ℝ := fun j => if hj : j.val = 0 then 0 else b' ⟨j.val - 1, by omega⟩
  let gapR : Fin (M₀ + 1) → ℝ := fun j => if hj : j.val < M₀ then a' ⟨j.val, hj⟩ else 1 / 2
  have hgap0 : gapL 0 = 0 := by simp [gapL]
  have hgap_end : gapR ⟨M₀, Nat.lt_succ_self M₀⟩ = 1 / 2 := by simp [gapR]
  have hgapR_eq : ∀ s : Fin M₀, gapR s.castSucc = a' s := fun s => by
    dsimp only [gapR]; rw [dif_pos (show s.castSucc.val < M₀ from s.isLt)]
    exact congrArg a' (Fin.ext rfl)
  have hgapL_eq : ∀ s : Fin M₀, gapL s.succ = b' s := fun s => by
    dsimp only [gapL]; rw [dif_neg (by simp)]
    exact congrArg b' (Fin.ext (by simp))
  have hgap_pos : ∀ j : Fin (M₀ + 1), gapL j < gapR j := by
    intro j; dsimp only [gapL, gapR]
    split_ifs with h0 hlt
    · exact ha'_pos _
    · exfalso; omega
    · exact hab'_sep _ _ (by dsimp only; omega)
    · exact hb'_half _
  have hgap_order : ∀ s : Fin M₀, gapR s.castSucc < p s ∧ p s < gapL s.succ := fun s => by
    rw [hgapR_eq s, hgapL_eq s]; dsimp only [a', b']
    exact ⟨by linarith only [hhw'_pos s], by linarith only [hhw'_pos s]⟩
  have hgap_mono : ∀ j₁ j₂ : Fin (M₀ + 1), j₁.val < j₂.val → gapR j₁ < gapL j₂ := by
    intro j₁ j₂ hlt
    let s₁ : Fin M₀ := ⟨j₁.val, by omega⟩
    let s₂ : Fin M₀ := ⟨j₂.val - 1, by omega⟩
    have hr : gapR j₁ = a' s₁ := by
      have : j₁ = s₁.castSucc := Fin.ext rfl
      rw [this, hgapR_eq s₁]
    have hl : gapL j₂ = b' s₂ := by
      have : j₂ = s₂.succ := Fin.ext (by simp [s₂]; omega)
      rw [this, hgapL_eq s₂]
    rw [hr, hl]
    rcases eq_or_lt_of_le (show s₁.val ≤ s₂.val by dsimp only [s₁, s₂]; omega) with heq | hlt'
    · rw [Fin.ext heq]; exact hab'_lt s₂
    · exact lt_trans (hab'_lt s₁) (lt_trans (hab'_sep s₁ s₂ hlt') (hab'_lt s₂))
  let L_gap : ℝ := ∑ j : Fin (M₀ + 1), (gapR j - gapL j)
  have hLgap_sum : (∑ s : Fin M₀, (b' s - a' s)) + L_gap = 1 / 2 := by
    have hsp := integral_split_gaps_and_mains a' b' gapL gapR 0 hgap0 hgap_end hgapR_eq hgapL_eq
      (F := fun _ => (1 : ℂ)) continuous_const
    have hre := congrArg Complex.re hsp
    simp only [mul_zero, add_zero, sub_zero, intervalIntegral.integral_same, Finset.sum_const_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, Complex.add_re, Complex.re_sum,
      Complex.ofReal_re] at hre
    linarith only [hre]
  have hmain_len : ∑ s : Fin M₀, (b' s - a' s) = (∑ i : Fin r, w i) * (∑ h : Fin H, I_h h) := by
    have h1 : ∀ s : Fin M₀, b' s - a' s = w (ord s).1 * I_h (ord s).2 := fun s => by
      dsimp only [a', b', hw']; ring
    rw [Finset.sum_congr rfl fun s _ => h1 s, ← Equiv.sum_comp ord.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hLgap_bounds : δ ≤ L_gap ∧ L_gap ≤ (C₁ + 5) * δ / 2 := by
    have hIh_sum_lo : 1 - 5 * δ ≤ ∑ h : Fin H, I_h h := by
      have h1 : ∑ _h : Fin H, ((1 - 5 * δ) / (H : ℝ)) ≤ ∑ h : Fin H, I_h h :=
        Finset.sum_le_sum fun h _ => (hIh_props h).1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      rwa [mul_div_cancel₀ _ hH_pos.ne'] at h1
    have hIh_sum_hi : ∑ h : Fin H, I_h h ≤ 1 - 2 * δ := by
      have h1 : ∑ h : Fin H, I_h h ≤ ∑ _h : Fin H, ((1 - 2 * δ) / (H : ℝ)) :=
        Finset.sum_le_sum fun h _ => (hIh_props h).2.1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      rwa [mul_div_cancel₀ _ hH_pos.ne'] at h1
    have hw_sum_lo : (1 - C₁ * δ) / 2 ≤ ∑ i : Fin r, w i := by
      dsimp only [w]; linarith only [hsum_lo]
    have hw_sum_hi : ∑ i : Fin r, w i < 1 / 2 := by
      dsimp only [w]; linarith only [hsum_hi]
    have hprod_lo : (1 - C₁ * δ) * (1 - 5 * δ) / 2 ≤ (∑ i : Fin r, w i) * (∑ h : Fin H, I_h h) := by
      have hmul := mul_le_mul hw_sum_lo hIh_sum_lo (by linarith only [hδ_100])
        (by linarith only [hw_sum_lo, hC₁δ])
      linarith only [hmul]
    have hprod_hi : (∑ i : Fin r, w i) * (∑ h : Fin H, I_h h) ≤ (1 - 2 * δ) / 2 := by
      have hnn : 0 ≤ ∑ i : Fin r, w i := Finset.sum_nonneg fun i _ => (hw_pos i).le
      have hmul := mul_le_mul hw_sum_hi.le hIh_sum_hi (by linarith only [hIh_sum_lo, hδ_100]) (by norm_num)
      linarith only [hmul]
    constructor
    · linarith only [hLgap_sum, hmain_len, hprod_hi]
    · have hC5 : (1 - C₁ * δ) * (1 - 5 * δ) = 1 - (C₁ + 5) * δ + 5 * (C₁ * δ) * δ := by ring
      have hpos5 : 0 ≤ 5 * (C₁ * δ) * δ := by positivity
      linarith only [hLgap_sum, hmain_len, hprod_lo, hC5, hpos5]
  have hLgap_pos : 0 < L_gap := by linarith only [hLgap_bounds.1, hδ0]
  let cumGap : ℕ → ℝ := fun k =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin (M₀ + 1) => j.val < k), (gapR j - gapL j)
  let uL : Fin (M₀ + 1) → ℝ := fun j => 2 * δ + ((1 - 4 * δ) / L_gap) * cumGap j.val
  let uR : Fin (M₀ + 1) → ℝ := fun j => 2 * δ + ((1 - 4 * δ) / L_gap) * cumGap (j.val + 1)
  let qGap : Fin (M₀ + 1) → ℝ → ℝ := fun j t => uL j + ((1 - 4 * δ) / L_gap) * (t - gapL j)
  have hcum0 : cumGap 0 = 0 := by
    dsimp only [cumGap]; rw [show Finset.univ.filter (fun j : Fin (M₀ + 1) => j.val < 0) = ∅ by
      ext j; simp, Finset.sum_empty]
  have hcum_all : cumGap (M₀ + 1) = L_gap := by
    dsimp only [cumGap, L_gap]
    rw [show Finset.univ.filter (fun j : Fin (M₀ + 1) => j.val < M₀ + 1) = Finset.univ by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt]
  have hcum_step : ∀ j : Fin (M₀ + 1), cumGap (j.val + 1) = cumGap j.val + (gapR j - gapL j) := by
    intro j; dsimp only [cumGap]
    have hins : Finset.univ.filter (fun i : Fin (M₀ + 1) => i.val < j.val + 1) =
        insert j (Finset.univ.filter (fun i : Fin (M₀ + 1) => i.val < j.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : j ∉ Finset.univ.filter (fun i : Fin (M₀ + 1) => i.val < j.val) := by simp
    rw [hins, Finset.sum_insert hnot]; ring
  have hcum_bounds : ∀ k ≤ M₀ + 1, 0 ≤ cumGap k ∧ cumGap k ≤ L_gap := fun k _ => by
    dsimp only [cumGap, L_gap]
    refine ⟨Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hgap_pos j).le,
      Finset.sum_le_univ_sum_of_nonneg fun j => sub_nonneg.mpr (hgap_pos j).le⟩
  have huL0 : uL 0 = 2 * δ := by dsimp only [uL]; simp [hcum0]
  have huR_end : uR ⟨M₀, Nat.lt_succ_self M₀⟩ = 1 - 2 * δ := by
    dsimp only [uR]; simp only [hcum_all]; field_simp [hLgap_pos.ne']; ring
  have hu_adj : ∀ s : Fin M₀, uR s.castSucc = uL s.succ := fun s => by dsimp only [uL, uR]; rfl
  have hu_diff : ∀ j : Fin (M₀ + 1), uR j - uL j = ((1 - 4 * δ) / L_gap) * (gapR j - gapL j) := by
    intro j; dsimp only [uL, uR]; rw [hcum_step j]; ring
  have hq_range_u : ∀ j : Fin (M₀ + 1), ∀ t ∈ Icc (gapL j) (gapR j), uL j ≤ qGap j t ∧ qGap j t ≤ uR j := by
    intro j t ht
    have hslope : 0 < (1 - 4 * δ) / L_gap := div_pos (by linarith only [hδ_100]) hLgap_pos
    dsimp only [qGap]
    refine ⟨by linarith only [mul_nonneg hslope.le (sub_nonneg.mpr ht.1)], ?_⟩
    rw [show uR j = uL j + ((1 - 4 * δ) / L_gap) * (gapR j - gapL j) by linarith only [hu_diff j]]
    linarith only [mul_le_mul_of_nonneg_left (show t - gapL j ≤ gapR j - gapL j by linarith only [ht.2]) hslope.le]
  have hq_range_δ : ∀ j : Fin (M₀ + 1), ∀ t ∈ Icc (gapL j) (gapR j), δ ≤ qGap j t ∧ qGap j t ≤ 1 - δ := by
    intro j t ht
    have h1 := hq_range_u j t ht
    have h2 : 2 * δ ≤ uL j := by
      dsimp only [uL]
      have hc0 := (hcum_bounds j.val (by omega)).1
      have hslope : 0 < (1 - 4 * δ) / L_gap := div_pos (by linarith only [hδ_100]) hLgap_pos
      linarith only [mul_nonneg hslope.le hc0]
    have h3 : uR j ≤ 1 - 2 * δ := by
      dsimp only [uR]
      have hc := (hcum_bounds (j.val + 1) (by omega)).2
      have hslope : 0 < (1 - 4 * δ) / L_gap := div_pos (by linarith only [hδ_100]) hLgap_pos
      have hmul : ((1 - 4 * δ) / L_gap) * cumGap (j.val + 1) ≤ ((1 - 4 * δ) / L_gap) * L_gap :=
        mul_le_mul_of_nonneg_left hc hslope.le
      rw [div_mul_cancel₀ _ hLgap_pos.ne'] at hmul
      linarith only [hmul]
    exact ⟨by linarith only [h1.1, h2, hδ0], by linarith only [h1.2, h3, hδ0]⟩
  have hslope_ge : 1 / ((C₁ + 5) * δ) ≤ (1 - 4 * δ) / L_gap := by
    have h1 : (1 - 4 * δ) / ((C₁ + 5) * δ / 2) ≤ (1 - 4 * δ) / L_gap :=
      div_le_div_of_nonneg_left (by linarith only [hδ_100]) hLgap_pos hLgap_bounds.2
    have h2 : (1 - 4 * δ) / ((C₁ + 5) * δ / 2) = (2 * (1 - 4 * δ)) / ((C₁ + 5) * δ) := by
      field_simp [hδ0.ne', (by linarith only [hC₁] : C₁ + 5 ≠ 0)]
    have h3 : 1 / ((C₁ + 5) * δ) ≤ (2 * (1 - 4 * δ)) / ((C₁ + 5) * δ) :=
      div_le_div_of_nonneg_right (by linarith only [hδ_100]) (by positivity)
    linarith only [h1, h2, h3]
  let ℓ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (M₀ + 1) => gapR j - gapL j)
  have hℓ_min_le : ∀ j : Fin (M₀ + 1), ℓ_min ≤ gapR j - gapL j := fun j =>
    Finset.inf'_le _ (Finset.mem_univ j)
  have hℓ_min_pos : 0 < ℓ_min := by
    rw [Finset.lt_inf'_iff]; exact fun j _ => sub_pos.mpr (hgap_pos j)
  set c_gap : ℝ := ((1 - 4 * δ) / L_gap) * ℓ_min / 4
  have hc_gap_pos : 0 < c_gap := by
    have : 0 < (1 - 4 * δ) / L_gap := div_pos (by linarith only [hδ_100]) hLgap_pos
    positivity
  have hu_len : ∀ j : Fin (M₀ + 1), 4 * c_gap ≤ uR j - uL j := fun j => by
    rw [hu_diff j]
    have hslope : 0 < (1 - 4 * δ) / L_gap := div_pos (by linarith only [hδ_100]) hLgap_pos
    have hmul := mul_le_mul_of_nonneg_left (hℓ_min_le j) hslope.le
    dsimp only [c_gap]; linarith only [hmul]
  set ρ_A : ℝ := min (ℓ_min / 5) (1 / 16)
  have hρA_pos : 0 < ρ_A := lt_min (by positivity) (by norm_num)
  have hρA_le : 4 * ρ_A < ℓ_min := by
    have h1 : ρ_A ≤ ℓ_min / 5 := min_le_left _ _
    linarith only [h1, hℓ_min_pos]
  obtain ⟨A, C_A, hCA1, hA_cd, hA_per, hA_symm, hA_bounds, hA_amp, hA_deriv_bd, hA_tv_all⟩ :=
    build_smooth_amplitude a' b' amp C₁ δ ρ_A hC₁.le hδ0.le hρA_pos
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) hamp_bd hab'_lt
      (fun s => by
        have h0 : ℓ_min ≤ a' ⟨0, by omega⟩ := by
          have hle := hℓ_min_le 0
          have h0eq : (0 : Fin (M₀ + 1)) = (⟨0, by omega⟩ : Fin M₀).castSucc := rfl
          rw [hgap0, h0eq, hgapR_eq ⟨0, by omega⟩] at hle; linarith only [hle]
        by_cases hs0 : s.val = 0
        · have : s = ⟨0, by omega⟩ := Fin.ext hs0; rw [this]; linarith only [h0, hρA_le]
        · have hsep0 := hab'_sep ⟨0, by omega⟩ s (Nat.pos_of_ne_zero hs0)
          linarith only [h0, hρA_le, hsep0, hab'_lt ⟨0, by omega⟩])
      (fun s => by
        have hlast : ℓ_min ≤ 1 / 2 - b' ⟨M₀ - 1, by omega⟩ := by
          have hle := hℓ_min_le ⟨M₀, Nat.lt_succ_self M₀⟩
          have hl : gapL ⟨M₀, Nat.lt_succ_self M₀⟩ = b' ⟨M₀ - 1, by omega⟩ := by
            have := hgapL_eq ⟨M₀ - 1, by omega⟩
            have heq : (⟨M₀ - 1, by omega⟩ : Fin M₀).succ = ⟨M₀, Nat.lt_succ_self M₀⟩ :=
              Fin.ext (by simp; omega)
            rwa [heq] at this
          rw [hgap_end, hl] at hle; exact hle
        by_cases hsl : s.val = M₀ - 1
        · have : s = ⟨M₀ - 1, by omega⟩ := Fin.ext hsl; rw [this]; linarith only [hlast, hρA_le]
        · have hs_lt : s.val < M₀ - 1 := by have := s.isLt; omega
          have hsepl := hab'_sep s ⟨M₀ - 1, by omega⟩ hs_lt
          linarith only [hlast, hρA_le, hsepl, hab'_lt ⟨M₀ - 1, by omega⟩])
      (fun s₁ s₂ hlt => by
        have hg := hℓ_min_le s₁.succ
        rw [hgapL_eq s₁] at hg
        let s₁' : Fin M₀ := ⟨s₁.val + 1, by omega⟩
        have hs_eq : s₁.succ = s₁'.castSucc := Fin.ext rfl
        rw [hs_eq, hgapR_eq s₁'] at hg
        rcases eq_or_lt_of_le (show s₁'.val ≤ s₂.val by dsimp only [s₁']; omega) with heq | hlt'
        · rw [← Fin.ext heq]; linarith only [hg, hρA_le]
        · linarith only [hg, hρA_le, hab'_lt s₁', hab'_sep s₁' s₂ hlt'])
  have hex_ρend : ∃ ρ_end : ℝ, 0 < ρ_end ∧ ρ_end < Δ / 4 ∧
      ∀ h : Fin H, ∀ u : ℝ,
        (|u - (sLo h - Δ)| ≤ 2 * ρ_end ∨ |u - (sHi h + Δ)| ≤ 2 * ρ_end) → α h u ≤ 2 * ε₀ := by
    have hper_h : ∀ h : Fin H, ∃ ρ_h : ℝ, 0 < ρ_h ∧
        ∀ u : ℝ, (|u - (sLo h - Δ)| ≤ 2 * ρ_h ∨ |u - (sHi h + Δ)| ≤ 2 * ρ_h) → α h u ≤ 2 * ε₀ := by
      intro h
      have hcont := (contDiff_blockAlpha δ ε₀ H h).continuous
      have hvalL : blockAlpha δ ε₀ H h (sLo h - Δ) = ε₀ :=
        blockAlpha_eq_eps_of_le hδ0 (by linarith only [hδ_100]) hH h le_rfl
      have hvalR : blockAlpha δ ε₀ H h (sHi h + Δ) = ε₀ :=
        blockAlpha_eq_eps_of_ge hδ0 (by linarith only [hδ_100]) hH h le_rfl
      obtain ⟨dL, hdL, hL⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := sLo h - Δ)) ε₀ hε0
      obtain ⟨dR, hdR, hR⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := sHi h + Δ)) ε₀ hε0
      refine ⟨min dL dR / 3, by positivity, fun u hu => ?_⟩
      rcases hu with h1 | h2
      · have hd : dist u (sLo h - Δ) < dL := by
          rw [Real.dist_eq]; linarith only [h1, min_le_left dL dR, hdL, hdR]
        have hres := hL hd; rw [Real.dist_eq, hvalL] at hres
        linarith only [(abs_lt.mp hres).2]
      · have hd : dist u (sHi h + Δ) < dR := by
          rw [Real.dist_eq]; linarith only [h2, min_le_right dL dR, hdL, hdR]
        have hres := hR hd; rw [Real.dist_eq, hvalR] at hres
        linarith only [(abs_lt.mp hres).2]
    choose ρ_h hρh0 hρh using hper_h
    have hneH : (Finset.univ : Finset (Fin H)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let ρ_min := Finset.univ.inf' hneH ρ_h
    have hρmin0 : 0 < ρ_min := by rw [Finset.lt_inf'_iff]; exact fun h _ => hρh0 h
    refine ⟨min ρ_min (Δ / 8), lt_min hρmin0 (by positivity),
      lt_of_le_of_lt (min_le_right _ _) (by linarith only [hΔ]), fun h u hu => hρh h u ?_⟩
    have hle : min ρ_min (Δ / 8) ≤ ρ_h h := (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ h))
    rcases hu with h1 | h2
    · exact Or.inl (by linarith only [h1, hle])
    · exact Or.inr (by linarith only [h2, hle])
  obtain ⟨ρ_end, hρ_end0, hρ_end_Δ, hα_end⟩ := hex_ρend
  have hne_r : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let w_min : ℝ := Finset.univ.inf' hne_r w
  have hw_min_pos : 0 < w_min := by rw [Finset.lt_inf'_iff]; exact fun i _ => hw_pos i
  set d_end : ℝ := w_min * ε₀ ^ 2 * ρ_end
  have hd_end_pos : 0 < d_end := by positivity
  have hd_end_prop : ∀ s : Fin M₀, ∀ u : ℝ,
      sLo (ord s).2 - Δ + ρ_end ≤ u → u ≤ sHi (ord s).2 + Δ - ρ_end →
      a' s + d_end ≤ g s u ∧ g s u ≤ b' s - d_end := by
    intro s u hu1 hu2
    have hmon : ∀ x y : ℝ, x ≤ y → w_min * ε₀ ^ 2 * (y - x) ≤ σ s * (g s y - g s x) := by
      intro x y hxy
      have hα2 : Continuous (fun ξ => σ s * (σ s * w (ord s).1 * (α (ord s).2 ξ) ^ 2)) :=
        continuous_const.mul ((continuous_const.mul ((contDiff_blockAlpha δ ε₀ H (ord s).2).continuous.pow 2)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ξ _ => (hg_deriv s ξ).const_mul (σ s)) (hα2.intervalIntegrable x y)
      have heq : σ s * (g s y - g s x) =
          ∫ ξ in x..y, σ s * (σ s * w (ord s).1 * (α (ord s).2 ξ) ^ 2) := by linarith only [hftc]
      rw [heq]
      calc w_min * ε₀ ^ 2 * (y - x) = ∫ _ in x..y, w_min * ε₀ ^ 2 := by simp; ring
        _ ≤ ∫ ξ in x..y, σ s * (σ s * w (ord s).1 * (α (ord s).2 ξ) ^ 2) := by
            refine intervalIntegral.integral_mono_on hxy intervalIntegrable_const
              (hα2.intervalIntegrable x y) fun ξ _ => ?_
            rw [show σ s * (σ s * w (ord s).1 * (α (ord s).2 ξ) ^ 2) =
                (σ s * σ s) * (w (ord s).1 * (α (ord s).2 ξ) ^ 2) by ring, hσ2 s, one_mul]
            have hwle : w_min ≤ w (ord s).1 := Finset.inf'_le _ (Finset.mem_univ (ord s).1)
            have hαle : ε₀ ^ 2 ≤ (α (ord s).2 ξ) ^ 2 := by
              have hαm := (blockAlpha_mem δ hε0 hε1 (ord s).2 ξ).1; nlinarith only [hε0, hαm]
            exact mul_le_mul hwle hαle (by positivity) (hw_pos _).le
    have h1 := hmon (sLo (ord s).2 - Δ) u (by linarith only [hu1, hρ_end0])
    have h2 := hmon u (sHi (ord s).2 + Δ) (by linarith only [hu2, hρ_end0])
    have h1' : d_end ≤ σ s * (g s u - g s (sLo (ord s).2 - Δ)) := by
      have hm : w_min * ε₀ ^ 2 * ρ_end ≤ w_min * ε₀ ^ 2 * (u - (sLo (ord s).2 - Δ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hu1]) (by positivity)
      dsimp only [d_end]; linarith only [hm, h1]
    have h2' : d_end ≤ σ s * (g s (sHi (ord s).2 + Δ) - g s u) := by
      have hm : w_min * ε₀ ^ 2 * ρ_end ≤ w_min * ε₀ ^ 2 * ((sHi (ord s).2 + Δ) - u) :=
        mul_le_mul_of_nonneg_left (by linarith only [hu2]) (by positivity)
      dsimp only [d_end]; linarith only [hm, h2]
    rcases hend s with ⟨ha, hb, hσ1⟩ | ⟨ha, hb, hσ1⟩
    · rw [hσ1, one_mul, ← ha] at h1'; rw [hσ1, one_mul, ← hb] at h2'
      exact ⟨by linarith only [h1'], by linarith only [h2']⟩
    · rw [hσ1, ← hb] at h1'; rw [hσ1, ← ha] at h2'
      exact ⟨by linarith only [h2'], by linarith only [h1']⟩
  obtain ⟨C_chi, hCchi1, hchi_bd⟩ := exists_chi_deriv_bound
  have hex_Cf : ∀ s : Fin M₀, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ j ≤ 4, |iteratedDeriv j (f s) t| ≤ C := fun s =>
    exists_deriv_bound_on_Icc (hf_cd s) 0 (1 / 2)
  choose Cf hCf0 hCf using hex_Cf
  have hq_cd : ∀ j : Fin (M₀ + 1), ContDiff ℝ 4 (qGap j) := fun j =>
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hex_Cq : ∀ j : Fin (M₀ + 1), ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ k ≤ 4, |iteratedDeriv k (qGap j) t| ≤ C := fun j =>
    exists_deriv_bound_on_Icc (hq_cd j) 0 (1 / 2)
  choose Cq hCq0 hCq using hex_Cq
  let C_piece : ℝ := 1 + |uL 0| + |uR ⟨M₀, Nat.lt_succ_self M₀⟩| +
    (∑ s : Fin M₀, Cf s) + (∑ j : Fin (M₀ + 1), Cq j)
  have hsumCf0 : 0 ≤ ∑ s : Fin M₀, Cf s := Finset.sum_nonneg fun s _ => hCf0 s
  have hsumCq0 : 0 ≤ ∑ j : Fin (M₀ + 1), Cq j := Finset.sum_nonneg fun j _ => hCq0 j
  have hCpiece1 : 1 ≤ C_piece := by
    dsimp only [C_piece]
    linarith only [hsumCf0, hsumCq0, abs_nonneg (uL 0), abs_nonneg (uR ⟨M₀, Nat.lt_succ_self M₀⟩)]
  have hf_bd : ∀ s, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ j ≤ 4, |iteratedDeriv j (f s) t| ≤ C_piece := by
    intro s t ht j hj
    have h1 := hCf s t ht j hj
    have h2 : Cf s ≤ ∑ s' : Fin M₀, Cf s' :=
      Finset.single_le_sum (fun s' _ => hCf0 s') (Finset.mem_univ s)
    dsimp only [C_piece]
    linarith only [h1, h2, hsumCq0, abs_nonneg (uL 0), abs_nonneg (uR ⟨M₀, Nat.lt_succ_self M₀⟩)]
  have hq_bd : ∀ j, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ k ≤ 4, |iteratedDeriv k (qGap j) t| ≤ C_piece := by
    intro j t ht k hk
    have h1 := hCq j t ht k hk
    have h2 : Cq j ≤ ∑ j' : Fin (M₀ + 1), Cq j' :=
      Finset.single_le_sum (fun j' _ => hCq0 j') (Finset.mem_univ j)
    dsimp only [C_piece]
    linarith only [h1, h2, hsumCf0, abs_nonneg (uL 0), abs_nonneg (uR ⟨M₀, Nat.lt_succ_self M₀⟩)]
  have hu_bd : |uL 0| ≤ C_piece ∧ |uR ⟨M₀, Nat.lt_succ_self M₀⟩| ≤ C_piece := by
    dsimp only [C_piece]
    exact ⟨by linarith only [hsumCf0, hsumCq0, abs_nonneg (uR ⟨M₀, Nat.lt_succ_self M₀⟩)],
      by linarith only [hsumCf0, hsumCq0, abs_nonneg (uL 0)]⟩
  exact ⟨{
    w := w, σ_v := σ_v, γ := γ, hw_pos := hw_pos, hw_lt1 := hw_lt1,
    hσv_pm := hσv_pm, hσv_eq := hσv_eq, hc_polar := hc_polar,
    ord := ord, p := p, κ := κ, hκ_pm := hκ_pm, hκ_rep := hκ_rep,
    amp := amp, hamp_eq := fun _ => rfl, hamp_bd := hamp_bd,
    ε₀ := ε₀, hε0 := hε0, hε_r := hε_r, hε_δ := hε_δ,
    g := g, f := f, hg_def := fun _ _ => rfl, hg_deriv := hg_deriv,
    hfg := hfg, hf_cd := hf_cd, hf_deriv := hf_deriv,
    a' := a', b' := b', ha'_pos := ha'_pos, hb'_half := hb'_half,
    hab'_lt := hab'_lt, hp_in := hp_in, hab'_sep := hab'_sep,
    hend := hend, hf_range := hf_range,
    gapL := gapL, gapR := gapR, hgap0 := hgap0, hgap_end := hgap_end,
    hgapR_eq := hgapR_eq, hgapL_eq := hgapL_eq, hgap_pos := hgap_pos,
    hgap_order := hgap_order, hgap_mono := hgap_mono,
    L_gap := L_gap, hLgap_pos := hLgap_pos, hslope_ge := hslope_ge,
    uL := uL, uR := uR, qGap := qGap, hq_def := fun _ _ => rfl, hq_cd := hq_cd,
    huL0 := huL0, huR_end := huR_end, hu_adj := hu_adj,
    hq_range_u := hq_range_u, hq_range_δ := hq_range_δ,
    ℓ_min := ℓ_min, hℓ_min_pos := hℓ_min_pos, hℓ_min_le := hℓ_min_le,
    c_gap := c_gap, hc_gap_pos := hc_gap_pos, hu_len := hu_len,
    A := A, C_A := C_A, hCA1 := hCA1, hA_cd := hA_cd, hA_per := hA_per,
    hA_symm := hA_symm, hA_bounds := hA_bounds, hA_amp := hA_amp,
    hA_deriv_bd := hA_deriv_bd, hA_tv_all := hA_tv_all,
    ρ_end := ρ_end, hρ_end0 := hρ_end0, hρ_end_Δ := hρ_end_Δ, hα_end := hα_end,
    d_end := d_end, hd_end_pos := hd_end_pos, hd_end_prop := hd_end_prop,
    C_chi := C_chi, hCchi1 := hCchi1, hchi_bd := hchi_bd,
    C_piece := C_piece, hCpiece1 := hCpiece1, hf_bd := hf_bd, hq_bd := hq_bd, hu_bd := hu_bd
  }⟩

private lemma h4_f_range_ext {r m H : ℕ} {C₁ δ : ℝ}
    {a : Fin r → Fin m → ℤ} {c : Fin r → ℂ} {v : Fin m → ℝ} {θ : Fin H → Fin m → ℝ}
    (d : H4FixedData r m H C₁ δ a c v θ)
    (hδ0 : 0 < δ) (hδ_100 : δ < 1 / 100) (hH : 1 ≤ H) (hM₀ : 1 ≤ r * H)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ_ℓ : 6 * τ < d.ℓ_min) (hτ_Cpiece : d.C_piece * τ ≤ δ / 2) :
    ∀ s : Fin (r * H), ∀ t ∈ Icc (d.a' s - τ) (d.b' s + τ), δ ≤ d.f s t ∧ d.f s t ≤ 1 - δ := by
  let M₀ : ℕ := r * H
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  intro s t ht
  have ha_ge : 0 ≤ d.a' s - τ := by
    have h0 : d.ℓ_min ≤ d.a' ⟨0, by omega⟩ := by
      have hle := d.hℓ_min_le 0
      have h0eq : (0 : Fin (M₀ + 1)) = (⟨0, by omega⟩ : Fin M₀).castSucc := rfl
      rw [d.hgap0, h0eq, d.hgapR_eq ⟨0, by omega⟩] at hle; linarith only [hle]
    have ha_le : d.a' ⟨0, by omega⟩ ≤ d.a' s := by
      by_cases hs0 : s.val = 0
      · rw [show s = ⟨0, by omega⟩ from Fin.ext hs0]
      · linarith only [d.hab'_lt ⟨0, by omega⟩, d.hab'_sep ⟨0, by omega⟩ s (Nat.pos_of_ne_zero hs0)]
    linarith only [h0, ha_le, hτ_ℓ, hτ0]
  have hb_le : d.b' s + τ ≤ 1 / 2 := by
    have hlast : d.ℓ_min ≤ 1 / 2 - d.b' ⟨M₀ - 1, by omega⟩ := by
      have hle := d.hℓ_min_le ⟨M₀, Nat.lt_succ_self M₀⟩
      have hl : d.gapL ⟨M₀, Nat.lt_succ_self M₀⟩ = d.b' ⟨M₀ - 1, by omega⟩ := by
        have := d.hgapL_eq ⟨M₀ - 1, by omega⟩
        have heq : (⟨M₀ - 1, by omega⟩ : Fin M₀).succ = ⟨M₀, Nat.lt_succ_self M₀⟩ :=
          Fin.ext (by simp; omega)
        rwa [heq] at this
      rw [d.hgap_end, hl] at hle; exact hle
    have hb_ge : d.b' s ≤ d.b' ⟨M₀ - 1, by omega⟩ := by
      by_cases hsl : s.val = M₀ - 1
      · rw [show s = ⟨M₀ - 1, by omega⟩ from Fin.ext hsl]
      · have hs_lt : s.val < M₀ - 1 := by have := s.isLt; omega
        linarith only [d.hab'_lt ⟨M₀ - 1, by omega⟩, d.hab'_sep s ⟨M₀ - 1, by omega⟩ hs_lt]
    linarith only [hlast, hb_ge, hτ_ℓ, hτ0]
  have hcore_in : ∀ u ∈ Icc (d.a' s) (d.b' s), 3 * δ / 2 ≤ d.f s u ∧ d.f s u ≤ 1 - 3 * δ / 2 := by
    intro u hu
    have hfr := d.hf_range s u hu
    dsimp only at hfr
    have hW_pos : 0 < (1 - 4 * δ) / (H : ℝ) := div_pos (by linarith only [hδ_100]) hH_pos
    have hW_le : (1 - 4 * δ) / (H : ℝ) ≤ 1 := by
      refine (div_le_one hH_pos).mpr ?_
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      linarith only [hH1, hδ0]
    have hΔ_le : (δ / 4) * ((1 - 4 * δ) / (H : ℝ)) ≤ δ / 4 := by nlinarith only [hδ0, hW_le]
    have hsLo_ge : 2 * δ ≤ 2 * δ + ((d.ord s).2.val : ℝ) * ((1 - 4 * δ) / (H : ℝ)) := by
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (d.ord s).2.val) hW_pos.le]
    have hsHi_le : 2 * δ + (((d.ord s).2.val : ℝ) + 1) * ((1 - 4 * δ) / (H : ℝ)) ≤ 1 - 2 * δ := by
      have hle : ((d.ord s).2.val : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast (d.ord s).2.isLt
      have hmul : (((d.ord s).2.val : ℝ) + 1) * ((1 - 4 * δ) / (H : ℝ)) ≤
          (H : ℝ) * ((1 - 4 * δ) / (H : ℝ)) := mul_le_mul_of_nonneg_right hle hW_pos.le
      rw [mul_div_cancel₀ _ hH_pos.ne'] at hmul
      linarith only [hmul]
    exact ⟨by linarith only [hfr.1, hΔ_le, hsLo_ge, hδ0],
      by linarith only [hfr.2, hΔ_le, hsHi_le, hδ0]⟩
  have hdiff_bd : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / 2 → |d.f s y - d.f s x| ≤ d.C_piece * (y - x) := by
    intro x y hx0 hxy hy1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => ((d.hf_cd s).differentiable (by norm_num) u).hasDerivAt)
      (((d.hf_cd s).continuous_deriv (by norm_num)).intervalIntegrable x y)
    rw [← hftc]
    calc |∫ u in x..y, deriv (d.f s) u|
        ≤ ∫ u in x..y, |deriv (d.f s) u| := intervalIntegral.abs_integral_le_integral_abs hxy
      _ ≤ ∫ _ in x..y, d.C_piece := intervalIntegral.integral_mono_on hxy
            ((((d.hf_cd s).continuous_deriv (by norm_num)).abs).intervalIntegrable x y)
            intervalIntegrable_const fun u hu => by
              simpa [iteratedDeriv_one] using d.hf_bd s u ⟨by linarith only [hx0, hu.1],
                by linarith only [hy1, hu.2]⟩ 1 (by norm_num)
      _ = d.C_piece * (y - x) := by simp [mul_comm]
  by_cases hlt : t < d.a' s
  · have h1 := hdiff_bd t (d.a' s) (by linarith only [ha_ge, ht.1]) hlt.le
      (by linarith only [d.hab'_lt s, d.hb'_half s])
    have h2 := hcore_in (d.a' s) ⟨le_rfl, (d.hab'_lt s).le⟩
    have h3 : d.C_piece * (d.a' s - t) ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith only [ht.1]) (by linarith only [d.hCpiece1])).trans hτ_Cpiece
    exact ⟨by linarith only [(abs_le.mp h1).2, h2.1, h3],
      by linarith only [(abs_le.mp h1).1, h2.2, h3]⟩
  · by_cases hgt : d.b' s < t
    · have h1 := hdiff_bd (d.b' s) t (by linarith only [d.ha'_pos s, d.hab'_lt s]) hgt.le
        (by linarith only [hb_le, ht.2])
      have h2 := hcore_in (d.b' s) ⟨(d.hab'_lt s).le, le_rfl⟩
      have h3 : d.C_piece * (t - d.b' s) ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_left (by linarith only [ht.2]) (by linarith only [d.hCpiece1])).trans hτ_Cpiece
      exact ⟨by linarith only [(abs_le.mp h1).1, h2.1, h3],
        by linarith only [(abs_le.mp h1).2, h2.2, h3]⟩
    · have h2 := hcore_in t ⟨not_lt.mp hlt, not_lt.mp hgt⟩
      exact ⟨by linarith only [h2.1, hδ0], by linarith only [h2.2, hδ0]⟩

private lemma h4_evenPeriodic_sliver_bounds {P : ℕ} {F_half : ℝ → ℝ} {c_win : Fin P → ℝ}
    {u0 u1 τ C_ψ N : ℝ}
    (hτ0 : 0 < τ) (hτ_small : τ < 1 / 4) (hCψ1 : 1 ≤ C_ψ) (hN_pos : 0 < N)
    (hFhalf_cd : ContDiff ℝ 4 F_half)
    (hFhalf_left : ∀ t ∈ Icc (0 : ℝ) τ, F_half t = u0)
    (hFhalf_right : ∀ t ∈ Icc (1 / 2 - τ) (1 / 2), F_half t = u1)
    (hFhalf_deriv_off : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      (∀ p : Fin P, t ∉ Icc (c_win p) (c_win p + τ)) →
      ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j F_half t| ≤ C_ψ * N)
    (hFhalf_deriv_on : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j F_half t| ≤ C_ψ * N * τ⁻¹ ^ j) :
    ∃ slivL slivR : Fin (2 * P) → ℝ,
      (∀ q, slivL q ≤ slivR q) ∧ (∀ q, slivR q - slivL q ≤ τ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (∀ q : Fin (2 * P), t ∉ Icc (slivL q) (slivR q)) →
        ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j (evenPeriodic F_half) t| ≤ C_ψ * N) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j (evenPeriodic F_half) t| ≤ C_ψ * N * τ⁻¹ ^ j) := by
  let Q : ℕ := 2 * P
  let Φ' : ℝ → ℝ := evenPeriodic F_half
  have hΦ'_per : Function.Periodic Φ' 1 := evenPeriodic_periodic F_half
  let slivL : Fin Q → ℝ := fun q =>
    if hq : q.val < P then c_win ⟨q.val, hq⟩
    else 1 - (c_win ⟨q.val - P, by dsimp only [Q] at q; omega⟩ + τ)
  let slivR : Fin Q → ℝ := fun q =>
    if hq : q.val < P then c_win ⟨q.val, hq⟩ + τ
    else 1 - c_win ⟨q.val - P, by dsimp only [Q] at q; omega⟩
  have hsliv_le : ∀ q, slivL q ≤ slivR q := fun q => by
    dsimp only [slivL, slivR]; split_ifs <;> linarith only [hτ0]
  have hsliv_w : ∀ q, slivR q - slivL q ≤ τ := fun q => by
    dsimp only [slivL, slivR]; split_ifs <;> linarith only [hτ0]
  have hΦ'_const_zero : ∀ t : ℝ, t = 0 ∨ t = 1 / 2 ∨ t = 1 →
      ∀ j, 1 ≤ j → iteratedDeriv j Φ' t = 0 := by
    intro t ht j hj1
    have hcz : ∀ (r : ℕ) (c0 : ℝ), iteratedDeriv (r + 1) (fun _ : ℝ => c0) = fun _ => 0 := by
      intro r c0; induction r with
      | zero => ext _; simp [iteratedDeriv_succ]
      | succ r ih => ext _; rw [iteratedDeriv_succ, ih]; simp
    obtain ⟨m_j, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rcases ht with rfl | rfl | rfl
    · have hev : Φ' =ᶠ[𝓝 (0 : ℝ)] fun _ => u0 := by
        filter_upwards [Ioo_mem_nhds (by linarith only [hτ0] : -τ < 0) hτ0] with s hs
        rcases le_or_gt 0 s with h0 | h0
        · rw [show Φ' s = F_half s from evenPeriodic_eq_on_Icc h0 (by linarith only [hs.2, hτ_small])]
          exact hFhalf_left s ⟨h0, hs.2.le⟩
        · rw [show Φ' s = Φ' (-s) from (evenPeriodic_neg F_half s).symm,
              show Φ' (-s) = F_half (-s) from evenPeriodic_eq_on_Icc (by linarith only [h0])
                (by linarith only [hs.1, hτ_small])]
          exact hFhalf_left (-s) ⟨by linarith only [h0], by linarith only [hs.1]⟩
      rw [hev.iteratedDeriv_eq, hcz]
    · have hev : Φ' =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => u1 := by
        filter_upwards [Ioo_mem_nhds (by linarith only [hτ0] : 1 / 2 - τ < 1 / 2)
          (by linarith only [hτ0] : (1 / 2 : ℝ) < 1 / 2 + τ)] with s hs
        rcases le_or_gt s (1 / 2) with hle | hgt
        · rw [show Φ' s = F_half s from evenPeriodic_eq_on_Icc (by linarith only [hs.1, hτ_small]) hle]
          exact hFhalf_right s ⟨hs.1.le, hle⟩
        · rw [show Φ' s = F_half (1 - s) from evenPeriodic_eq_on_Icc_right hgt.le
              (by linarith only [hs.2, hτ_small])]
          exact hFhalf_right (1 - s) ⟨by linarith only [hs.2], by linarith only [hgt]⟩
      rw [hev.iteratedDeriv_eq, hcz]
    · have hev : Φ' =ᶠ[𝓝 (1 : ℝ)] fun _ => u0 := by
        filter_upwards [Ioo_mem_nhds (by linarith only [hτ0] : 1 - τ < 1)
          (by linarith only [hτ0] : (1 : ℝ) < 1 + τ)] with s hs
        have hper : Φ' s = Φ' (s - 1) := by
          simpa [sub_eq_add_neg] using (hΦ'_per.int_mul (-1) s).symm
        rw [hper]
        rcases le_or_gt 0 (s - 1) with h0 | h0
        · rw [show Φ' (s - 1) = F_half (s - 1) from evenPeriodic_eq_on_Icc h0
              (by linarith only [hs.2, hτ_small])]
          exact hFhalf_left (s - 1) ⟨h0, by linarith only [hs.2]⟩
        · rw [show Φ' (s - 1) = Φ' (-(s - 1)) from (evenPeriodic_neg F_half (s - 1)).symm,
              show Φ' (-(s - 1)) = F_half (-(s - 1)) from evenPeriodic_eq_on_Icc (by linarith only [h0])
                (by linarith only [hs.1, hτ_small])]
          exact hFhalf_left (-(s - 1)) ⟨by linarith only [h0], by linarith only [hs.1]⟩
      rw [hev.iteratedDeriv_eq, hcz]
  refine ⟨slivL, slivR, hsliv_le, hsliv_w, ?_, ?_⟩
  · intro t ht hoff j hj1 hj4
    by_cases hbdry : t = 0 ∨ t = 1 / 2 ∨ t = 1
    · rw [hΦ'_const_zero t hbdry j hj1, abs_zero]
      exact mul_nonneg (by linarith only [hCψ1]) hN_pos.le
    · push Not at hbdry
      rcases lt_or_gt_of_ne hbdry.2.1 with hlt | hgt
      · have h0t : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hbdry.1)
        rw [iteratedDeriv_evenPeriodic_left (g := F_half) h0t hlt j]
        refine hFhalf_deriv_off t ⟨h0t.le, hlt.le⟩ (fun p hp => ?_) j hj1 hj4
        have hq : t ∉ Icc (slivL ⟨p.val, by dsimp only [Q]; omega⟩)
            (slivR ⟨p.val, by dsimp only [Q]; omega⟩) := hoff _
        dsimp only [slivL, slivR] at hq
        rw [dif_pos p.isLt, dif_pos p.isLt] at hq
        exact hq hp
      · have ht1 : t < 1 := lt_of_le_of_ne ht.2 hbdry.2.2
        rw [abs_iteratedDeriv_evenPeriodic_right (n := 4) hFhalf_cd hgt ht1 hj4]
        refine hFhalf_deriv_off (1 - t) ⟨by linarith only [ht1], by linarith only [hgt]⟩
          (fun p hp => ?_) j hj1 hj4
        have hq : t ∉ Icc (slivL ⟨p.val + P, by dsimp only [Q]; omega⟩)
            (slivR ⟨p.val + P, by dsimp only [Q]; omega⟩) := hoff _
        dsimp only [slivL, slivR] at hq
        rw [dif_neg (by omega), dif_neg (by omega)] at hq
        have hidx : (⟨p.val + P - P, by omega⟩ : Fin P) = p := Fin.ext (by simp)
        rw [hidx] at hq
        exact hq ⟨by linarith only [hp.2], by linarith only [hp.1]⟩
  · intro t ht j hj1 hj4
    by_cases hbdry : t = 0 ∨ t = 1 / 2 ∨ t = 1
    · rw [hΦ'_const_zero t hbdry j hj1, abs_zero]
      have h1 : 0 ≤ C_ψ := by linarith only [hCψ1]
      positivity
    · push Not at hbdry
      rcases lt_or_gt_of_ne hbdry.2.1 with hlt | hgt
      · have h0t : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hbdry.1)
        rw [iteratedDeriv_evenPeriodic_left (g := F_half) h0t hlt j]
        exact hFhalf_deriv_on t ⟨h0t.le, hlt.le⟩ j hj1 hj4
      · have ht1 : t < 1 := lt_of_le_of_ne ht.2 hbdry.2.2
        rw [abs_iteratedDeriv_evenPeriodic_right (n := 4) hFhalf_cd hgt ht1 hj4]
        exact hFhalf_deriv_on (1 - t) ⟨by linarith only [ht1], by linarith only [hgt]⟩ j hj1 hj4

private lemma h4_err_small {r H N : ℕ} {δ C_piece ρ_end c_gap E_const τ L : ℝ}
    (hδ0 : 0 < δ) (hCpiece1 : 1 ≤ C_piece) (hρ0 : 0 < ρ_end) (hcg0 : 0 < c_gap)
    (hN1 : (1 : ℝ) ≤ (N : ℝ))
    (hE_eq : E_const = 2 * (2 * ((r * H : ℕ) : ℝ) *
      (6 / Real.pi + 2 * Real.pi * C_piece / 3 + 2 / (Real.pi * ρ_end)) +
      ((r * H + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap)) + 8 * ((r * H + 1 : ℕ) : ℝ)))
    (hE_pos : 0 < E_const)
    (hN_err : (E_const / Real.sqrt δ) ^ 10 ≤ (N : ℝ))
    (hτ_eq : τ = (N : ℝ) ^ (-(2 : ℝ) / 3))
    (hL_eq : L = (N : ℝ) ^ (-(2 : ℝ) / 5)) :
    2 * Real.sqrt (N : ℝ) *
      (2 * ((r * H : ℕ) : ℝ) *
        (6 / (Real.pi * (N : ℝ) * L) + (2 * Real.pi * C_piece / 3) * (N : ℝ) * L ^ 4 +
          2 / (Real.pi * ρ_end * (N : ℝ))) +
       ((r * H + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * (N : ℝ))) +
       8 * ((r * H + 1 : ℕ) : ℝ) * τ) ≤ Real.sqrt δ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN1]
  have hN10 : (N : ℝ) ^ (-(1 : ℝ) / 10) ≤ Real.sqrt δ / E_const := by
    have h1 := rpow_neg_le_inv_of_pow_le (m := 10) (by norm_num) hN1 (by positivity)
      (by norm_num : (1 : ℝ) / (10 : ℕ) ≤ 1 / 10) hN_err
    simpa [neg_div, inv_div] using h1
  have hsq_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (N : ℝ)
  have hp1 : Real.sqrt (N : ℝ) / ((N : ℝ) * L) = (N : ℝ) ^ (-(1 : ℝ) / 10) := by
    rw [hsq_eq, div_eq_mul_inv, mul_inv, ← Real.rpow_neg_one, hL_eq,
      ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; norm_num
  have hp2 : Real.sqrt (N : ℝ) * ((N : ℝ) * L ^ 4) = (N : ℝ) ^ (-(1 : ℝ) / 10) := by
    rw [hsq_eq]
    have hL4 : L ^ 4 = (N : ℝ) ^ (-(8 : ℝ) / 5) := by
      rw [hL_eq, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
    rw [hL4, show (N : ℝ) * (N : ℝ) ^ (-(8 : ℝ) / 5) =
      (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(8 : ℝ) / 5) by rw [Real.rpow_one],
      ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; norm_num
  have hp3 : Real.sqrt (N : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-(1 : ℝ) / 10) := by
    rw [hsq_eq, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hp4 : Real.sqrt (N : ℝ) * τ ≤ (N : ℝ) ^ (-(1 : ℝ) / 10) := by
    rw [hsq_eq, hτ_eq, ← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hfactor : 2 * Real.sqrt (N : ℝ) *
      (2 * ((r * H : ℕ) : ℝ) *
        (6 / (Real.pi * (N : ℝ) * L) + (2 * Real.pi * C_piece / 3) * (N : ℝ) * L ^ 4 +
          2 / (Real.pi * ρ_end * (N : ℝ))) +
       ((r * H + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * (N : ℝ))) +
       8 * ((r * H + 1 : ℕ) : ℝ) * τ) ≤ E_const * (N : ℝ) ^ (-(1 : ℝ) / 10) := by
    have hrew : 2 * Real.sqrt (N : ℝ) *
        (2 * ((r * H : ℕ) : ℝ) *
          (6 / (Real.pi * (N : ℝ) * L) + (2 * Real.pi * C_piece / 3) * (N : ℝ) * L ^ 4 +
            2 / (Real.pi * ρ_end * (N : ℝ))) +
         ((r * H + 1 : ℕ) : ℝ) * (8 / (Real.pi * c_gap * (N : ℝ))) +
         8 * ((r * H + 1 : ℕ) : ℝ) * τ) =
        2 * (2 * ((r * H : ℕ) : ℝ) *
          ((6 / Real.pi) * (Real.sqrt (N : ℝ) / ((N : ℝ) * L)) +
           (2 * Real.pi * C_piece / 3) * (Real.sqrt (N : ℝ) * ((N : ℝ) * L ^ 4)) +
           (2 / (Real.pi * ρ_end)) * (Real.sqrt (N : ℝ) / (N : ℝ))) +
         ((r * H + 1 : ℕ) : ℝ) * ((8 / (Real.pi * c_gap)) * (Real.sqrt (N : ℝ) / (N : ℝ))) +
         8 * ((r * H + 1 : ℕ) : ℝ) * (Real.sqrt (N : ℝ) * τ)) := by ring
    rw [hrew, hp1, hp2]
    have hRHS : E_const * (N : ℝ) ^ (-(1 : ℝ) / 10) =
        2 * (2 * ((r * H : ℕ) : ℝ) *
          ((6 / Real.pi) * (N : ℝ) ^ (-(1 : ℝ) / 10) +
           (2 * Real.pi * C_piece / 3) * (N : ℝ) ^ (-(1 : ℝ) / 10) +
           (2 / (Real.pi * ρ_end)) * (N : ℝ) ^ (-(1 : ℝ) / 10)) +
         ((r * H + 1 : ℕ) : ℝ) * ((8 / (Real.pi * c_gap)) * (N : ℝ) ^ (-(1 : ℝ) / 10)) +
         8 * ((r * H + 1 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 10)) := by
      rw [hE_eq]; ring
    rw [hRHS]
    have hCp0 : 0 ≤ C_piece := by linarith only [hCpiece1]
    gcongr
  calc _ ≤ E_const * (N : ℝ) ^ (-(1 : ℝ) / 10) := hfactor
    _ ≤ E_const * (Real.sqrt δ / E_const) := mul_le_mul_of_nonneg_left hN10 hE_pos.le
    _ = Real.sqrt δ := mul_div_cancel₀ _ hE_pos.ne'

private lemma h4_tail_calc {Q : ℕ} {C₀_tail δ N τ : ℝ}
    (hC0nn : 0 ≤ C₀_tail) (hδ0 : 0 < δ) (hN1 : (1 : ℝ) ≤ N)
    (hτ_eq : τ = N ^ (-(2 : ℝ) / 3)) :
    4 * C₀_tail * (1 + (Q : ℝ) * τ⁻¹ ^ 3) / ((δ / 2) * N) ^ 3 ≤
      (4 * C₀_tail * ((Q : ℝ) + 1) / (δ / 2) ^ 3) / N := by
  have hN_pos : 0 < N := by linarith only [hN1]
  have hτ_inv3 : τ⁻¹ ^ 3 = N ^ 2 := by
    rw [hτ_eq, ← Real.rpow_neg hN_pos.le, show -(-(2 : ℝ) / 3) = (2 : ℝ) / 3 by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have h1Q : 1 + (Q : ℝ) * τ⁻¹ ^ 3 ≤ ((Q : ℝ) + 1) * N ^ 2 := by
    rw [hτ_inv3]
    have hNsq : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN1
    linarith only [hNsq]
  have hden_pos : 0 < ((δ / 2) * N) ^ 3 := by positivity
  calc 4 * C₀_tail * (1 + (Q : ℝ) * τ⁻¹ ^ 3) / ((δ / 2) * N) ^ 3
      ≤ 4 * C₀_tail * (((Q : ℝ) + 1) * N ^ 2) / ((δ / 2) * N) ^ 3 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1Q (by linarith only [hC0nn])) hden_pos.le
    _ = (4 * C₀_tail * ((Q : ℝ) + 1) / (δ / 2) ^ 3) / N := by
        field_simp [hN_pos.ne', (by positivity : (δ / 2) ≠ 0)]

end Green84H4

theorem OMA.solution : OMA.R_Green84_green_84_variants_littlewood_R1.H4 := by
  open Real MeasureTheory Filter Set Finset Green84H4 in
  open scoped ExponentialSum Topology in
  intro C₁ hC₁
  refine ⟨max C₁ (50 * Real.sqrt (C₁ + 5) + 10), lt_of_lt_of_le hC₁ (le_max_left _ _),
    min (1 / 100) (1 / (100 * (C₁ + 10))), lt_min (by norm_num) (by positivity), ?_⟩
  intro δ hδ0 hδ_lt r m a c v hr2 _hm2 _ha_nz _ha_npar hsup hw_pos_raw hsum_lo hsum_hi
    hamp_raw H θ hH hpack_raw
  set C₂ : ℝ := max C₁ (50 * Real.sqrt (C₁ + 5) + 10)
  have hC₁_le_C₂ : C₁ ≤ C₂ := le_max_left _ _
  have hC₂_ge : 50 * Real.sqrt (C₁ + 5) + 10 ≤ C₂ := le_max_right _ _
  have hδ_100 : δ < 1 / 100 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_C1 : δ < 1 / (100 * (C₁ + 10)) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have hC₁δ : C₁ * δ < 1 / 100 := by
    have h1 : (C₁ + 10) * δ < 1 / 100 := by
      have hpos : 0 < 100 * (C₁ + 10) := by positivity
      have := (lt_div_iff₀ hpos).mp hδ_C1
      linarith only [this]
    linarith only [h1, hδ0]
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let M₀ : ℕ := r * H
  have hM₀ : 1 ≤ M₀ := Nat.mul_pos (by omega) (by omega)
  obtain ⟨d⟩ := build_h4_fixed_data hC₁ hδ0 hδ_100 hC₁δ hr2 hH a c v θ
    hw_pos_raw hsum_lo hsum_hi hamp_raw hpack_raw
  let ψ_gap : Fin (M₀ + 1) → ℝ → ℝ := fun j t =>
    let ℓ := d.gapR j - d.gapL j
    (3 / ℓ) * betaBump ((t - (d.gapL j + ℓ / 3)) / (ℓ / 3))
  obtain ⟨C_bump, hCbump1, hψ_cd, hbump_props⟩ := phase_bump_deriv_bounds d.gapL d.gapR d.hgap_pos
  -- Compute `K` and `N₀` (both independent of `N`).
  let C_ψ : ℝ := 64 * d.C_chi * d.C_piece + C_bump
  have hCψ1 : 1 ≤ C_ψ := by
    dsimp only [C_ψ]; nlinarith only [d.hCchi1, d.hCpiece1, hCbump1]
  let C₀_tail : ℝ := 65536 * d.C_A * (16 * (C_ψ * (2 / δ) + 1)) ^ 16
  let P : ℕ := 2 * M₀ + 2
  let Q : ℕ := 2 * P
  let K : ℝ := 4 * C₀_tail * ((Q : ℝ) + 1) / (δ / 2) ^ 3
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ d.C_A := by linarith only [d.hCA1]
    have h2 : 0 ≤ C_ψ := by linarith only [hCψ1]
    dsimp only [K, C₀_tail]; positivity
  let E_const : ℝ :=
    2 * (2 * (M₀ : ℝ) * (6 / Real.pi + 2 * Real.pi * d.C_piece / 3 + 2 / (Real.pi * d.ρ_end)) +
      ((M₀ + 1 : ℕ) : ℝ) * (8 / (Real.pi * d.c_gap)) + 8 * ((M₀ + 1 : ℕ) : ℝ))
  have hEconst_pos : 0 < E_const := by
    have hM0p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hCp : 0 < d.C_piece := by linarith only [d.hCpiece1]
    have hρ : 0 < d.ρ_end := d.hρ_end0
    have hcg : 0 < d.c_gap := d.hc_gap_pos
    dsimp only [E_const]; positivity
  let τ_req : ℝ := min (1 / 5) (min (d.ℓ_min / 12) (δ / (2 * d.C_piece)))
  have hτ_req_pos : 0 < τ_req := by
    have h1 : 0 < d.ℓ_min := d.hℓ_min_pos
    have h2 : 0 < d.C_piece := by linarith only [d.hCpiece1]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let N_real : ℝ := max 2
    (max (2 / δ)
    (max (2 * C_bump / δ)
    (max (2 * C_bump / d.c_gap)
    (max (2 * C_bump * d.L_gap / (1 - 4 * δ))
    (max ((τ_req⁻¹) ^ 2)
    (max ((d.d_end⁻¹) ^ 3)
      ((E_const / Real.sqrt δ) ^ 10)))))))
  let N₀ : ℕ := Nat.ceil N_real
  refine ⟨N₀, K, hK0, fun N hN => ?_⟩
  have hN_ge : N_real ≤ (N : ℝ) := (Nat.le_ceil N_real).trans (by exact_mod_cast hN)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := le_trans (le_max_left _ _) hN_ge
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hN_ge2]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN1]
  have hN_lo : 2 / δ ≤ (N : ℝ) :=
    le_trans ((le_max_left _ _).trans (le_max_right _ _)) hN_ge
  have hN_bump_δ : 2 * C_bump / δ ≤ (N : ℝ) :=
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hN_ge
  have hN_bump_gap : 2 * C_bump / d.c_gap ≤ (N : ℝ) :=
    le_trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)) hN_ge
  have hN_bump_curv : 2 * C_bump * d.L_gap / (1 - 4 * δ) ≤ (N : ℝ) :=
    le_trans (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)) hN_ge
  have hN_τ : (τ_req⁻¹) ^ 2 ≤ (N : ℝ) :=
    le_trans ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) hN_ge
  have hN_L : (d.d_end⁻¹) ^ 3 ≤ (N : ℝ) :=
    le_trans (((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)) hN_ge
  have hN_err : (E_const / Real.sqrt δ) ^ 10 ≤ (N : ℝ) :=
    le_trans (((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)) hN_ge
  set τ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  set L : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 5)
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hN_pos _
  have hL0 : 0 < L := Real.rpow_pos_of_pos hN_pos _
  have hτ_le_req : τ ≤ τ_req := by
    have h1 := rpow_neg_le_inv_of_pow_le (m := 2) (by norm_num) hN1 (inv_pos.mpr hτ_req_pos)
      (by norm_num : (1 : ℝ) / (2 : ℕ) ≤ 2 / 3) hN_τ
    simpa [τ, inv_inv, neg_div] using h1
  have hτ_small : τ < 1 / 4 := lt_of_le_of_lt (hτ_le_req.trans (min_le_left _ _)) (by norm_num)
  have hτ1 : τ ≤ 1 := by linarith only [hτ_small]
  have hτ_ℓ : 6 * τ < d.ℓ_min := by
    have h1 : τ ≤ d.ℓ_min / 12 := hτ_le_req.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h1, d.hℓ_min_pos]
  have hτ_Cpiece : d.C_piece * τ ≤ δ / 2 := by
    have h1 : τ ≤ δ / (2 * d.C_piece) := hτ_le_req.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [d.hCpiece1] : 0 ≤ d.C_piece)
    have h3 : d.C_piece * (δ / (2 * d.C_piece)) = δ / 2 := by
      field_simp [(by linarith only [d.hCpiece1] : d.C_piece ≠ 0)]
    linarith only [h2, h3]
  have hL_le_dend : L ≤ d.d_end := by
    have h1 := rpow_neg_le_inv_of_pow_le (m := 3) (by norm_num) hN1 (inv_pos.mpr d.hd_end_pos)
      (by norm_num : (1 : ℝ) / (3 : ℕ) ≤ 2 / 5) hN_L
    simpa [L, inv_inv, neg_div] using h1
  -- Build `F₀_half`, `μ`, `F_half`, `Φ'`, `Φ`, `B`, `b`.
  have hf_range_ext : ∀ s : Fin M₀, ∀ t ∈ Icc (d.a' s - τ) (d.b' s + τ), δ ≤ d.f s t ∧ d.f s t ≤ 1 - δ :=
    h4_f_range_ext d hδ0 hδ_100 hH hM₀ hτ0 hτ_ℓ hτ_Cpiece
  obtain ⟨F₀_half, c_win, hF₀_cd, hF₀_left, hF₀_right, hF₀_main, hF₀_gap, hF₀_range,
      hF₀_off, hF₀_on⟩ :=
    teleBlend_half_props hM₀ d.a' d.b' d.gapL d.gapR d.uL d.uR d.f d.qGap δ τ d.C_piece d.C_chi
      hτ0 hτ1 d.hCpiece1 d.hCchi1 d.hgap0 d.hgap_end d.hgapR_eq d.hgapL_eq d.hab'_lt
      (fun j => lt_of_lt_of_le hτ_ℓ (d.hℓ_min_le j))
      d.hchi_bd d.hf_cd d.hq_cd d.hf_bd d.hq_bd d.hu_bd
      (by rw [d.huL0]; exact ⟨by linarith only [hδ0], by linarith only [hδ_100]⟩)
      (by rw [d.huR_end]; exact ⟨by linarith only [hδ_100], by linarith only [hδ0]⟩)
      d.hq_range_δ hf_range_ext
  let β : Fin M₀ → ℝ := fun s => d.κ s * (d.γ (d.ord s).1 - d.σ_v (d.ord s).1 / 8)
  obtain ⟨μ, hμ_Ico, hμ_phase, hμ_half⟩ :=
    exists_phase_bumps d.gapL d.gapR d.p d.hgap_pos d.hgap0 d.hgap_end d.hgap_order d.hgap_mono
      (fun t => (N : ℝ) * F₀_half t) (continuous_const.mul hF₀_cd.continuous) β
  obtain ⟨hbump_cd, hbump_bd, hbump_nn⟩ := hbump_props μ hμ_Ico
  let F_half : ℝ → ℝ := fun t => (N : ℝ) * F₀_half t + ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t
  have hFhalf_cd : ContDiff ℝ 4 F_half := (contDiff_const.mul hF₀_cd).add hbump_cd
  have hψ_supp : ∀ (j : Fin (M₀ + 1)) (t : ℝ),
      (t ≤ d.gapL j + (d.gapR j - d.gapL j) / 3 ∨ d.gapL j + 2 * (d.gapR j - d.gapL j) / 3 ≤ t) →
      ψ_gap j t = 0 := by
    intro j t ht
    have hℓ : 0 < d.gapR j - d.gapL j := sub_pos.mpr (d.hgap_pos j)
    dsimp only [ψ_gap]
    rcases ht with hle | hge
    · by_cases heq : t = d.gapL j + (d.gapR j - d.gapL j) / 3
      · subst heq; simp [betaBump, bumpPoly]
      · rw [betaBump_eq_zero_of_lt (div_neg_of_neg_of_pos (by linarith only [lt_of_le_of_ne hle heq])
          (by positivity)), mul_zero]
    · by_cases heq : t = d.gapL j + 2 * (d.gapR j - d.gapL j) / 3
      · subst heq
        have h1 : (d.gapL j + 2 * (d.gapR j - d.gapL j) / 3 - (d.gapL j + (d.gapR j - d.gapL j) / 3)) /
            ((d.gapR j - d.gapL j) / 3) = 1 := by field_simp [hℓ.ne']; ring
        rw [h1]; simp [betaBump, bumpPoly]
      · rw [betaBump_eq_zero_of_gt ((one_lt_div (by positivity)).mpr
          (by linarith only [lt_of_le_of_ne hge (Ne.symm heq)])), mul_zero]
  have hgapL_nn : ∀ j : Fin (M₀ + 1), 0 ≤ d.gapL j := fun j => by
    by_cases hj0 : j.val = 0
    · rw [show j = 0 from Fin.ext hj0, d.hgap0]
    · linarith only [d.hgap_pos 0, d.hgap_mono 0 j (Nat.pos_of_ne_zero hj0), d.hgap0]
  have hgapR_le : ∀ j : Fin (M₀ + 1), d.gapR j ≤ 1 / 2 := fun j => by
    by_cases hjl : j.val = M₀
    · rw [show j = ⟨M₀, Nat.lt_succ_self M₀⟩ from Fin.ext hjl, d.hgap_end]
    · have hjlt : j.val < M₀ := by have := j.isLt; omega
      linarith only [d.hgap_pos ⟨M₀, Nat.lt_succ_self M₀⟩,
        d.hgap_mono j ⟨M₀, Nat.lt_succ_self M₀⟩ hjlt, d.hgap_end]
  have hFhalf_left : ∀ t ∈ Icc (0 : ℝ) τ, F_half t = (N : ℝ) * d.uL 0 := by
    intro t ht
    dsimp only [F_half]
    rw [hF₀_left t ht]
    have h0 : ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t = 0 := Finset.sum_eq_zero fun j _ => by
      have hℓj : 6 * τ < d.gapR j - d.gapL j := lt_of_lt_of_le hτ_ℓ (d.hℓ_min_le j)
      rw [hψ_supp j t (Or.inl (by linarith only [ht.2, hgapL_nn j, hℓj, hτ0])), mul_zero]
    rw [h0, add_zero]
  have hFhalf_right : ∀ t ∈ Icc (1 / 2 - τ) (1 / 2),
      F_half t = (N : ℝ) * d.uR ⟨M₀, Nat.lt_succ_self M₀⟩ := by
    intro t ht
    dsimp only [F_half]
    rw [hF₀_right t ht]
    have h0 : ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t = 0 := Finset.sum_eq_zero fun j _ => by
      have hℓj : 6 * τ < d.gapR j - d.gapL j := lt_of_lt_of_le hτ_ℓ (d.hℓ_min_le j)
      rw [hψ_supp j t (Or.inr (by linarith only [ht.1, hgapR_le j, hℓj, hτ0])), mul_zero]
    rw [h0, add_zero]
  let Φ' : ℝ → ℝ := evenPeriodic F_half
  have hΦ'_cd : ContDiff ℝ 4 Φ' :=
    contDiff_evenPeriodic (n := 4) hτ0 hτ_small hFhalf_cd hFhalf_left hFhalf_right
  have hΦ'_per : Function.Periodic Φ' 1 := evenPeriodic_periodic F_half
  have hΦ'_symm : ∀ t, Φ' (1 - t) = Φ' t := evenPeriodic_symm F_half
  let Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Φ' s
  let B : ℝ → ℂ := fun t => (d.A t : ℂ) * e (Φ t)
  let b : ℤ → ℝ := fun k => (∫ t in (0 : ℝ)..1, B t * e (-(k : ℝ) * t)).re
  have hCbump_δ : C_bump ≤ (δ / 2) * (N : ℝ) := by
    have h1 := (div_le_iff₀ hδ0).mp hN_bump_δ; linarith only [h1]
  have hFhalf_range : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      (δ / 2) * (N : ℝ) ≤ F_half t ∧ F_half t ≤ (1 - δ / 2) * (N : ℝ) := by
    intro t ht
    have h1 := hF₀_range t ht
    have h2 : |∑ j : Fin (M₀ + 1), μ j * ψ_gap j t| ≤ C_bump := by
      simpa using hbump_bd t ht 0 (by norm_num)
    have h3 : 0 ≤ ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t := hbump_nn t
    dsimp only [F_half]
    have hmul1 : δ * (N : ℝ) ≤ (N : ℝ) * F₀_half t := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1.1 hN_pos.le
    have hmul2 : (N : ℝ) * F₀_half t ≤ (1 - δ) * (N : ℝ) := by
      rw [mul_comm (1 - δ)]; exact mul_le_mul_of_nonneg_left h1.2 hN_pos.le
    exact ⟨by linarith only [hmul1, h3, mul_pos hδ0 hN_pos],
      by linarith only [hmul2, (abs_le.mp h2).2, hCbump_δ]⟩
  have hΦ'_range : ∀ t : ℝ, (δ / 2) * (N : ℝ) ≤ Φ' t ∧ Φ' t ≤ (1 - δ / 2) * (N : ℝ) := by
    intro t
    unfold Φ' evenPeriodic
    split_ifs with hle
    · exact hFhalf_range (Int.fract t) ⟨Int.fract_nonneg t, hle⟩
    · exact hFhalf_range (1 - Int.fract t) ⟨by linarith only [Int.fract_lt_one t], by linarith only [hle]⟩
  have hΦ'_half_int : ∃ M : ℤ, 2 * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), Φ' t) = (M : ℝ) := by
    obtain ⟨M, hM⟩ := hμ_half
    refine ⟨M, ?_⟩
    have hcongr : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Φ' t = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F_half t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      exact evenPeriodic_eq_on_Icc ht.1 ht.2
    rw [hcongr]; exact hM
  have hFhalf_deriv_off : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      (∀ p : Fin P, t ∉ Icc (c_win p) (c_win p + τ)) →
      ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j F_half t| ≤ C_ψ * (N : ℝ) := by
    intro t ht hoff j hj1 hj4
    have hadd : iteratedDeriv j F_half t =
        (N : ℝ) * iteratedDeriv j F₀_half t +
        iteratedDeriv j (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s) t := by
      have h1 := iteratedDeriv_add (n := j) (x := t)
        (((contDiff_const (c := (N : ℝ))).mul hF₀_cd).of_le (by exact_mod_cast hj4)).contDiffAt
        (hbump_cd.of_le (by exact_mod_cast hj4)).contDiffAt
      change iteratedDeriv j ((fun s => (N : ℝ) * F₀_half s) +
        (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s)) t = _
      rw [h1, iteratedDeriv_const_mul_field]
    rw [hadd]
    have h1 := hF₀_off t ht hoff j hj1 hj4
    have h2 : |iteratedDeriv j (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s) t| ≤ C_bump :=
      hbump_bd t ht j hj4
    calc |(N : ℝ) * iteratedDeriv j F₀_half t +
            iteratedDeriv j (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s) t|
        ≤ |(N : ℝ) * iteratedDeriv j F₀_half t| +
            |iteratedDeriv j (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s) t| := abs_add_le _ _
      _ ≤ (N : ℝ) * d.C_piece + C_bump := by
          rw [abs_mul, abs_of_pos hN_pos]
          linarith only [mul_le_mul_of_nonneg_left h1 hN_pos.le, h2]
      _ ≤ C_ψ * (N : ℝ) := by
          have hCp_le : d.C_piece ≤ 64 * d.C_chi * d.C_piece := by
            nlinarith only [d.hCchi1, d.hCpiece1]
          have h1' : (N : ℝ) * d.C_piece ≤ (N : ℝ) * (64 * d.C_chi * d.C_piece) :=
            mul_le_mul_of_nonneg_left hCp_le hN_pos.le
          have h2' : C_bump ≤ C_bump * (N : ℝ) := by nlinarith only [hCbump1, hN1]
          dsimp only [C_ψ]; linarith only [h1', h2']
  have hFhalf_deriv_on : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j F_half t| ≤ C_ψ * (N : ℝ) * τ⁻¹ ^ j := by
    intro t ht j hj1 hj4
    have hadd : iteratedDeriv j F_half t =
        (N : ℝ) * iteratedDeriv j F₀_half t +
        iteratedDeriv j (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s) t := by
      have h1 := iteratedDeriv_add (n := j) (x := t)
        (((contDiff_const (c := (N : ℝ))).mul hF₀_cd).of_le (by exact_mod_cast hj4)).contDiffAt
        (hbump_cd.of_le (by exact_mod_cast hj4)).contDiffAt
      change iteratedDeriv j ((fun s => (N : ℝ) * F₀_half s) +
        (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s)) t = _
      rw [h1, iteratedDeriv_const_mul_field]
    rw [hadd]
    have h1 := hF₀_on t ht j hj1 hj4
    have h2 : |iteratedDeriv j (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s) t| ≤ C_bump :=
      hbump_bd t ht j hj4
    have h1le_pow : 1 ≤ τ⁻¹ ^ j := one_le_pow₀ ((one_le_inv₀ hτ0).mpr hτ1)
    calc |(N : ℝ) * iteratedDeriv j F₀_half t +
            iteratedDeriv j (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s) t|
        ≤ |(N : ℝ) * iteratedDeriv j F₀_half t| +
            |iteratedDeriv j (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s) t| := abs_add_le _ _
      _ ≤ (N : ℝ) * (64 * d.C_chi * d.C_piece * τ⁻¹ ^ j) + C_bump := by
          rw [abs_mul, abs_of_pos hN_pos]
          linarith only [mul_le_mul_of_nonneg_left h1 hN_pos.le, h2]
      _ ≤ (N : ℝ) * (64 * d.C_chi * d.C_piece * τ⁻¹ ^ j) + C_bump * ((N : ℝ) * τ⁻¹ ^ j) := by
          have hge1 : (1 : ℝ) ≤ (N : ℝ) * τ⁻¹ ^ j := by nlinarith only [hN1, h1le_pow]
          linarith only [mul_le_mul_of_nonneg_left hge1 (by linarith only [hCbump1] : 0 ≤ C_bump)]
      _ = C_ψ * (N : ℝ) * τ⁻¹ ^ j := by dsimp only [C_ψ]; ring
  obtain ⟨slivL, slivR, hsliv_le, hsliv_w, hΦ'_off, hΦ'_on⟩ :=
    h4_evenPeriodic_sliver_bounds hτ0 hτ_small hCψ1 hN_pos hFhalf_cd
      hFhalf_left hFhalf_right hFhalf_deriv_off hFhalf_deriv_on
  obtain ⟨hb_half, hsum_abs, hhasSum, htail_raw⟩ :=
    tail_summable_and_bound hδ0 (by linarith only [hδ_100]) hN_lo hτ0 hτ1 d.hCA1 hCψ1
      d.hA_cd d.hA_per d.hA_symm d.hA_deriv_bd hΦ'_cd hΦ'_per hΦ'_symm
      hΦ'_half_int hΦ'_range hsliv_le hsliv_w hΦ'_off hΦ'_on
  refine ⟨B, b, ?_, ?_, hsum_abs, hhasSum, ?_⟩
  · intro t
    have hnormB : ‖B t‖ = d.A t := by
      dsimp only [B]
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith only [(d.hA_bounds t).1])]
    rw [hnormB]
    exact ⟨(d.hA_bounds t).1, (d.hA_bounds t).2.trans
      (by linarith only [mul_le_mul_of_nonneg_right hC₁_le_C₂ hδ0.le])⟩
  · intro k _hk
    have hΦ1 : ∀ t, HasDerivAt Φ (Φ' t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hΦ'_cd.continuous.intervalIntegrable 0 t)
        (hΦ'_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hΦ'_cd.continuous.continuousAt
    have hΦ2 : ∀ t, HasDerivAt Φ' (deriv Φ' t) t := fun t =>
      (hΦ'_cd.differentiable (by norm_num) t).hasDerivAt
    have hΦ2c : Continuous (deriv Φ') := hΦ'_cd.continuous_deriv (by norm_num)
    have hΦ_main : ∀ s : Fin M₀, ∀ t ∈ Icc (d.a' s) (d.b' s), Φ' t = (N : ℝ) * d.f s t := by
      intro s t ht
      have ht0 : 0 ≤ t := by linarith only [ht.1, d.ha'_pos s]
      have ht1 : t ≤ 1 / 2 := by linarith only [ht.2, d.hb'_half s]
      rw [show Φ' t = F_half t from evenPeriodic_eq_on_Icc ht0 ht1]
      dsimp only [F_half]
      rw [hF₀_main s t ht]
      have h0 : ∑ j : Fin (M₀ + 1), μ j * ψ_gap j t = 0 := Finset.sum_eq_zero fun j _ => by
        rcases le_or_gt j.val s.val with hle | hgt
        · have hge : d.gapR j ≤ d.a' s := by
            rcases eq_or_lt_of_le hle with heq | hlt
            · rw [show j = s.castSucc from Fin.ext heq, d.hgapR_eq s]
            · linarith only [d.hgap_mono j s.castSucc hlt, d.hgap_pos s.castSucc, d.hgapR_eq s]
          rw [hψ_supp j t (Or.inr (by linarith only [ht.1, hge, d.hgap_pos j])), mul_zero]
        · have hle' : d.b' s ≤ d.gapL j := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt
            · rw [show j = s.succ from Fin.ext heq.symm, d.hgapL_eq s]
            · linarith only [d.hgap_mono s.succ j hlt, d.hgap_pos s.succ, d.hgapL_eq s]
          rw [hψ_supp j t (Or.inl (by linarith only [ht.2, hle', d.hgap_pos j])), mul_zero]
      rw [h0, add_zero]
    have hΦ_phase : ∀ s : Fin M₀, ∃ q : ℤ,
        Φ (d.p s) = d.κ s * (d.γ (d.ord s).1 - d.σ_v (d.ord s).1 / 8) + (q : ℝ) := by
      intro s
      obtain ⟨q, hq⟩ := hμ_phase s
      refine ⟨q, ?_⟩
      have hcongr : Φ (d.p s) = ∫ t in (0 : ℝ)..(d.p s), F_half t := by
        dsimp only [Φ]
        refine intervalIntegral.integral_congr fun t ht => ?_
        have hp0 : 0 ≤ d.p s := by linarith only [(d.hp_in s).1, d.ha'_pos s]
        have hp1 : d.p s ≤ 1 / 2 := by linarith only [(d.hp_in s).2, d.hb'_half s]
        rw [uIcc_of_le hp0] at ht
        exact evenPeriodic_eq_on_Icc ht.1 (ht.2.trans hp1)
      rw [hcongr]; exact hq
    have hΦ_curv : ∀ j : Fin (M₀ + 1), ∀ t ∈ Icc (d.gapL j + 2 * τ) (d.gapR j - 2 * τ),
        (N : ℝ) / (2 * (C₁ + 5) * δ) ≤ deriv Φ' t := by
      intro j t ht
      have hopen : d.gapL j + 2 * τ < d.gapR j - 2 * τ := by
        linarith only [hτ_ℓ, d.hℓ_min_le j, hτ0]
      have hderiv_F₀ : deriv F₀_half t = (1 - 4 * δ) / d.L_gap := by
        refine eq_on_Icc_of_eq_on_Ioo hopen (hF₀_cd.continuous_deriv (by norm_num))
          continuous_const (fun u hu => ?_) t ht
        have hev : F₀_half =ᶠ[𝓝 u] d.qGap j := by
          filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
          exact hF₀_gap j s ⟨hs.1.le, hs.2.le⟩
        rw [hev.deriv_eq]
        have hdq : HasDerivAt (d.qGap j) ((1 - 4 * δ) / d.L_gap) u := by
          have hfn : d.qGap j = fun x => d.uL j + ((1 - 4 * δ) / d.L_gap) * (x - d.gapL j) :=
            funext (d.hq_def j)
          rw [hfn]
          have := ((hasDerivAt_id u).fun_sub (hasDerivAt_const u (d.gapL j))).const_mul
            ((1 - 4 * δ) / d.L_gap)
          simpa using this.const_add (d.uL j)
        exact hdq.deriv
      have hderiv_Φ' : deriv Φ' t = (N : ℝ) * ((1 - 4 * δ) / d.L_gap) +
          deriv (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s) t := by
        have ht0 : 0 < t := by linarith only [ht.1, hgapL_nn j, hτ0]
        have ht1 : t < 1 / 2 := by linarith only [ht.2, hgapR_le j, hτ0]
        have heq := iteratedDeriv_evenPeriodic_left (g := F_half) ht0 ht1 1
        simp only [iteratedDeriv_one] at heq
        rw [heq]
        have hd : HasDerivAt F_half ((N : ℝ) * deriv F₀_half t +
            deriv (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s) t) t :=
          (((hF₀_cd.differentiable (by norm_num) t).hasDerivAt).const_mul (N : ℝ)).fun_add
            ((hbump_cd.differentiable (by norm_num) t).hasDerivAt)
        rw [hd.deriv, hderiv_F₀]
      rw [hderiv_Φ']
      have hb1 : |deriv (fun s => ∑ i : Fin (M₀ + 1), μ i * ψ_gap i s) t| ≤ C_bump := by
        simpa [iteratedDeriv_one] using hbump_bd t
          ⟨by linarith only [ht.1, hgapL_nn j, hτ0], by linarith only [ht.2, hgapR_le j, hτ0]⟩
          1 (by norm_num)
      have hb_curv : C_bump ≤ (1 / 2 : ℝ) * ((N : ℝ) * ((1 - 4 * δ) / d.L_gap)) := by
        have h1 := (div_le_iff₀ (by linarith only [hδ_100] : 0 < 1 - 4 * δ)).mp hN_bump_curv
        have h2 : 2 * C_bump ≤ (N : ℝ) * ((1 - 4 * δ) / d.L_gap) := by
          rw [mul_div_assoc', le_div_iff₀ d.hLgap_pos]; linarith only [h1]
        linarith only [h2]
      have hhalf_ge : (N : ℝ) / (2 * (C₁ + 5) * δ) ≤ (1 / 2 : ℝ) * ((N : ℝ) * ((1 - 4 * δ) / d.L_gap)) := by
        have h1 := mul_le_mul_of_nonneg_left d.hslope_ge hN_pos.le
        have h2 : (N : ℝ) / (2 * (C₁ + 5) * δ) = (1 / 2 : ℝ) * ((N : ℝ) * (1 / ((C₁ + 5) * δ))) := by
          rw [show 2 * (C₁ + 5) * δ = 2 * ((C₁ + 5) * δ) by ring, div_mul_eq_div_div]; ring
        linarith only [h1, h2]
      linarith only [(abs_le.mp hb1).1, hb_curv, hhalf_ge]
    have hΦ_gap_range : ∀ j : Fin (M₀ + 1), ∀ t ∈ Icc (d.gapL j + 2 * τ) (d.gapR j - 2 * τ),
        (N : ℝ) * d.uL j - (d.c_gap / 2) * (N : ℝ) ≤ Φ' t ∧
          Φ' t ≤ (N : ℝ) * d.uR j + (d.c_gap / 2) * (N : ℝ) := by
      intro j t ht
      have ht_in : t ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨by linarith only [ht.1, hgapL_nn j, hτ0], by linarith only [ht.2, hgapR_le j, hτ0]⟩
      rw [show Φ' t = F_half t from evenPeriodic_eq_on_Icc ht_in.1 ht_in.2]
      dsimp only [F_half]
      rw [hF₀_gap j t ht]
      have hqu := d.hq_range_u j t ⟨by linarith only [ht.1, hτ0], by linarith only [ht.2, hτ0]⟩
      have hb0 : |∑ i : Fin (M₀ + 1), μ i * ψ_gap i t| ≤ C_bump := by
        simpa using hbump_bd t ht_in 0 (by norm_num)
      have hb_gap : C_bump ≤ (d.c_gap / 2) * (N : ℝ) := by
        have h1 := (div_le_iff₀ d.hc_gap_pos).mp hN_bump_gap; linarith only [h1]
      have hm1 : (N : ℝ) * d.uL j ≤ (N : ℝ) * d.qGap j t := mul_le_mul_of_nonneg_left hqu.1 hN_pos.le
      have hm2 : (N : ℝ) * d.qGap j t ≤ (N : ℝ) * d.uR j := mul_le_mul_of_nonneg_left hqu.2 hN_pos.le
      exact ⟨by linarith only [hm1, (abs_le.mp hb0).1, hb_gap],
        by linarith only [hm2, (abs_le.mp hb0).2, hb_gap]⟩
    have hA_tv_gap : ∀ j : Fin (M₀ + 1), |d.A (d.gapR j - 2 * τ)| +
        ∫ t in (d.gapL j + 2 * τ)..(d.gapR j - 2 * τ), |deriv d.A t| ≤ 1 + 3 * C₁ * δ := by
      intro j
      refine d.hA_tv_all (d.gapL j + 2 * τ) (d.gapR j - 2 * τ)
        (by linarith only [hgapL_nn j, hτ0])
        (by linarith only [hτ_ℓ, d.hℓ_min_le j, hτ0])
        (by linarith only [hgapR_le j, hτ0]) fun s => ?_
      rcases le_or_gt j.val s.val with hle | hgt
      · left
        have hge : d.gapR j ≤ d.a' s := by
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [show j = s.castSucc from Fin.ext heq, d.hgapR_eq s]
          · linarith only [d.hgap_mono j s.castSucc hlt, d.hgap_pos s.castSucc, d.hgapR_eq s]
        linarith only [hge, hτ0]
      · right
        have hle' : d.b' s ≤ d.gapL j := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt
          · rw [show j = s.succ from Fin.ext heq.symm, d.hgapL_eq s]
          · linarith only [d.hgap_mono s.succ j hlt, d.hgap_pos s.succ, d.hgapL_eq s]
        linarith only [hle', hτ0]
    have herr_small : 2 * Real.sqrt (N : ℝ) *
        (2 * ((r * H : ℕ) : ℝ) *
          (6 / (Real.pi * (N : ℝ) * L) + (2 * Real.pi * d.C_piece / 3) * (N : ℝ) * L ^ 4 +
            2 / (Real.pi * d.ρ_end * (N : ℝ))) +
         ((r * H + 1 : ℕ) : ℝ) * (8 / (Real.pi * d.c_gap * (N : ℝ))) +
         8 * ((r * H + 1 : ℕ) : ℝ) * τ) ≤ Real.sqrt δ :=
      h4_err_small hδ0 d.hCpiece1 d.hρ_end0 d.hc_gap_pos hN1 rfl hEconst_pos hN_err rfl rfl
    have hb_k_eq : b (k : ℤ) =
        2 * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), (d.A t : ℂ) * e (Φ t - (k : ℝ) * t)).re := by
      have h1 := hb_half (k : ℤ)
      change b (k : ℤ) = 2 * (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        (d.A t : ℂ) * e (Φ t - ((k : ℤ) : ℝ) * t)).re at h1
      simpa only [Int.cast_natCast] using h1
    exact main_coeff_estimate hH hδ0 hδ_100 hC₁ hC₁δ hC₂_ge d.hε0 d.hε_r d.hε_δ
      d.hρ_end0 d.hρ_end_Δ d.hc_gap_pos (by linarith only [d.hCpiece1]) hsup
      d.hw_pos d.hw_lt1 d.hσv_pm d.hσv_eq d.hc_polar
      d.hκ_pm d.hκ_rep d.hamp_eq d.hamp_bd (fun s => (d.hab'_lt s).le) d.hp_in
      d.hgap0 d.hgap_end d.hgapR_eq d.hgapL_eq d.hu_len d.hu_adj d.hα_end
      d.hg_def d.hg_deriv d.hfg d.hf_cd d.hf_deriv d.hend d.hf_range
      (fun s t ht => d.hf_bd s t ⟨by linarith only [ht.1, d.ha'_pos s],
        by linarith only [ht.2, d.hb'_half s]⟩ 2 (by norm_num))
      hN_pos hτ0 hL0 (fun j => by linarith only [hτ_ℓ, d.hℓ_min_le j, hτ0])
      (fun s u hu1 hu2 => ⟨by linarith only [(d.hd_end_prop s u hu1 hu2).1, hL_le_dend],
        by linarith only [(d.hd_end_prop s u hu1 hu2).2, hL_le_dend]⟩)
      (d.hA_cd.of_le (by norm_num)) d.hA_bounds d.hA_amp hA_tv_gap
      hΦ1 hΦ2 hΦ2c hΦ_main hΦ_phase hΦ_curv hΦ_gap_range
      hb_k_eq herr_small
  · have hC0nn : 0 ≤ C₀_tail := by
      have h1 : 0 ≤ d.C_A := by linarith only [d.hCA1]
      have h2 : 0 ≤ C_ψ := by linarith only [hCψ1]
      dsimp only [C₀_tail]; positivity
    exact htail_raw.trans (h4_tail_calc (Q := Q) hC0nn hδ0 hN1 rfl)
