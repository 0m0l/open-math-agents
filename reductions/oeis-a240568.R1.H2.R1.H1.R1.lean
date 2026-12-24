-- Credit: Pierre Dusart, Explicit estimates of some functions over primes, DOI 10.1007/s11139-016-9839-4, covering the cited theta and prime-counting bounds.
-- Credit: @MBimrose
import OMAReductions.R_oeis_a240568_R1_H2_R1
import Mathlib

/-!
# Substantive reduction of `oeis-a240568.R1.H2.R1.H1`

The target is Dusart's explicit π-upper bound with constant `12311/10000`
for all `x ≥ 6`.  This reduction isolates the analytic core in a quadratic
theta error estimate (Dusart's Thm 4.2 `η = 1/5` row at `a = 3594641`) and a
finite transition range below the explicit threshold produced by our
six-term Abel-telescope bridge `theta_quadratic_to_pi_tail_explicit`.

* `H1`: `|θ(x) - x| ≤ (1/5) x / log² x` for `x ≥ 3594641`;
* `H2`: the π-upper inequality on the finite initial interval
  `6 ≤ x < X(1/5, 3594641)`, where `X` is the explicit threshold from the
  bridge (`tailThreshold`).
The main theorem invokes the bridge on `[X, ∞)` and `H2` below `X`.
-/


/-!
# Generalized quadratic-theta to Mandl-tail bridge

This file generalizes the six-term telescope bridge for a quadratic theta error
`|θ(x) - x| ≤ η x / log² x` to an arbitrary small parameter `η > 0`
(in particular Dusart's `η = 1/5`).  It also bounds the initial Abel integral
on `[2, B]` explicitly from Chebyshev's upper bound `θ x ≤ log 4 * x`, and
obtains a fully explicit threshold `X(η, a)` depending only on `η` and `a`.
-/

namespace OMA.A240568.EtaBridge

open Real Chebyshev MeasureTheory Filter

/-- A quadratic error estimate for `θ`: `|θ(x) - x| ≤ η x / log² x` from `a` on. -/
private def ThetaQuadratic (eta a : ℝ) : Prop :=
  ∀ x : ℝ, a ≤ x → |Chebyshev.theta x - x| ≤ eta * x / (Real.log x) ^ 2

/-- Target upper envelope. -/
private noncomputable def piUpper (x : ℝ) : ℝ :=
  x / (Real.log x - 1 - (12311 / 10000 : ℝ) / Real.log x)

/-- Tail form of the Mandl inequality from `X` onward. -/
private def PiTail (X : ℝ) : Prop :=
  ∀ x : ℝ, X ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ piUpper x

/-- Remainder coefficient of the six-term telescope for `I₂ + η I₄`. -/
private noncomputable def remCoef (eta : ℝ) : ℝ := 720 + 120 * eta

/-- Truncated target coefficients `c_k` for `1/(L - 1 - b/L)`, `k = 1..6`. -/
private noncomputable def targetCoeff (b L : ℝ) : ℝ :=
  1 / L + 1 / L ^ 2 + (1 + b) / L ^ 3 + (1 + 2 * b) / L ^ 4 +
    (1 + 3 * b + b ^ 2) / L ^ 5 + (1 + 4 * b + 3 * b ^ 2) / L ^ 6

/-- Main upper terms from `θ(x)/log x + ∫ 1/log² + η ∫ 1/log⁴`. -/
private noncomputable def upperCoeff (eta L : ℝ) : ℝ :=
  1 / L + 1 / L ^ 2 + (2 + eta) / L ^ 3 + (6 + eta) / L ^ 4 +
    (24 + 4 * eta) / L ^ 5 + (120 + 20 * eta) / L ^ 6

/-- Polynomial numerator after multiplying `targetCoeff - upperCoeff` by `L^6`. -/
private noncomputable def marginPoly (eta b L : ℝ) : ℝ :=
  (b - 1 - eta) * L ^ 3 + (1 + 2 * b - 6 - eta) * L ^ 2 +
    (1 + 3 * b + b ^ 2 - (24 + 4 * eta)) * L +
    (1 + 4 * b + 3 * b ^ 2 - (120 + 20 * eta))

private noncomputable def b0 : ℝ := 12311 / 10000

/-- Explicit log-cutoff: large enough that the quartic margin is at least `1`
for every `η ∈ (0, 2311/10000)`. -/
private noncomputable def tailL0 (eta : ℝ) : ℝ :=
  max 1000 (4 / (2311 / 10000 - eta))

/-- Explicit large cutoff `B = max a (exp L0)`. -/
private noncomputable def tailB (eta a : ℝ) : ℝ :=
  max a (Real.exp (tailL0 eta))

/-- Fully explicit threshold `X(η, a)`: the larger of `B` and the eighth power
needed to absorb the initial Abel integral `∫_2^B θ(t)/(t log² t) dt`. -/
private noncomputable def tailThreshold (eta a : ℝ) : ℝ :=
  max (tailB eta a)
    ((4 * Real.log 4 * (8 : ℝ) ^ 7 * tailB eta a) ^ (8 : ℕ))

/-- Margin lemma: for `0 < η < b0 - 1`, the quartic margin is at least `1`
as soon as `L ≥ tailL0 η`. -/
private lemma margin_ge_one {eta L : ℝ} (heta0 : 0 < eta) (heta : eta < 2311 / 10000)
    (hL : tailL0 eta ≤ L) :
    1 ≤ marginPoly eta b0 L * L - remCoef eta * (19 / 12) := by
  have hδpos : 0 < 2311 / 10000 - eta := by linarith
  have hLmax : 1000 ≤ L ∧ 4 / (2311 / 10000 - eta) ≤ L := by
    constructor
    · exact le_trans (le_max_left _ _) hL
    · exact le_trans (le_max_right _ _) hL
  have hδL : 4 ≤ (2311 / 10000 - eta) * L := by
    have hm := mul_le_mul_of_nonneg_left hLmax.2 hδpos.le
    have hq : (2311 / 10000 - eta) * (4 / (2311 / 10000 - eta)) = 4 := by
      rw [mul_div_cancel₀ _ (ne_of_gt hδpos)]
    rwa [hq] at hm
  have hL1000 : 1000 ≤ L := hLmax.1
  have hLnonneg : 0 ≤ L := by linarith
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have hL3 : 0 ≤ L ^ 3 := pow_nonneg hLnonneg 3
  have hc3lo : -3 ≤ 1 + 2 * b0 - 6 - eta := by
    simp only [b0]; linarith
  have hc2lo : -19 ≤ 1 + 3 * b0 + b0 ^ 2 - (24 + 4 * eta) := by
    simp only [b0]; linarith
  have hc1lo : -115 ≤ 1 + 4 * b0 + 3 * b0 ^ 2 - (120 + 20 * eta) := by
    simp only [b0]; linarith
  have hc0lo : -1200 ≤ -(remCoef eta * (19 / 12)) := by
    simp only [remCoef]; linarith
  have hmul3 : (-3) * L ^ 3 ≤ (1 + 2 * b0 - 6 - eta) * L ^ 3 :=
    mul_le_mul_of_nonneg_right hc3lo hL3
  have hmul2 : (-19) * L ^ 2 ≤ (1 + 3 * b0 + b0 ^ 2 - (24 + 4 * eta)) * L ^ 2 :=
    mul_le_mul_of_nonneg_right hc2lo hL2
  have hmul1 : (-115) * L ≤ (1 + 4 * b0 + 3 * b0 ^ 2 - (120 + 20 * eta)) * L :=
    mul_le_mul_of_nonneg_right hc1lo hLnonneg
  have hδL4 : (4 : ℝ) * L ^ 3 ≤ (b0 - 1 - eta) * L ^ 4 := by
    have hb : b0 - 1 - eta = 2311 / 10000 - eta := by simp only [b0]; ring
    rw [hb]
    have h4 : (2311 / 10000 - eta) * L ^ 4 =
        ((2311 / 10000 - eta) * L) * L ^ 3 := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right hδL hL3
  have hpoly : marginPoly eta b0 L * L - remCoef eta * (19 / 12) =
      (b0 - 1 - eta) * L ^ 4 + (1 + 2 * b0 - 6 - eta) * L ^ 3 +
        (1 + 3 * b0 + b0 ^ 2 - (24 + 4 * eta)) * L ^ 2 +
        (1 + 4 * b0 + 3 * b0 ^ 2 - (120 + 20 * eta)) * L -
        remCoef eta * (19 / 12) := by
    simp only [marginPoly]; ring
  rw [hpoly]
  have hlow : (1 : ℝ) ≤ L ^ 3 - 19 * L ^ 2 - 115 * L - 1200 := by
    nlinarith [sq_nonneg (L - 1000), mul_nonneg (sq_nonneg (L - 1000)) hLnonneg]
  linarith

/-! ## Derivative of the six-term telescope -/

private lemma deriv_div_log_pow (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => u / (Real.log u) ^ k)
      (1 / (Real.log t) ^ k - (k : ℝ) / (Real.log t) ^ (k + 1)) t := by
  have htne : t ≠ 0 := (by linarith : 0 < t).ne'
  have hlog : HasDerivAt (fun u : ℝ => Real.log u) (1 / t) t := by
    simpa [one_div] using Real.hasDerivAt_log htne
  have hloginv : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have hden : ((fun u : ℝ => Real.log u) ^ k) t ≠ 0 := by
    simp only [Pi.pow_apply]
    exact pow_ne_zero k hloginv
  have h := (hasDerivAt_id t).div (hlog.pow k) hden
  have hfun : (fun u : ℝ => u / (Real.log u) ^ k) =
      id / (fun u : ℝ => Real.log u) ^ k := by
    funext u
    simp [Pi.div_apply]
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, id, one_div]
  have hkpow : Real.log t ^ k = Real.log t ^ (k - 1) * Real.log t := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hkpow]
  field_simp [hloginv]
  rw [pow_succ, ← hkpow, hkpow]
  ring

private lemma intervalIntegrable_one_div_log_pow (k : ℕ) {a b : ℝ}
    (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ k) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  intro x hx
  have hx1 : 1 < x := by
    have hmin : 1 < min a b := lt_min ha hb
    rw [Set.mem_uIcc] at hx
    have hx' : min a b ≤ x := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact le_trans (min_le_left _ _) h1
      · exact le_trans (min_le_right _ _) h1
    linarith
  have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
  exact ContinuousAt.continuousWithinAt <| by
    fun_prop (disch := positivity)

/-- The six-term telescope for the combined integrand `1/log² + η/log⁴`. -/
private noncomputable def telescope (eta t : ℝ) : ℝ :=
  t * (1 / (Real.log t) ^ 2 + 2 / (Real.log t) ^ 3 +
    (6 + eta) / (Real.log t) ^ 4 + (24 + 4 * eta) / (Real.log t) ^ 5 +
    (120 + 20 * eta) / (Real.log t) ^ 6)

private lemma telescope_deriv (eta : ℝ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (telescope eta)
      (1 / (Real.log t) ^ 2 + eta * (1 / (Real.log t) ^ 4) -
        remCoef eta * (1 / (Real.log t) ^ 7)) t := by
  have h2 := (deriv_div_log_pow 2 (by norm_num) ht).const_mul (1 : ℝ)
  have h3 := (deriv_div_log_pow 3 (by norm_num) ht).const_mul (2 : ℝ)
  have h4 := (deriv_div_log_pow 4 (by norm_num) ht).const_mul (6 + eta)
  have h5 := (deriv_div_log_pow 5 (by norm_num) ht).const_mul (24 + 4 * eta)
  have h6 := (deriv_div_log_pow 6 (by norm_num) ht).const_mul (120 + 20 * eta)
  have hsum := (((h2.add h3).add h4).add h5).add h6
  have hfun : telescope eta = fun u : ℝ =>
      1 * (u / (Real.log u) ^ 2) + 2 * (u / (Real.log u) ^ 3) +
      (6 + eta) * (u / (Real.log u) ^ 4) +
      (24 + 4 * eta) * (u / (Real.log u) ^ 5) +
      (120 + 20 * eta) * (u / (Real.log u) ^ 6) := by
    funext u
    simp only [telescope]
    ring
  rw [hfun]
  refine hsum.congr_deriv ?_
  have hLt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  simp only [remCoef]
  field_simp [hLt]
  ring

private lemma intervalIntegrable_telescope_deriv (eta : ℝ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable
      (fun t : ℝ => 1 / (Real.log t) ^ 2 + eta * (1 / (Real.log t) ^ 4) -
        remCoef eta * (1 / (Real.log t) ^ 7)) volume a b := by
  have h2 := intervalIntegrable_one_div_log_pow 2 ha hb
  have h4 := intervalIntegrable_one_div_log_pow 4 ha hb
  have h7 := intervalIntegrable_one_div_log_pow 7 ha hb
  exact (h2.add (h4.const_mul eta)).sub (h7.const_mul (remCoef eta))

private lemma intervalIntegrable_telescope_integrand (eta : ℝ) {a b : ℝ}
    (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable
      (fun t : ℝ => 1 / (Real.log t) ^ 2 + eta * (1 / (Real.log t) ^ 4)) volume a b := by
  exact (intervalIntegrable_one_div_log_pow 2 ha hb).add
    ((intervalIntegrable_one_div_log_pow 4 ha hb).const_mul eta)

/-- Integral estimate from the telescope. -/
private lemma integral_integrand_le_telescope (eta : ℝ) (heta : 0 ≤ eta) {a x : ℝ}
    (ha : 1 < a) (hx : 1 < x) (hax : a ≤ x)
    (hlog : ∀ t ∈ Set.Icc a x, 19 ≤ Real.log t) :
    ∫ t in a..x, (1 / (Real.log t) ^ 2 + eta * (1 / (Real.log t) ^ 4)) ≤
      telescope eta x + remCoef eta * (19 / 12) * x / (Real.log x) ^ 7 := by
  have hx0 : 0 < x := by linarith
  have hex : ∀ t ∈ Set.uIcc a x, HasDerivAt (telescope eta)
      (1 / (Real.log t) ^ 2 + eta * (1 / (Real.log t) ^ 4) -
        remCoef eta * (1 / (Real.log t) ^ 7)) t := by
    intro t ht
    rw [Set.uIcc_of_le hax] at ht
    exact telescope_deriv eta (by linarith [ht.1])
  have hIntDeriv := intervalIntegrable_telescope_deriv eta ha hx
  have hIntMain := intervalIntegrable_telescope_integrand eta ha hx
  have hInt7 : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 7)
      volume a x := intervalIntegrable_one_div_log_pow 7 ha hx
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hex hIntDeriv
  have hsub :
      ∫ t in a..x, (1 / (Real.log t) ^ 2 + eta * (1 / (Real.log t) ^ 4) -
        remCoef eta * (1 / (Real.log t) ^ 7)) =
      (∫ t in a..x, (1 / (Real.log t) ^ 2 + eta * (1 / (Real.log t) ^ 4))) -
        remCoef eta * (∫ t in a..x, 1 / (Real.log t) ^ 7) := by
    rw [intervalIntegral.integral_sub hIntMain (hInt7.const_mul (remCoef eta)),
      intervalIntegral.integral_const_mul]
  rw [hsub] at hFTC
  have htel : telescope eta x - telescope eta a =
      (∫ t in a..x, (1 / (Real.log t) ^ 2 + eta * (1 / (Real.log t) ^ 4))) -
        remCoef eta * (∫ t in a..x, 1 / (Real.log t) ^ 7) := hFTC.symm
  have hta : 0 ≤ telescope eta a := by
    rw [telescope]
    have hloga : 0 < Real.log a := Real.log_pos ha
    have hsum : 0 ≤ 1 / (Real.log a) ^ 2 + 2 / (Real.log a) ^ 3 +
        (6 + eta) / (Real.log a) ^ 4 + (24 + 4 * eta) / (Real.log a) ^ 5 +
        (120 + 20 * eta) / (Real.log a) ^ 6 := by
      positivity
    exact mul_nonneg (by linarith) hsum
  -- Bound the last integral via the derivative of `t / log^7 t`.
  have hderiv7 : ∀ t ∈ Set.uIcc a x, HasDerivAt (fun u : ℝ => u / (Real.log u) ^ 7)
      ((1 / (Real.log t) ^ 7) * (1 - 7 / Real.log t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hax] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hd := deriv_div_log_pow 7 (by norm_num) ht1
    convert hd using 1
    field_simp
    ring
  have hIntDeriv7 : IntervalIntegrable
      (fun t : ℝ => (1 / (Real.log t) ^ 7) * (1 - 7 / Real.log t)) volume a x := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.mem_uIcc] at ht
    have ht1 : 1 < t := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith [h1]
      · linarith [h2]
    have hlogt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
    exact ContinuousAt.continuousWithinAt <| by
      fun_prop (disch := positivity)
  have hFTC7 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv7 hIntDeriv7
  have hfrac : ∀ t ∈ Set.Icc a x,
      1 / (Real.log t) ^ 7 ≤
        (19 / 12 : ℝ) * ((1 / (Real.log t) ^ 7) * (1 - 7 / Real.log t)) := by
    intro t ht
    have hLt : 19 ≤ Real.log t := hlog t ht
    have hpos : 0 < Real.log t := by linarith
    have hcoef : (12 / 19 : ℝ) ≤ 1 - 7 / Real.log t := by
      rw [le_sub_iff_add_le]
      have : 7 / Real.log t ≤ 7 / 19 := by
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLt
      linarith
    have hpow : 0 < (Real.log t) ^ 7 := pow_pos hpos 7
    have hmid : (12 / 19 : ℝ) * (1 / (Real.log t) ^ 7) ≤
        (1 / (Real.log t) ^ 7) * (1 - 7 / Real.log t) := by
      have hpowpos : 0 ≤ 1 / (Real.log t) ^ 7 := by positivity
      nlinarith
    calc 1 / (Real.log t) ^ 7
        = (19 / 12 : ℝ) * ((12 / 19) * (1 / (Real.log t) ^ 7)) := by
          field_simp
      _ ≤ (19 / 12 : ℝ) * ((1 / (Real.log t) ^ 7) * (1 - 7 / Real.log t)) := by
          gcongr
  have hint7_le : ∫ t in a..x, 1 / (Real.log t) ^ 7 ≤
      (19 / 12 : ℝ) * ∫ t in a..x,
        ((1 / (Real.log t) ^ 7) * (1 - 7 / Real.log t)) := by
    have hIntScaled : IntervalIntegrable
        (fun t : ℝ => (19 / 12 : ℝ) *
          ((1 / (Real.log t) ^ 7) * (1 - 7 / Real.log t))) volume a x :=
      hIntDeriv7.const_mul (19 / 12 : ℝ)
    have hmono := intervalIntegral.integral_mono_on hax hInt7 hIntScaled
      (by
        intro t ht
        exact hfrac t ht)
    calc ∫ t in a..x, 1 / (Real.log t) ^ 7
        ≤ ∫ t in a..x, (19 / 12 : ℝ) *
            ((1 / (Real.log t) ^ 7) * (1 - 7 / Real.log t)) := hmono
      _ = (19 / 12 : ℝ) * ∫ t in a..x,
            ((1 / (Real.log t) ^ 7) * (1 - 7 / Real.log t)) := by
          rw [intervalIntegral.integral_const_mul]
  have hint7_bound : ∫ t in a..x, 1 / (Real.log t) ^ 7 ≤
      (19 / 12) * x / (Real.log x) ^ 7 := by
    have hval := hFTC7
    have hnonneg : 0 ≤ a / (Real.log a) ^ 7 := by
      have hla : 0 < Real.log a := Real.log_pos ha
      exact div_nonneg (by linarith) (by positivity)
    calc ∫ t in a..x, 1 / (Real.log t) ^ 7
        ≤ (19 / 12 : ℝ) * ∫ t in a..x,
            ((1 / (Real.log t) ^ 7) * (1 - 7 / Real.log t)) := hint7_le
      _ = (19 / 12 : ℝ) * (x / (Real.log x) ^ 7 - a / (Real.log a) ^ 7) := by
        rw [hval]
      _ ≤ (19 / 12 : ℝ) * (x / (Real.log x) ^ 7) := by
        gcongr
        linarith
      _ = (19 / 12) * x / (Real.log x) ^ 7 := by ring
  -- Combine.
  have hmain : ∫ t in a..x, (1 / (Real.log t) ^ 2 + eta * (1 / (Real.log t) ^ 4)) =
      telescope eta x - telescope eta a +
        remCoef eta * (∫ t in a..x, 1 / (Real.log t) ^ 7) := by linarith
  rw [hmain]
  have hrempos : 0 ≤ remCoef eta := by
    simp only [remCoef]; positivity
  have hprod : remCoef eta * (∫ t in a..x, 1 / (Real.log t) ^ 7) ≤
      remCoef eta * ((19 / 12) * x / (Real.log x) ^ 7) :=
    mul_le_mul_of_nonneg_left hint7_bound hrempos
  have hstep : telescope eta x - telescope eta a +
      remCoef eta * (∫ t in a..x, 1 / (Real.log t) ^ 7) ≤
      telescope eta x + remCoef eta * ((19 / 12) * x / (Real.log x) ^ 7) := by
    linarith [hprod, hta]
  convert hstep using 1
  ring

/-! ## Algebra of the truncated target -/

private lemma targetCoeff_sub_upperCoeff (eta L : ℝ) (hL : L ≠ 0) :
    targetCoeff b0 L - upperCoeff eta L =
      marginPoly eta b0 L / L ^ 6 := by
  simp only [targetCoeff, upperCoeff, marginPoly, b0]
  field_simp [hL]
  ring

private lemma targetCoeff_le_inv_denom {L : ℝ} (hL : 19 ≤ L) :
    targetCoeff b0 L ≤ 1 / (L - 1 - b0 / L) := by
  have hLpos : 0 < L := by linarith
  have hDpos : 0 < L - 1 - b0 / L := by
    have hb : b0 = 12311 / 10000 := rfl
    rw [hb]
    have h1 : 12311 / 10000 / L ≤ 12311 / 10000 / 19 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
    have h2 : (12311 / 10000 : ℝ) / 19 ≤ 1 := by norm_num
    linarith
  rw [le_div_iff₀ hDpos]
  have hid : 1 - targetCoeff b0 L * (L - 1 - b0 / L) =
      (18115007296231 * L + 12891120948693) /
        (1000000000000 * L ^ 7) := by
    simp only [targetCoeff, b0]
    field_simp [hLpos.ne']
    ring
  have hnonneg : 0 ≤ (18115007296231 * L + 12891120948693) /
        (1000000000000 * L ^ 7) := by positivity
  nlinarith

/-! ## Integrability and comparison of the Abel integral -/

private lemma intervalIntegrable_theta_div {a b : ℝ} (h2a : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun t : ℝ => Chebyshev.theta t / (t * (Real.log t) ^ 2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set (by
    intro t ht
    exact ⟨h2a.trans ht.1, ht.2⟩)

private lemma integral_theta_le_integrand (eta : ℝ) {a c x : ℝ} (hθ : ThetaQuadratic eta a)
    (hc : 2 ≤ c) (hac : a ≤ c) (hcx : c ≤ x)
    (hlog : ∀ t ∈ Set.Icc c x, 19 ≤ Real.log t) :
    ∫ t in c..x, Chebyshev.theta t / (t * (Real.log t) ^ 2) ≤
      ∫ t in c..x, (1 / (Real.log t) ^ 2 + eta * (1 / (Real.log t) ^ 4)) := by
  have hc1 : 1 < c := by linarith
  have hx1 : 1 < x := by linarith
  have hIntTheta := intervalIntegrable_theta_div hc hcx
  have hIntInt := intervalIntegrable_telescope_integrand eta hc1 hx1
  refine intervalIntegral.integral_mono_on hcx hIntTheta hIntInt ?_
  intro t ht
  have ht1 : 1 < t := by linarith [ht.1]
  have hLt : 19 ≤ Real.log t := hlog t ht
  have htpos : 0 < t := by linarith
  have hlogpos : 0 < Real.log t := by linarith
  have h := abs_le.mp (hθ t (le_trans hac ht.1))
  have htheta_le : Chebyshev.theta t ≤ t + eta * t / (Real.log t) ^ 2 := by
    linarith [h.2]
  have hdenpos : 0 < t * (Real.log t) ^ 2 := mul_pos htpos (pow_pos hlogpos 2)
  have hdiv := div_le_div_of_nonneg_right htheta_le hdenpos.le
  refine le_trans hdiv ?_
  have hLne : Real.log t ≠ 0 := hlogpos.ne'
  have htne : t ≠ 0 := htpos.ne'
  field_simp [hLne, htne]
  nlinarith

private lemma div_log_pow7_mono {a b : ℝ} (ha : 1 < a) (hla : 19 ≤ Real.log a)
    (hab : a ≤ b) :
    a / (Real.log a) ^ 7 ≤ b / (Real.log b) ^ 7 := by
  let f : ℝ → ℝ := fun t => t / (Real.log t) ^ 7
  have hmono : MonotoneOn f (Set.Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) ?_ ?_ ?_
    · intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le ha ht
      exact ((deriv_div_log_pow 7 (by norm_num) ht1).continuousAt).continuousWithinAt
    · intro t ht
      have htIci : t ∈ Set.Ici a := interior_subset ht
      have ht1 : 1 < t := lt_of_lt_of_le ha htIci
      exact (deriv_div_log_pow 7 (by norm_num) ht1).differentiableAt.differentiableWithinAt
    · intro t ht
      have htIci : t ∈ Set.Ici a := interior_subset ht
      have ht1 : 1 < t := lt_of_lt_of_le ha htIci
      have hLt : 19 ≤ Real.log t := le_trans hla (Real.log_le_log (by linarith) htIci)
      have hLpos : 0 < Real.log t := by linarith
      have hd := deriv_div_log_pow 7 (by norm_num) ht1
      dsimp only [f]
      rw [hd.deriv]
      have hid : 1 / (Real.log t) ^ 7 - (7 : ℕ) / (Real.log t) ^ (7 + 1) =
          (Real.log t - 7) / (Real.log t) ^ 8 := by
        field_simp [hLpos.ne']
        ring
      rw [hid]
      exact div_nonneg (by linarith) (by positivity)
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hab) hab
  simpa [f] using h

/-! ## The pointwise θ → π bridge -/

/-- Pointwise bridge with arbitrary `η`, log cutoff `L0`, margin constant `Q`,
and initial Abel-integral constant `C0`. -/
private theorem theta_tail_pointwise
    {eta a B x Q L0 : ℝ} (hθ : ThetaQuadratic eta a) (ha : 2 ≤ a)
    (heta : 0 ≤ eta) (hL0 : 19 ≤ L0)
    (hB : B = max a (Real.exp L0)) (hxB : B ≤ x)
    (hQ : Q ≤ marginPoly eta b0 (Real.log x) * Real.log x - remCoef eta * (19 / 12))
    (hC : ∫ t in (2 : ℝ)..B,
        Chebyshev.theta t / (t * (Real.log t) ^ 2) ≤
      Q * x / (Real.log x) ^ 7) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ piUpper x := by
  have hBa : a ≤ B := by rw [hB]; exact le_max_left _ _
  have hBexp : Real.exp L0 ≤ B := by rw [hB]; exact le_max_right _ _
  have hB2 : 2 ≤ B := le_trans ha hBa
  have hx2 : 2 ≤ x := le_trans hB2 hxB
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hLx : 19 ≤ Real.log x := by
    have h1 : Real.log (Real.exp L0) ≤ Real.log x :=
      Real.log_le_log (Real.exp_pos L0) (le_trans hBexp hxB)
    have h2 : Real.log (Real.exp L0) = L0 := Real.log_exp L0
    linarith
  have hLxpos : 0 < Real.log x := by linarith
  -- Abel summation and splitting the integral at B
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2]
  have hInt2B := intervalIntegrable_theta_div (a := 2) (b := B) (by norm_num) hB2
  have hIntBx := intervalIntegrable_theta_div (a := B) (b := x) hB2 hxB
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt2B hIntBx
  rw [← hsplit, ← add_assoc]
  -- Bound θ(x)/log x
  have hθx : Chebyshev.theta x ≤ x + eta * x / (Real.log x) ^ 2 := by
    have h := abs_le.mp (hθ x (le_trans hBa hxB))
    linarith [h.2]
  have hθx_div : Chebyshev.theta x / Real.log x ≤
      x / Real.log x + eta * x / (Real.log x) ^ 3 := by
    have hdiv := div_le_div_of_nonneg_right hθx hLxpos.le
    refine le_trans hdiv ?_
    field_simp [hLxpos.ne']
    nlinarith
  -- Bound the integral from B to x
  have hlogBx : ∀ t ∈ Set.Icc B x, 19 ≤ Real.log t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, hB2]
    have h1 : Real.log (Real.exp L0) ≤ Real.log t :=
      Real.log_le_log (Real.exp_pos L0) (le_trans hBexp ht.1)
    have h2 : Real.log (Real.exp L0) = L0 := Real.log_exp L0
    linarith
  have hIntBx_le := integral_theta_le_integrand eta hθ hB2 hBa hxB hlogBx
  have hIntBx_tel := integral_integrand_le_telescope eta heta
    (a := B) (x := x) (by linarith [hB2]) hx1 hxB hlogBx
  have hIntBx_bound :
      ∫ t in B..x, Chebyshev.theta t / (t * (Real.log t) ^ 2) ≤
        telescope eta x + remCoef eta * (19 / 12) * x / (Real.log x) ^ 7 :=
    le_trans hIntBx_le hIntBx_tel
  -- Combine the estimates
  have hmain :
      (Chebyshev.theta x / Real.log x +
        (∫ t in (2 : ℝ)..B, Chebyshev.theta t / (t * (Real.log t) ^ 2))) +
        (∫ t in B..x, Chebyshev.theta t / (t * (Real.log t) ^ 2)) ≤
      ((x / Real.log x + eta * x / (Real.log x) ^ 3) +
        Q * x / (Real.log x) ^ 7) +
        telescope eta x + remCoef eta * (19 / 12) * x / (Real.log x) ^ 7 := by
    have hsum := add_le_add (add_le_add hθx_div hC) hIntBx_bound
    rw [← add_assoc] at hsum
    exact hsum
  -- Convert the right side to `piUpper x`
  have hLne : Real.log x ≠ 0 := hLxpos.ne'
  have haux : x / Real.log x + eta * x / (Real.log x) ^ 3 +
        telescope eta x + marginPoly eta b0 (Real.log x) * x / (Real.log x) ^ 6 =
      x * targetCoeff b0 (Real.log x) := by
    simp only [telescope, targetCoeff, marginPoly, b0]
    field_simp [hLne]
    ring
  have hstep :
      x / Real.log x + eta * x / (Real.log x) ^ 3 +
        Q * x / (Real.log x) ^ 7 +
        telescope eta x + remCoef eta * (19 / 12) * x / (Real.log x) ^ 7 ≤
      x * targetCoeff b0 (Real.log x) := by
    have hQx : Q * x / (Real.log x) ^ 7 +
        remCoef eta * (19 / 12) * x / (Real.log x) ^ 7 ≤
        marginPoly eta b0 (Real.log x) * x / (Real.log x) ^ 6 := by
      have hxpow : 0 < x / (Real.log x) ^ 7 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hQ hxpow.le
      have heq : (marginPoly eta b0 (Real.log x) * Real.log x -
            remCoef eta * (19 / 12)) * (x / (Real.log x) ^ 7) =
          marginPoly eta b0 (Real.log x) * x / (Real.log x) ^ 6 -
            remCoef eta * (19 / 12) * x / (Real.log x) ^ 7 := by
        field_simp [hLne]
      rw [heq] at hmul
      ring_nf at hmul ⊢
      linarith [hmul]
    nlinarith [haux]
  have hpi := le_trans hmain (le_trans hstep (by
    have := targetCoeff_le_inv_denom hLx
    have hxnonneg : 0 ≤ x := hxpos.le
    have := mul_le_mul_of_nonneg_left this hxnonneg
    simpa [piUpper, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this))
  simpa [piUpper, b0, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hpi

/-! ## Initial Abel integral via Chebyshev's bound -/

/-- The initial integral over `[2, B]` is at most `4 log 4 * B`. -/
private lemma initial_integral_le (B : ℝ) (hB2 : 2 ≤ B) :
    ∫ t in (2 : ℝ)..B, Chebyshev.theta t / (t * (Real.log t) ^ 2) ≤
      4 * Real.log 4 * B := by
  have hB1 : 1 < B := by linarith
  have hInt := intervalIntegrable_theta_div (a := 2) (b := B) (by norm_num) hB2
  have hIntConst : IntervalIntegrable (fun _ : ℝ => 4 * Real.log 4) volume 2 B :=
    intervalIntegrable_const
  have hlog4pos : 0 < Real.log 4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  have hmono : ∫ t in (2 : ℝ)..B,
        Chebyshev.theta t / (t * (Real.log t) ^ 2) ≤
      ∫ _ in (2 : ℝ)..B, 4 * Real.log 4 := by
    refine intervalIntegral.integral_mono_on hB2 hInt hIntConst ?_
    intro t ht
    have ht2 : 2 ≤ t := ht.1
    have htpos : 0 < t := by linarith
    have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      norm_num at h ⊢
      linarith
    have hlogpos : 0 < Real.log t := by linarith
    have hlog_sq : (1 / 4 : ℝ) ≤ (Real.log t) ^ 2 := by nlinarith
    have htheta : Chebyshev.theta t ≤ Real.log 4 * t :=
      Chebyshev.theta_le_log4_mul_x htpos.le
    have hdenpos : 0 < t * (Real.log t) ^ 2 := mul_pos htpos (pow_pos hlogpos 2)
    have hdiv := div_le_div_of_nonneg_right htheta hdenpos.le
    refine le_trans hdiv ?_
    have hcalc : (Real.log 4 * t) / (t * (Real.log t) ^ 2) =
        Real.log 4 / (Real.log t) ^ 2 := by
      field_simp [htpos.ne']
    rw [hcalc]
    have hdiv2 : Real.log 4 / (Real.log t) ^ 2 ≤ Real.log 4 / (1 / 4 : ℝ) := by
      exact div_le_div_of_nonneg_left hlog4pos.le (by norm_num) hlog_sq
    norm_num at hdiv2 ⊢
    linarith
  calc ∫ t in (2 : ℝ)..B, Chebyshev.theta t / (t * (Real.log t) ^ 2)
      ≤ ∫ _ in (2 : ℝ)..B, 4 * Real.log 4 := hmono
    _ = (B - 2) * (4 * Real.log 4) := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul]
    _ ≤ B * (4 * Real.log 4) := by
        gcongr
        linarith
    _ = 4 * Real.log 4 * B := by ring

/-- Absorbing the initial integral into the tail term: for
`x ≥ (4 log 4 · 8^7 · B)^8`, `4 log 4 · B ≤ x / log⁷ x`. -/
private lemma initial_absorb (B x : ℝ) (hB2 : 2 ≤ B)
    (hxpow : (4 * Real.log 4 * (8 : ℝ) ^ 7 * B) ^ (8 : ℕ) ≤ x) :
    4 * Real.log 4 * B ≤ x / (Real.log x) ^ 7 := by
  have hlog4_quarter : (1 / 4 : ℝ) < Real.log 4 := by
    have h2 : (0.693 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      norm_num at h ⊢
      linarith
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hA_ge_two : 2 ≤ 4 * Real.log 4 * (8 : ℝ) ^ 7 * B := by
    have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ 7 := by norm_num
    nlinarith [hlog4_quarter, h8, hB2]
  have hA8_ge_two : 2 ≤ (4 * Real.log 4 * (8 : ℝ) ^ 7 * B) ^ (8 : ℕ) := by
    have hpow : (2 : ℝ) ^ (8 : ℕ) ≤
        (4 * Real.log 4 * (8 : ℝ) ^ 7 * B) ^ (8 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hA_ge_two 8
    norm_num at hpow ⊢
    linarith
  have hx2 : 2 ≤ x := le_trans hA8_ge_two hxpow
  have hx1 : 1 < x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx1
  have hA0 : 0 ≤ 4 * Real.log 4 * (8 : ℝ) ^ 7 * B := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    positivity
  -- `x^(1/8) ≥ A`
  have hx_eighth : 4 * Real.log 4 * (8 : ℝ) ^ 7 * B ≤ x ^ ((1 / 8 : ℝ)) := by
    let A : ℝ := 4 * Real.log 4 * (8 : ℝ) ^ 7 * B
    have hA_nonneg : 0 ≤ A := by simpa [A] using hA0
    have hAeq : A = (A ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast A 8, ← Real.rpow_mul hA_nonneg]
      norm_num
    calc A = (A ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := hAeq
      _ ≤ x ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hA_nonneg 8) (by simpa [A] using hxpow) (by norm_num)
  have hlog_le : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
    have h := Real.log_le_rpow_div (x := x) (ε := (1 / 8 : ℝ)) hxpos.le (by norm_num)
    norm_num at h
    linarith
  have hL7_le : (Real.log x) ^ 7 ≤ 8 ^ 7 * x ^ (7 / 8 : ℝ) := by
    calc (Real.log x) ^ 7
        ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 7 := pow_le_pow_left₀ hlogpos.le hlog_le 7
      _ = 8 ^ 7 * (x ^ (1 / 8 : ℝ)) ^ 7 := by ring
      _ = 8 ^ 7 * x ^ (7 / 8 : ℝ) := by
        congr 1
        rw [← Real.rpow_natCast (x ^ (1 / 8 : ℝ)) 7, ← Real.rpow_mul hxpos.le]
        norm_num
  have hxrpow_pos : 0 < x ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hfrac : x / (8 ^ 7 * x ^ (7 / 8 : ℝ)) = x ^ (1 / 8 : ℝ) / 8 ^ 7 := by
    have hxrpow8 : x ^ (1 : ℝ) / x ^ (7 / 8 : ℝ) = x ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_sub hxpos (1 : ℝ) (7 / 8 : ℝ)]
      norm_num
    rw [← hxrpow8, Real.rpow_one]
    field_simp [hxrpow_pos.ne']
  have hdiv : x / (8 ^ 7 * x ^ (7 / 8 : ℝ)) ≤ x / (Real.log x) ^ 7 := by
    apply div_le_div_of_nonneg_left hxpos.le
    · positivity
    · exact hL7_le
  have hx_eighth_div : x ^ (1 / 8 : ℝ) / 8 ^ 7 ≤ x / (Real.log x) ^ 7 := by
    simpa [hfrac] using hdiv
  have hden : (0 : ℝ) < 8 ^ 7 := by positivity
  have hA_div : 4 * Real.log 4 * B = (4 * Real.log 4 * (8 : ℝ) ^ 7 * B) / 8 ^ 7 := by
    field_simp
  rw [hA_div]
  exact le_trans (div_le_div_of_nonneg_right hx_eighth hden.le) hx_eighth_div

/-! ## Final explicit theorems -/

/-- Explicit-threshold theorem for arbitrary `0 < η < 2311/10000`. -/
private theorem theta_quadratic_to_pi_tail_explicit {eta a : ℝ}
    (heta0 : 0 < eta) (hetaU : eta < 2311 / 10000) (ha : 2 ≤ a)
    (hθ : ThetaQuadratic eta a) :
    PiTail (tailThreshold eta a) := by
  let L0 := tailL0 eta
  let B := tailB eta a
  have hL0_ge19 : 19 ≤ L0 := by
    dsimp [L0, tailL0]
    linarith [le_max_left (1000 : ℝ) (4 / (2311 / 10000 - eta))]
  have hB_def : B = max a (Real.exp L0) := rfl
  have hB_ge2 : 2 ≤ B := by
    dsimp [B, tailB]
    exact le_trans ha (le_max_left a (Real.exp (tailL0 eta)))
  have hB_ge_exp : Real.exp L0 ≤ B := by
    dsimp [B, tailB]
    exact le_max_right a (Real.exp (tailL0 eta))
  intro x hxX
  have hxB : B ≤ x := by
    have h1 : tailThreshold eta a ≤ x := hxX
    have h2 : B ≤ tailThreshold eta a := by
      dsimp [tailThreshold]
      exact le_max_left _ _
    exact le_trans h2 h1
  have hxpow_le : (4 * Real.log 4 * (8 : ℝ) ^ 7 * B) ^ (8 : ℕ) ≤ x := by
    have h1 : tailThreshold eta a ≤ x := hxX
    have h2 : (4 * Real.log 4 * (8 : ℝ) ^ 7 * B) ^ (8 : ℕ) ≤ tailThreshold eta a := by
      dsimp [tailThreshold, B]
      exact le_max_right _ _
    exact le_trans h2 h1
  have hxlog : L0 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos L0) (le_trans hB_ge_exp hxB)
    simpa [Real.log_exp] using h
  have hQ : (1 : ℝ) ≤
      marginPoly eta b0 (Real.log x) * Real.log x - remCoef eta * (19 / 12) :=
    margin_ge_one heta0 hetaU (by simpa [L0] using hxlog)
  have hC0 := initial_integral_le B hB_ge2
  have hAbs := initial_absorb B x hB_ge2 hxpow_le
  have hC : ∫ t in (2 : ℝ)..B,
        Chebyshev.theta t / (t * (Real.log t) ^ 2) ≤
      1 * x / (Real.log x) ^ 7 := by
    calc ∫ t in (2 : ℝ)..B, Chebyshev.theta t / (t * (Real.log t) ^ 2)
        ≤ 4 * Real.log 4 * B := hC0
      _ ≤ x / (Real.log x) ^ 7 := hAbs
      _ = 1 * x / (Real.log x) ^ 7 := by ring
  exact theta_tail_pointwise hθ ha heta0.le hL0_ge19 hB_def hxB hQ hC

/-- Dusart's quadratic theta constant `η = 1/5` special case. -/
private theorem theta_dusart_quadratic_to_pi_tail {a : ℝ} (ha : 2 ≤ a)
    (hθ : ThetaQuadratic (1 / 5) a) :
    PiTail (tailThreshold (1 / 5) a) :=
  theta_quadratic_to_pi_tail_explicit (by norm_num) (by norm_num) ha hθ

end OMA.A240568.EtaBridge

namespace OMA.R_oeis_a240568_R1_H2_R1_H1_R1

open OMA.R_oeis_a240568_R1_H2_R1

/-- Quadratic theta error at `a = 3594641` with `η = 1/5`. -/
def H1 : Prop := ∀ x : ℝ, 3594641 ≤ x →
  |Chebyshev.theta x - x| ≤ (1 / 5 : ℝ) * x / (Real.log x) ^ 2

/-- The explicit π-upper bound on the finite initial range `6 ≤ x < X`. -/
def H2 : Prop := ∀ x : ℝ, 6 ≤ x →
  x < max
    (max 3594641 (Real.exp (max 1000 (4 / (2311 / 10000 - (1 / 5 : ℝ))))))
    ((4 * Real.log 4 * (8 : ℝ) ^ 7 *
      max 3594641 (Real.exp (max 1000 (4 / (2311 / 10000 - (1 / 5 : ℝ)))))) ^ (8 : ℕ)) →
  (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
    x / (Real.log x - 1 - (12311 / 10000 : ℝ) / Real.log x)

/-- The analytic theta bridge supplies the tail `[X, ∞)`, and `H2` the initial
finite range, proving the exact target `R1.H2.R1.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a240568_R1_H2_R1.H1 := by
  intro h1 h2 x hx
  let X : ℝ := max
    (max 3594641 (Real.exp (max 1000 (4 / (2311 / 10000 - (1 / 5 : ℝ))))))
    ((4 * Real.log 4 * (8 : ℝ) ^ 7 *
      max 3594641 (Real.exp (max 1000 (4 / (2311 / 10000 - (1 / 5 : ℝ)))))) ^ (8 : ℕ))
  by_cases hxX : x < X
  · exact h2 x hx hxX
  · have hXx : X ≤ x := le_of_not_gt hxX
    have hθ : OMA.A240568.EtaBridge.ThetaQuadratic (1 / 5 : ℝ) 3594641 := by
      intro t ht
      exact h1 t ht
    have htail := OMA.A240568.EtaBridge.theta_quadratic_to_pi_tail_explicit
      (eta := (1 / 5 : ℝ)) (a := 3594641) (by norm_num) (by norm_num) (by norm_num) hθ
    have hge : OMA.A240568.EtaBridge.tailThreshold (1 / 5 : ℝ) 3594641 ≤ x := by
      dsimp [X] at hXx
      unfold OMA.A240568.EtaBridge.tailThreshold OMA.A240568.EtaBridge.tailB OMA.A240568.EtaBridge.tailL0
      exact hXx
    have := htail x hge
    simpa [OMA.A240568.EtaBridge.piUpper] using this

end OMA.R_oeis_a240568_R1_H2_R1_H1_R1
