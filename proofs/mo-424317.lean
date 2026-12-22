import OMAStatements.S_mo_424317
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Closed-form Mellin transform of `Y_n` for `n ≥ 2` (MathOverflow 424317)

We prove that for every integer `n ≥ 2` (in fact every `n ≥ 0`), the truncated Mellin transforms
`f_{1,n}(z) = ∫_0^1 t^{z - 1} Y_n(t) dt` (`Re(z) > n`) and
`f_{2,n}(z) = lim_{R → ∞} ∫_1^R t^{z - 1} Y_n(t) dt` (`Re(z) < 3 / 2`) possess a meromorphic
continuation `F₁` holomorphic on `ℂ \ {n - 2k : k ∈ ℕ}` and an entire continuation `F₂` on `ℂ`
whose sum equals
`f_n(z) = -(1 / π) 2^{z - 1} cos((z - n) π / 2) Γ((z + n) / 2) Γ((z - n) / 2)`
for every `z ∉ {n - 2k : k ∈ ℕ}`:
1. Termwise differentiation of the Hankel–Weber series yields the raising and lowering identities
   `Y_n'(t) = (n / t) Y_n(t) - Y_{n + 1}(t)` and
   `Y_{n + 1}'(t) = Y_n(t) - ((n + 1) / t) Y_{n + 1}(t)`, giving the three-term recurrence
   `Y_{n + 1}(t) = (2n / t) Y_n(t) - Y_{n - 1}(t)`, Bessel's ODE
   `t² Y_n'' + t Y_n' + (t² - n²) Y_n = 0`, small-`t` bounds, and a Lyapunov energy `O(t^{-1/2})`
   bound for `Y_n` and `Y_n'` on `[1, ∞)`.
2. Integration by parts with Bessel's ODE gives the shift equations
   `(n² - z²) F₁(z) = F₁(z + 2) + Y_n'(1) - z Y_n(1)` and
   `F₂(z) = Y_n'(1) - (z - 2) Y_n(1) + (n² - (z - 2)²) F₂(z - 2)`, constructing the meromorphic
   continuation `F₁` and the entire continuation `F₂` for every `n ≥ 0`.
3. For `n = 0`, the Laplace transform `∫_0^∞ e^{-st} Y_0(t) dt = -(2 / π) arsinh(s) / √(1 + s²)`
   is integrated against `s^{-x}` (`0 < x < 1 / 2`) by Fubini, Euler's Beta integral, and the
   logarithmic derivative of Euler's reflection formula, and extended to `ℂ \ {-2k : k ∈ ℕ}` by
   the identity theorem.
4. Integration by parts with `Y_1 = -Y_0'` yields `n = 1`, and induction via the pointwise
   three-term recurrence yields `F_{1,n}(z) + F_{2,n}(z) = f_n(z)` for all `n ≥ 0`, hence `n ≥ 2`.
-/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Mathoverflow424317

/-! ### Section 1: Bessel ladder identities, ODE, and asymptotic bounds -/

private noncomputable def hR (m : ℕ) : ℝ :=
  ((harmonic m : ℚ) : ℝ)

private lemma hR_zero : hR 0 = 0 := by simp [hR]

private lemma hR_succ (m : ℕ) : hR (m + 1) = hR m + 1 / ((m + 1 : ℕ) : ℝ) := by
  simp [hR, harmonic_succ]

private lemma hR_le (m : ℕ) : 0 ≤ hR m ∧ hR m ≤ (m : ℝ) := by
  induction m with
  | zero => simp [hR]
  | succ m ih =>
    rw [hR_succ, Nat.cast_succ]
    have h1 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)) (by positivity)
    exact ⟨add_nonneg ih.1 (by positivity), by push_cast at h1; linarith [ih.2, h1]⟩

private noncomputable def jCoeff (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((k.factorial * (n + k).factorial : ℕ) : ℝ)

private noncomputable def rCoeff (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (hR k + hR (n + k)) / ((k.factorial * (n + k).factorial : ℕ) : ℝ)

private noncomputable def besselFin (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (((n - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) *
      (t / 2) ^ ((2 * (k : ℤ)) - (n : ℤ))

private noncomputable def besselReg (n : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, rCoeff n k * (t / 2) ^ (n + 2 * k)

private lemma jCoeff_abs (n k : ℕ) : |jCoeff n k| ≤ 1 / ((k.factorial : ℕ) : ℝ) := by
  unfold jCoeff
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.cast_mul,
    abs_of_pos (by positivity)]
  have h1 : (1 : ℝ) ≤ (((n + k).factorial : ℕ) : ℝ) :=
    by exact_mod_cast Nat.factorial_pos (n + k)
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (le_mul_of_one_le_right (by positivity) h1)

private lemma rCoeff_abs (n k : ℕ) :
    |rCoeff n k| ≤ ((n + 2 : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) := by
  unfold rCoeff
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.cast_mul,
    abs_of_nonneg (add_nonneg (hR_le k).1 (hR_le (n + k)).1), abs_of_pos (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hk := (hR_le k).2
  have hnk := (hR_le (n + k)).2
  have hfac : (n + k : ℝ) ≤ (((n + k).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.self_le_factorial (n + k)
  have hfac1 : (1 : ℝ) ≤ (((n + k).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + k)
  have hsum : hR k + hR (n + k) ≤ ((n + 2 : ℕ) : ℝ) * (((n + k).factorial : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (n + k) with h0 | hpos
    · have hk0 : k = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hk0; subst hn0; simp [hR]
    · have h2 : hR k + hR (n + k) ≤ 2 * ((n + k : ℕ) : ℝ) := by push_cast at hnk ⊢; linarith
      calc hR k + hR (n + k)
          ≤ 2 * (((n + k).factorial : ℕ) : ℝ) := by push_cast at h2 hfac; linarith
        _ ≤ ((n + 2 : ℕ) : ℝ) * (((n + k).factorial : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
  have hkf : (0 : ℝ) ≤ ((k.factorial : ℕ) : ℝ) := by positivity
  nlinarith

private lemma summable_even_bound (A R : ℝ) (hA : 0 ≤ A) (hR0 : 0 ≤ R) (n : ℕ) :
    Summable (fun k : ℕ =>
      A / ((k.factorial : ℕ) : ℝ) * ((n + 2 * k + 1 : ℕ) : ℝ) * R ^ (2 * k)) := by
  have h1 : Summable (fun k : ℕ => (R ^ 2) ^ k / ((k.factorial : ℕ) : ℝ)) :=
    Real.summable_pow_div_factorial (R ^ 2)
  have h3 : Summable (fun k : ℕ =>
      (k : ℝ) * (R ^ 2) ^ k / ((k.factorial : ℕ) : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine (h1.mul_left (R ^ 2)).congr fun k => ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hk1 ⊢; field_simp; ring
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((h1.mul_left (A * ((n + 1 : ℕ) : ℝ))).add (h3.mul_left (2 * A)))
  rw [pow_mul]; push_cast; apply le_of_eq; ring

private lemma summable_even_series {c : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ k, |c k| ≤ A / ((k.factorial : ℕ) : ℝ)) (n : ℕ) (t : ℝ) :
    Summable (fun k : ℕ => c k * (t / 2) ^ (n + 2 * k)) := by
  refine Summable.of_norm_bounded
    ((summable_even_bound A (|t / 2|) hA (abs_nonneg _) n).mul_right (|t / 2| ^ n)) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_add, mul_comm (|t / 2| ^ n)]
  have h1 : (1 : ℝ) ≤ ((n + 2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  calc |c k| * (|t / 2| ^ (2 * k) * |t / 2| ^ n)
      ≤ A / ((k.factorial : ℕ) : ℝ) * 1 * |t / 2| ^ (2 * k) * |t / 2| ^ n := by
        have := hc k
        have hp : 0 ≤ |t / 2| ^ (2 * k) * |t / 2| ^ n := by positivity
        nlinarith
    _ ≤ A / ((k.factorial : ℕ) : ℝ) * ((n + 2 * k + 1 : ℕ) : ℝ) *
          |t / 2| ^ (2 * k) * |t / 2| ^ n := by gcongr

private lemma hasDerivAt_even_series {c : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ k, |c k| ≤ A / ((k.factorial : ℕ) : ℝ)) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => ∑' k : ℕ, c k * (x / 2) ^ (n + 2 * k))
      (∑' k : ℕ, c k * (((n + 2 * k : ℕ) : ℝ) / 2) * (t / 2) ^ (n + 2 * k - 1)) t := by
  set R : ℝ := |t / 2| + 1
  have hR0 : 0 ≤ R := by positivity
  let bound : ℕ → ℝ := fun k =>
    A / ((k.factorial : ℕ) : ℝ) * ((n + 2 * k + 1 : ℕ) : ℝ) * R ^ (2 * k) * (R ^ n / 2)
  have hsumB : Summable bound :=
    (summable_even_bound A R hA hR0 n).mul_right (R ^ n / 2)
  have hfd : ∀ k : ℕ, ∀ x ∈ Metric.ball t 2,
      HasDerivAt (fun y => c k * (y / 2) ^ (n + 2 * k))
        (c k * (((n + 2 * k : ℕ) : ℝ) / 2) * (x / 2) ^ (n + 2 * k - 1)) x := by
    intro k x _
    rcases Nat.eq_zero_or_pos (n + 2 * k) with hm | hm
    · simp [hm, hasDerivAt_const]
    · have h1 : HasDerivAt (fun y : ℝ => (y / 2) ^ (n + 2 * k))
          (((n + 2 * k : ℕ) : ℝ) * (x / 2) ^ (n + 2 * k - 1) * (1 / 2)) x :=
        (hasDerivAt_id' x |>.div_const 2).pow (n + 2 * k)
      exact (h1.const_mul (c k)).congr_deriv (by ring)
  have hbd : ∀ k : ℕ, ∀ x ∈ Metric.ball t 2,
      ‖c k * (((n + 2 * k : ℕ) : ℝ) / 2) * (x / 2) ^ (n + 2 * k - 1)‖ ≤ bound k := by
    intro k x hx
    have hxR : |x / 2| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hsub : x / 2 = t / 2 + (x - t) / 2 := by ring
      have hlt : |(x - t) / 2| < 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have htri := abs_add_le (t / 2) ((x - t) / 2)
      rw [← hsub] at htri; dsimp [R]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (show (0 : ℝ) ≤ ((n + 2 * k : ℕ) : ℝ) from Nat.cast_nonneg _), abs_pow]
    have hpow : |x / 2| ^ (n + 2 * k - 1) ≤ R ^ (n + 2 * k) := by
      calc |x / 2| ^ (n + 2 * k - 1) ≤ R ^ (n + 2 * k - 1) :=
            pow_le_pow_left₀ (abs_nonneg _) hxR _
        _ ≤ R ^ (n + 2 * k) :=
            pow_le_pow_right₀ (by dsimp [R]; linarith [abs_nonneg (t / 2)]) (Nat.sub_le _ _)
    have hm : ((n + 2 * k : ℕ) : ℝ) ≤ ((n + 2 * k + 1 : ℕ) : ℝ) :=
      by exact_mod_cast Nat.le_succ _
    have hck := hc k
    calc |c k| * (((n + 2 * k : ℕ) : ℝ) / 2) * |x / 2| ^ (n + 2 * k - 1)
        ≤ (A / ((k.factorial : ℕ) : ℝ)) * (((n + 2 * k + 1 : ℕ) : ℝ) / 2) * R ^ (n + 2 * k) :=
          mul_le_mul (mul_le_mul hck (div_le_div_of_nonneg_right hm zero_le_two)
            (by positivity) (by positivity)) hpow (by positivity) (by positivity)
      _ = bound k := by dsimp [bound]; rw [pow_add]; ring
  exact hasDerivAt_tsum_of_isPreconnected hsumB Metric.isOpen_ball
    (convex_ball t 2).isPreconnected hfd hbd (Metric.mem_ball_self two_pos)
    (summable_even_series hA hc n t) (Metric.mem_ball_self two_pos)

private lemma hasDerivAt_besselJ_down (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (OMA.S_mo_424317.besselJ n)
      ((n : ℝ) / t * OMA.S_mo_424317.besselJ n t - OMA.S_mo_424317.besselJ (n + 1) t) t := by
  have hd := hasDerivAt_even_series zero_le_one (jCoeff_abs n) n t
  refine hd.congr_deriv ?_
  have hs1 := summable_even_series zero_le_one (jCoeff_abs n) n t
  have hs0 : Summable (fun k : ℕ =>
      jCoeff n k * (((n + 2 * k : ℕ) : ℝ) / 2) * (t / 2) ^ (n + 2 * k - 1)) := by
    refine Summable.of_norm_bounded
      ((summable_even_bound 1 (|t / 2| + 1) zero_le_one (by positivity) n).mul_right
        ((|t / 2| + 1) ^ n)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (show (0 : ℝ) ≤ ((n + 2 * k : ℕ) : ℝ) from Nat.cast_nonneg _)]
    have h1 := jCoeff_abs n k
    have h2 : ((n + 2 * k : ℕ) : ℝ) / 2 ≤ ((n + 2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : |t / 2| ^ (n + 2 * k - 1) ≤ (|t / 2| + 1) ^ (n + 2 * k) :=
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg (t / 2)]) (Nat.sub_le _ _))
    calc |jCoeff n k| * (((n + 2 * k : ℕ) : ℝ) / 2) * |t / 2| ^ (n + 2 * k - 1)
        ≤ 1 / ((k.factorial : ℕ) : ℝ) * ((n + 2 * k + 1 : ℕ) : ℝ) *
            (|t / 2| + 1) ^ (n + 2 * k) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
      _ = _ := by rw [pow_add]; ring
  suffices h : ∑' k : ℕ, (jCoeff n k * (((n + 2 * k : ℕ) : ℝ) / 2) *
        (t / 2) ^ (n + 2 * k - 1) - (n : ℝ) / t * (jCoeff n k * (t / 2) ^ (n + 2 * k))) =
      -OMA.S_mo_424317.besselJ (n + 1) t by
    rw [Summable.tsum_sub hs0 (hs1.mul_left _), tsum_mul_left] at h
    change _ = (n : ℝ) / t * (∑' k, jCoeff n k * (t / 2) ^ (n + 2 * k)) - _
    linarith
  have hsub := hs0.sub (hs1.mul_left ((n : ℝ) / t))
  rw [hsub.tsum_eq_zero_add]
  have hz : jCoeff n 0 * (((n + 2 * 0 : ℕ) : ℝ) / 2) * (t / 2) ^ (n + 2 * 0 - 1) -
      (n : ℝ) / t * (jCoeff n 0 * (t / 2) ^ (n + 2 * 0)) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [mul_zero, add_zero]
      have hp : (t / 2) ^ n = (t / 2) ^ (n - 1) * (t / 2) := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hp]; field_simp; ring
  rw [hz, zero_add]
  unfold OMA.S_mo_424317.besselJ
  rw [← tsum_neg]
  refine tsum_congr fun m => ?_
  have he1 : n + 2 * (m + 1) - 1 = n + 1 + 2 * m := by omega
  have he2 : n + 2 * (m + 1) = (n + 1 + 2 * m) + 1 := by omega
  have hne : n + 1 + m = n + (m + 1) := by omega
  rw [he1, he2, pow_succ]
  unfold jCoeff
  rw [Nat.factorial_succ, hne, pow_succ (-1 : ℝ)]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmf : ((m.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hnf : (((n + (m + 1)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have ht0 : t ≠ 0 := ht.ne'
  push_cast; field_simp; ring

private lemma summable_even_deriv {c : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ k, |c k| ≤ A / ((k.factorial : ℕ) : ℝ)) (n : ℕ) (t : ℝ) :
    Summable (fun k : ℕ =>
      c k * (((n + 2 * k : ℕ) : ℝ) / 2) * (t / 2) ^ (n + 2 * k - 1)) := by
  set R : ℝ := |t / 2| + 1
  refine Summable.of_norm_bounded
    ((summable_even_bound A R hA (by positivity) n).mul_right (R ^ n)) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (show (0 : ℝ) ≤ ((n + 2 * k : ℕ) : ℝ) from Nat.cast_nonneg _)]
  have h2 : ((n + 2 * k : ℕ) : ℝ) / 2 ≤ ((n + 2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h3 : |t / 2| ^ (n + 2 * k - 1) ≤ R ^ (n + 2 * k) :=
    (pow_le_pow_left₀ (abs_nonneg _) (by dsimp [R]; linarith) _).trans
      (pow_le_pow_right₀ (by dsimp [R]; linarith [abs_nonneg (t / 2)]) (Nat.sub_le _ _))
  calc |c k| * (((n + 2 * k : ℕ) : ℝ) / 2) * |t / 2| ^ (n + 2 * k - 1)
      ≤ A / ((k.factorial : ℕ) : ℝ) * ((n + 2 * k + 1 : ℕ) : ℝ) * R ^ (n + 2 * k) :=
        mul_le_mul (mul_le_mul (hc k) h2 (by positivity) (by positivity)) h3
          (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring

private lemma hasDerivAt_besselJ_up (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (OMA.S_mo_424317.besselJ (n + 1))
      (OMA.S_mo_424317.besselJ n t -
        ((n + 1 : ℕ) : ℝ) / t * OMA.S_mo_424317.besselJ (n + 1) t) t := by
  have hd := hasDerivAt_even_series zero_le_one (jCoeff_abs (n + 1)) (n + 1) t
  refine hd.congr_deriv ?_
  have hs0 := summable_even_deriv zero_le_one (jCoeff_abs (n + 1)) (n + 1) t
  have hs1 := summable_even_series zero_le_one (jCoeff_abs (n + 1)) (n + 1) t
  suffices h : ∑' k : ℕ, (jCoeff (n + 1) k * (((n + 1 + 2 * k : ℕ) : ℝ) / 2) *
        (t / 2) ^ (n + 1 + 2 * k - 1) +
        ((n + 1 : ℕ) / t) * (jCoeff (n + 1) k * (t / 2) ^ (n + 1 + 2 * k))) =
      OMA.S_mo_424317.besselJ n t by
    rw [Summable.tsum_add hs0 (hs1.mul_left _), tsum_mul_left] at h
    change _ = _ - ((n + 1 : ℕ) : ℝ) / t *
      ∑' k, jCoeff (n + 1) k * (t / 2) ^ (n + 1 + 2 * k)
    linarith
  refine tsum_congr fun k => ?_
  have he1 : n + 1 + 2 * k - 1 = n + 2 * k := by omega
  have he2 : n + 1 + 2 * k = (n + 2 * k) + 1 := by omega
  have hnk : n + 1 + k = (n + k) + 1 := by omega
  rw [he1, he2, pow_succ]
  unfold jCoeff
  rw [hnk, Nat.factorial_succ (n + k)]
  have h1 : ((n + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : (((n + k).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have ht0 : t ≠ 0 := ht.ne'
  push_cast; field_simp; ring

private lemma hasDerivAt_besselFin (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselFin n)
      (∑ k ∈ Finset.range n,
        (((n - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) *
          ((((2 * (k : ℤ)) - (n : ℤ)) : ℝ) / 2) *
          (t / 2) ^ ((2 * (k : ℤ)) - (n : ℤ) - 1)) t := by
  unfold besselFin
  exact (HasDerivAt.fun_sum (u := Finset.range n)
      (A := fun (k : ℕ) (x : ℝ) => (((n - 1 - k).factorial : ℕ) : ℝ) /
        ((k.factorial : ℕ) : ℝ) * (x / 2) ^ ((2 * (k : ℤ)) - (n : ℤ)))
      (A' := fun k : ℕ => (((n - 1 - k).factorial : ℕ) : ℝ) /
        ((k.factorial : ℕ) : ℝ) * ((((2 * (k : ℤ)) - (n : ℤ)) : ℝ) / 2) *
        (t / 2) ^ ((2 * (k : ℤ)) - (n : ℤ) - 1))
      (x := t) fun k _ => by
        have hu : 0 < t / 2 := by linarith
        have hz := (hasDerivAt_zpow ((2 * (k : ℤ)) - (n : ℤ)) (t / 2)
          (Or.inl hu.ne')).comp t ((hasDerivAt_id' t).div_const 2)
        exact (hz.const_mul _).congr_deriv (by push_cast; ring))

private lemma besselY_eq (n : ℕ) (t : ℝ) :
    OMA.S_mo_424317.besselY n t =
      (2 / Real.pi) * (Real.log (t / 2) + Real.eulerMascheroniConstant) *
        OMA.S_mo_424317.besselJ n t -
      (1 / Real.pi) * besselFin n t - (1 / Real.pi) * besselReg n t := rfl

private lemma hasDerivAt_besselY_down (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (OMA.S_mo_424317.besselY n)
      ((n : ℝ) / t * OMA.S_mo_424317.besselY n t - OMA.S_mo_424317.besselY (n + 1) t) t := by
  have hu : 0 < t / 2 := by linarith
  have ht0 : t ≠ 0 := ht.ne'
  have hlog : HasDerivAt (fun x => Real.log (x / 2) + Real.eulerMascheroniConstant) (1 / t) t := by
    have := ((hasDerivAt_id' t).div_const 2).log hu.ne'
    exact (this.add_const Real.eulerMascheroniConstant).congr_deriv (by field_simp)
  have hJ := hasDerivAt_besselJ_down n ht
  have hterm1 : HasDerivAt
      (fun x => (2 / Real.pi) * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
        OMA.S_mo_424317.besselJ n x)
      ((2 / (Real.pi * t)) * OMA.S_mo_424317.besselJ n t +
        (2 / Real.pi) * (Real.log (t / 2) + Real.eulerMascheroniConstant) *
          ((n : ℝ) / t * OMA.S_mo_424317.besselJ n t -
            OMA.S_mo_424317.besselJ (n + 1) t)) t := by
    exact ((hlog.const_mul (2 / Real.pi)).mul hJ).congr_deriv (by ring)
  have hF := (hasDerivAt_besselFin n ht).const_mul (1 / Real.pi)
  have hR' := (hasDerivAt_even_series (by positivity) (rCoeff_abs n) n t).const_mul (1 / Real.pi)
  refine ((hterm1.sub hF).sub hR').congr_deriv ?_
  have hFeq : (∑ k ∈ Finset.range n,
        (((n - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) *
          ((((2 * (k : ℤ)) - (n : ℤ)) : ℝ) / 2) *
          (t / 2) ^ ((2 * (k : ℤ)) - (n : ℤ) - 1)) -
      (n : ℝ) / t * besselFin n t =
      -besselFin (n + 1) t + (1 / ((n.factorial : ℕ) : ℝ)) * (t / 2) ^ (n : ℤ) / (t / 2) := by
    unfold besselFin
    rw [Finset.sum_range_succ (f := fun k =>
      (((n + 1 - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) *
        (t / 2) ^ ((2 * (k : ℤ)) - ((n + 1 : ℕ) : ℤ))), Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hlast : (((n + 1 - 1 - n).factorial : ℕ) : ℝ) / ((n.factorial : ℕ) : ℝ) *
        (t / 2) ^ ((2 * (n : ℤ)) - ((n + 1 : ℕ) : ℤ)) =
        (1 / ((n.factorial : ℕ) : ℝ)) * (t / 2) ^ (n : ℤ) / (t / 2) := by
      have he : 2 * (n : ℤ) - ((n + 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [show n + 1 - 1 - n = 0 by omega, Nat.factorial_zero, Nat.cast_one, he,
        zpow_sub₀ hu.ne', zpow_one, mul_div_assoc]
    rw [hlast]
    have hsum : ∑ k ∈ Finset.range n,
        ((((n - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) *
          ((((2 * (k : ℤ)) - (n : ℤ)) : ℝ) / 2) *
          (t / 2) ^ ((2 * (k : ℤ)) - (n : ℤ) - 1) -
          (n : ℝ) / t * ((((n - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) *
            (t / 2) ^ ((2 * (k : ℤ)) - (n : ℤ)))) =
        -(∑ k ∈ Finset.range n,
          (((n + 1 - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) *
            (t / 2) ^ ((2 * (k : ℤ)) - ((n + 1 : ℕ) : ℤ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub1 : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
      have he1 : 2 * (k : ℤ) - ((n + 1 : ℕ) : ℤ) = 2 * (k : ℤ) - (n : ℤ) - 1 := by omega
      have hzp : (t / 2) ^ (2 * (k : ℤ) - (n : ℤ)) =
          (t / 2) ^ (2 * (k : ℤ) - (n : ℤ) - 1) * (t / 2) := by
        rw [← zpow_add_one₀ hu.ne', sub_add_cancel]
      rw [hsub1, Nat.factorial_succ, he1, hzp]
      have hnk : (((n - 1 - k + 1 : ℕ) : ℝ)) = (n : ℝ) - (k : ℝ) := by
        rw [show n - 1 - k + 1 = n - k by omega, Nat.cast_sub hkn.le]
      rw [Nat.cast_mul, hnk]
      have hkf : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    linarith
  have hReq : (∑' k : ℕ, rCoeff n k * (((n + 2 * k : ℕ) : ℝ) / 2) *
        (t / 2) ^ (n + 2 * k - 1)) - (n : ℝ) / t * besselReg n t -
      (2 / t) * OMA.S_mo_424317.besselJ n t =
      -besselReg (n + 1) t - (1 / ((n.factorial : ℕ) : ℝ)) * (t / 2) ^ (n : ℤ) / (t / 2) := by
    have hs0 := summable_even_deriv (by positivity) (rCoeff_abs n) n t
    have hs1 := summable_even_series (by positivity) (rCoeff_abs n) n t
    have hsJ := summable_even_series zero_le_one (jCoeff_abs n) n t
    unfold besselReg
    have hcomb : (∑' k : ℕ, rCoeff n k * (((n + 2 * k : ℕ) : ℝ) / 2) *
          (t / 2) ^ (n + 2 * k - 1)) -
        (n : ℝ) / t * (∑' k : ℕ, rCoeff n k * (t / 2) ^ (n + 2 * k)) -
        (2 / t) * OMA.S_mo_424317.besselJ n t =
        ∑' k : ℕ, (rCoeff n k * (((n + 2 * k : ℕ) : ℝ) / 2) * (t / 2) ^ (n + 2 * k - 1) -
          (n : ℝ) / t * (rCoeff n k * (t / 2) ^ (n + 2 * k)) -
          (2 / t) * (jCoeff n k * (t / 2) ^ (n + 2 * k))) := by
      change _ - _ - (2 / t) * (∑' k, jCoeff n k * (t / 2) ^ (n + 2 * k)) = _
      rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub hs0 (hs1.mul_left _),
        ← Summable.tsum_sub (hs0.sub (hs1.mul_left _)) (hsJ.mul_left _)]
    rw [hcomb, ((hs0.sub (hs1.mul_left _)).sub (hsJ.mul_left _)).tsum_eq_zero_add]
    have h0 : rCoeff n 0 * (((n + 2 * 0 : ℕ) : ℝ) / 2) * (t / 2) ^ (n + 2 * 0 - 1) -
        (n : ℝ) / t * (rCoeff n 0 * (t / 2) ^ (n + 2 * 0)) -
        (2 / t) * (jCoeff n 0 * (t / 2) ^ (n + 2 * 0)) =
        -(1 / ((n.factorial : ℕ) : ℝ)) * (t / 2) ^ (n : ℤ) / (t / 2) := by
      have hr0 : rCoeff n 0 * (((n + 2 * 0 : ℕ) : ℝ) / 2) * (t / 2) ^ (n + 2 * 0 - 1) -
          (n : ℝ) / t * (rCoeff n 0 * (t / 2) ^ (n + 2 * 0)) = 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simp only [mul_zero, add_zero]
          rw [show (t / 2) ^ n = (t / 2) ^ (n - 1) * (t / 2) by
            rw [← pow_succ, Nat.sub_add_cancel hn]]
          field_simp; ring
      rw [hr0, zero_sub, zpow_natCast]
      simp only [jCoeff, mul_zero, add_zero, pow_zero, Nat.factorial_zero, one_mul]
      field_simp
    rw [h0, ← tsum_neg]
    suffices htail : ∑' m : ℕ,
        (rCoeff n (m + 1) * (((n + 2 * (m + 1) : ℕ) : ℝ) / 2) *
          (t / 2) ^ (n + 2 * (m + 1) - 1) -
          (n : ℝ) / t * (rCoeff n (m + 1) * (t / 2) ^ (n + 2 * (m + 1))) -
          (2 / t) * (jCoeff n (m + 1) * (t / 2) ^ (n + 2 * (m + 1)))) =
        ∑' m : ℕ, -(rCoeff (n + 1) m * (t / 2) ^ (n + 1 + 2 * m)) by
      rw [htail]; ring
    refine tsum_congr fun m => ?_
    have he1 : n + 2 * (m + 1) - 1 = n + 1 + 2 * m := by omega
    have he2 : n + 2 * (m + 1) = (n + 1 + 2 * m) + 1 := by omega
    have hnm : n + 1 + m = n + (m + 1) := by omega
    rw [he1, he2, pow_succ]
    unfold rCoeff jCoeff
    rw [hR_succ m, Nat.factorial_succ m, hnm, pow_succ (-1 : ℝ)]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf : ((m.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hnf : (((n + (m + 1)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  simp only [besselY_eq]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hF' := congrArg ((1 / Real.pi) * ·) hFeq
  have hR'' := congrArg ((1 / Real.pi) * ·) hReq
  have h2pi : (2 / (Real.pi * t)) = (1 / Real.pi) * (2 / t) := by ring
  rw [h2pi]; change _ - _ - (1 / Real.pi) * _ = _
  linarith

private lemma hasDerivAt_besselY_up (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (OMA.S_mo_424317.besselY (n + 1))
      (OMA.S_mo_424317.besselY n t -
        ((n + 1 : ℕ) : ℝ) / t * OMA.S_mo_424317.besselY (n + 1) t) t := by
  have hu : 0 < t / 2 := by linarith
  have ht0 : t ≠ 0 := ht.ne'
  have hlog : HasDerivAt (fun x => Real.log (x / 2) + Real.eulerMascheroniConstant) (1 / t) t := by
    have := ((hasDerivAt_id' t).div_const 2).log hu.ne'
    exact (this.add_const Real.eulerMascheroniConstant).congr_deriv (by field_simp)
  have hJ := hasDerivAt_besselJ_up n ht
  have hterm1 : HasDerivAt
      (fun x => (2 / Real.pi) * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
        OMA.S_mo_424317.besselJ (n + 1) x)
      ((2 / (Real.pi * t)) * OMA.S_mo_424317.besselJ (n + 1) t +
        (2 / Real.pi) * (Real.log (t / 2) + Real.eulerMascheroniConstant) *
          (OMA.S_mo_424317.besselJ n t -
            ((n + 1 : ℕ) : ℝ) / t * OMA.S_mo_424317.besselJ (n + 1) t)) t := by
    exact ((hlog.const_mul (2 / Real.pi)).mul hJ).congr_deriv (by ring)
  have hF := (hasDerivAt_besselFin (n + 1) ht).const_mul (1 / Real.pi)
  have hR' := (hasDerivAt_even_series (by positivity)
    (rCoeff_abs (n + 1)) (n + 1) t).const_mul (1 / Real.pi)
  refine ((hterm1.sub hF).sub hR').congr_deriv ?_
  have hFeq : (∑ k ∈ Finset.range (n + 1),
        (((n + 1 - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) *
          ((((2 * (k : ℤ)) - ((n + 1 : ℕ) : ℤ)) : ℝ) / 2) *
          (t / 2) ^ ((2 * (k : ℤ)) - ((n + 1 : ℕ) : ℤ) - 1)) +
      ((n + 1 : ℕ) : ℝ) / t * besselFin (n + 1) t = besselFin n t := by
    unfold besselFin
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_range_succ']
    have h0 : (((n + 1 - 1 - 0).factorial : ℕ) : ℝ) / ((Nat.factorial 0 : ℕ) : ℝ) *
        ((((2 * (0 : ℤ)) - ((n + 1 : ℕ) : ℤ)) : ℝ) / 2) *
        (t / 2) ^ ((2 * (0 : ℤ)) - ((n + 1 : ℕ) : ℤ) - 1) +
        ((n + 1 : ℕ) : ℝ) / t *
          ((((n + 1 - 1 - 0).factorial : ℕ) : ℝ) / ((Nat.factorial 0 : ℕ) : ℝ) *
            (t / 2) ^ ((2 * (0 : ℤ)) - ((n + 1 : ℕ) : ℤ))) = 0 := by
      have hzp : (t / 2) ^ ((2 * (0 : ℤ)) - ((n + 1 : ℕ) : ℤ)) =
          (t / 2) ^ ((2 * (0 : ℤ)) - ((n + 1 : ℕ) : ℤ) - 1) * (t / 2) := by
        rw [← zpow_add_one₀ hu.ne', sub_add_cancel]
      rw [hzp]; push_cast; field_simp; ring
    refine (add_eq_left.mpr h0).trans (Finset.sum_congr rfl fun j _ => ?_)
    have hsub : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
    have he1 : 2 * ((j + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) - 1 = 2 * (j : ℤ) - (n : ℤ) := by omega
    have he2 : 2 * ((j + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = (2 * (j : ℤ) - (n : ℤ)) + 1 := by omega
    rw [hsub, he1, he2, zpow_add_one₀ hu.ne', Nat.factorial_succ j]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hjf : ((j.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hReq : (∑' k : ℕ, rCoeff (n + 1) k * (((n + 1 + 2 * k : ℕ) : ℝ) / 2) *
        (t / 2) ^ (n + 1 + 2 * k - 1)) +
      ((n + 1 : ℕ) : ℝ) / t * besselReg (n + 1) t -
      (2 / t) * OMA.S_mo_424317.besselJ (n + 1) t = besselReg n t := by
    have hs0 := summable_even_deriv (by positivity) (rCoeff_abs (n + 1)) (n + 1) t
    have hs1 := summable_even_series (by positivity) (rCoeff_abs (n + 1)) (n + 1) t
    have hsJ := summable_even_series zero_le_one (jCoeff_abs (n + 1)) (n + 1) t
    unfold besselReg
    change _ + _ - (2 / t) * (∑' k, jCoeff (n + 1) k * (t / 2) ^ (n + 1 + 2 * k)) = _
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add hs0 (hs1.mul_left _),
      ← Summable.tsum_sub (hs0.add (hs1.mul_left _)) (hsJ.mul_left _)]
    refine tsum_congr fun k => ?_
    have he1 : n + 1 + 2 * k - 1 = n + 2 * k := by omega
    have he2 : n + 1 + 2 * k = (n + 2 * k) + 1 := by omega
    have hnk : n + 1 + k = (n + k) + 1 := by omega
    rw [he1, he2, pow_succ]
    unfold rCoeff jCoeff
    rw [hnk, hR_succ (n + k), Nat.factorial_succ (n + k)]
    have h1 : ((n + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : (((n + k).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  simp only [besselY_eq]
  have hF' := congrArg ((1 / Real.pi) * ·) hFeq
  have hR'' := congrArg ((1 / Real.pi) * ·) hReq
  have h2pi : (2 / (Real.pi * t)) = (1 / Real.pi) * (2 / t) := by ring
  rw [h2pi]; change _ - _ - (1 / Real.pi) * _ = _
  linarith

private lemma hasDerivAt_besselY_zero {t : ℝ} (ht : 0 < t) :
    HasDerivAt (OMA.S_mo_424317.besselY 0) (-OMA.S_mo_424317.besselY 1 t) t := by
  simpa using hasDerivAt_besselY_down 0 ht

private lemma besselY_recurrence {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    OMA.S_mo_424317.besselY (n + 1) t =
      (2 * (n : ℝ) / t) * OMA.S_mo_424317.besselY n t -
        OMA.S_mo_424317.besselY (n - 1) t := by
  have h1 := hasDerivAt_besselY_down n ht
  have h2 : HasDerivAt (OMA.S_mo_424317.besselY n)
      (OMA.S_mo_424317.besselY (n - 1) t - (n : ℝ) / t * OMA.S_mo_424317.besselY n t) t := by
    have := hasDerivAt_besselY_up (n - 1) ht
    rw [Nat.sub_add_cancel hn] at this
    simpa [Nat.cast_sub hn] using this
  have hEq := h1.unique h2
  have : (2 * (n : ℝ) / t) = (n : ℝ) / t + (n : ℝ) / t := by ring
  rw [this]; linarith

private noncomputable def besselYd (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) / t * OMA.S_mo_424317.besselY n t - OMA.S_mo_424317.besselY (n + 1) t

private lemma hasDerivAt_besselY (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (OMA.S_mo_424317.besselY n) (besselYd n t) t :=
  hasDerivAt_besselY_down n ht

private lemma hasDerivAt_besselYd (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselYd n)
      (-(besselYd n t) / t + ((n : ℝ) ^ 2 / t ^ 2 - 1) * OMA.S_mo_424317.besselY n t) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hq : HasDerivAt (fun x : ℝ => (n : ℝ) / x) (-(n : ℝ) / t ^ 2) t := by
    simpa [div_eq_mul_inv, sq, mul_comm] using (hasDerivAt_inv ht0).const_mul (n : ℝ)
  have h1 := hq.mul (hasDerivAt_besselY_down n ht)
  have h2 := hasDerivAt_besselY_up n ht
  refine (h1.sub h2).congr_deriv ?_
  unfold besselYd; push_cast; field_simp; ring

private lemma continuousOn_besselY (n : ℕ) :
    ContinuousOn (OMA.S_mo_424317.besselY n) (Ioi 0) :=
  fun _ ht => (hasDerivAt_besselY n ht).continuousAt.continuousWithinAt

private lemma continuousOn_besselYd (n : ℕ) :
    ContinuousOn (besselYd n) (Ioi 0) :=
  fun _ ht => (hasDerivAt_besselYd n ht).continuousAt.continuousWithinAt

private lemma besselY_small_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      |OMA.S_mo_424317.besselY n t| ≤ C * (1 + |Real.log t|) * t ^ (-(n : ℤ)) := by
  have hsumJ : Summable (fun k : ℕ => (1 : ℝ) / ((k.factorial : ℕ) : ℝ)) := by
    simpa using Real.summable_pow_div_factorial 1
  let CJ : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k.factorial : ℕ) : ℝ)
  let CR : ℝ := ((n + 2 : ℕ) : ℝ) * CJ
  let CF : ℝ := ∑ k ∈ Finset.range n,
    (((n - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) * (2 : ℝ) ^ n
  let C : ℝ := (2 / Real.pi) * (1 + Real.log 2 + |Real.eulerMascheroniConstant|) * CJ +
    (1 / Real.pi) * CF + (1 / Real.pi) * CR + 1
  refine ⟨C, by
    have hCJ : 0 ≤ CJ := tsum_nonneg fun _ => by positivity
    have hCR : 0 ≤ CR := mul_nonneg (by positivity) hCJ
    have hCF : 0 ≤ CF := Finset.sum_nonneg fun _ _ => by positivity
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [C]; positivity, ?_⟩
  intro t ⟨ht0, ht1⟩
  have hu0 : 0 < t / 2 := by linarith
  have hu1 : |t / 2| ≤ 1 := by rw [abs_of_pos hu0]; linarith
  have htn : (1 : ℝ) ≤ t ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact one_le_inv₀ (pow_pos ht0 n) |>.mpr (pow_le_one₀ ht0.le ht1)
  have hlog_nonneg : 0 ≤ |Real.log t| := abs_nonneg _
  have hJb : |OMA.S_mo_424317.besselJ n t| ≤ CJ := by
    have hs := summable_even_series zero_le_one (jCoeff_abs n) n t
    calc |OMA.S_mo_424317.besselJ n t|
        = ‖∑' k : ℕ, jCoeff n k * (t / 2) ^ (n + 2 * k)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖jCoeff n k * (t / 2) ^ (n + 2 * k)‖ := norm_tsum_le_tsum_norm hs.norm
      _ ≤ CJ := Summable.tsum_le_tsum (fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu1)).trans
            (jCoeff_abs n k)) hs.norm hsumJ
  have hRb : |besselReg n t| ≤ CR := by
    have hs := summable_even_series (by positivity) (rCoeff_abs n) n t
    calc |besselReg n t|
        = ‖∑' k : ℕ, rCoeff n k * (t / 2) ^ (n + 2 * k)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖rCoeff n k * (t / 2) ^ (n + 2 * k)‖ := norm_tsum_le_tsum_norm hs.norm
      _ ≤ CR := by
          have hleR : ∀ k : ℕ, ‖rCoeff n k * (t / 2) ^ (n + 2 * k)‖ ≤
              ((n + 2 : ℕ) : ℝ) * ((1 : ℝ) / ((k.factorial : ℕ) : ℝ)) := fun k => by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_one_div]
            exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu1)).trans
              (rCoeff_abs n k)
          exact (Summable.tsum_le_tsum hleR hs.norm (hsumJ.mul_left _)).trans_eq tsum_mul_left
  have hFb : |besselFin n t| ≤ CF * t ^ (-(n : ℤ)) := by
    unfold besselFin
    calc |∑ k ∈ Finset.range n,
          (((n - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) *
            (t / 2) ^ (2 * (k : ℤ) - (n : ℤ))|
        ≤ ∑ k ∈ Finset.range n,
            (((n - 1 - k).factorial : ℕ) : ℝ) / ((k.factorial : ℕ) : ℝ) *
              (t / 2) ^ (2 * (k : ℤ) - (n : ℤ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun k _ => abs_of_nonneg (by positivity))
      _ ≤ CF * t ^ (-(n : ℤ)) := by
          dsimp [CF]; rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (t / 2) ^ (2 * (k : ℤ) - (n : ℤ)) =
              (t / 2) ^ (2 * k) * (t / 2) ^ (-(n : ℤ)) := by
            rw [sub_eq_add_neg, zpow_add₀ (show t / 2 ≠ 0 by linarith),
              show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
          have h2 : (t / 2) ^ (-(n : ℤ)) = (2 : ℝ) ^ n * t ^ (-(n : ℤ)) := by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow, inv_div, div_eq_mul_inv]
          rw [h1, h2]
          exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hu0.le (by linarith))
  have hlogb : |Real.log (t / 2) + Real.eulerMascheroniConstant| ≤
      (1 + Real.log 2 + |Real.eulerMascheroniConstant|) * (1 + |Real.log t|) := by
    rw [Real.log_div ht0.ne' two_ne_zero]
    have h1 := (abs_add_le (Real.log t - Real.log 2) Real.eulerMascheroniConstant).trans
      (add_le_add_left (abs_sub (Real.log t) (Real.log 2)) _)
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))] at h1
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), abs_nonneg Real.eulerMascheroniConstant]
  rw [besselY_eq]
  have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c =>
    (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  refine (htri _ _ _).trans ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht1' : |(2 / Real.pi) * (Real.log (t / 2) + Real.eulerMascheroniConstant) *
      OMA.S_mo_424317.besselJ n t| ≤
      (2 / Real.pi) * (1 + Real.log 2 + |Real.eulerMascheroniConstant|) * CJ *
        (1 + |Real.log t|) * t ^ (-(n : ℤ)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
    have hA : |Real.log (t / 2) + Real.eulerMascheroniConstant| * |OMA.S_mo_424317.besselJ n t| ≤
        (1 + Real.log 2 + |Real.eulerMascheroniConstant|) * (1 + |Real.log t|) * CJ :=
      mul_le_mul hlogb hJb (abs_nonneg _) (by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity)
    have hB := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 / Real.pi by positivity)
    have hCJ : 0 ≤ CJ := tsum_nonneg fun _ => by positivity
    have hK : 0 ≤ (2 / Real.pi) * (1 + Real.log 2 + |Real.eulerMascheroniConstant|) * CJ *
        (1 + |Real.log t|) := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
    calc (2 / Real.pi) * |Real.log (t / 2) + Real.eulerMascheroniConstant| *
          |OMA.S_mo_424317.besselJ n t|
        ≤ (2 / Real.pi) * (1 + Real.log 2 + |Real.eulerMascheroniConstant|) * CJ *
            (1 + |Real.log t|) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left htn hK
  have ht2' : |(1 / Real.pi) * besselFin n t| ≤
      (1 / Real.pi) * CF * (1 + |Real.log t|) * t ^ (-(n : ℤ)) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hCF : 0 ≤ (1 / Real.pi) * CF :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    calc (1 / Real.pi) * |besselFin n t|
        ≤ (1 / Real.pi) * CF * 1 * t ^ (-(n : ℤ)) := by
          have := mul_le_mul_of_nonneg_left hFb (show 0 ≤ 1 / Real.pi by positivity); linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hCF) (by positivity)
  have ht3' : |(1 / Real.pi) * besselReg n t| ≤
      (1 / Real.pi) * CR * (1 + |Real.log t|) * t ^ (-(n : ℤ)) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hCR : 0 ≤ (1 / Real.pi) * CR :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))
    calc (1 / Real.pi) * |besselReg n t|
        ≤ (1 / Real.pi) * CR * 1 * 1 := by
          have := mul_le_mul_of_nonneg_left hRb (show 0 ≤ 1 / Real.pi by positivity); linarith
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCR) htn
          zero_le_one (mul_nonneg hCR (by linarith))
  have h1t : 0 ≤ (1 + |Real.log t|) * t ^ (-(n : ℤ)) := by positivity
  dsimp [C]; nlinarith

private lemma besselYd_small_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      |besselYd n t| ≤ C * (1 + |Real.log t|) * t ^ (-((n + 1 : ℕ) : ℤ)) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := besselY_small_bound n
  obtain ⟨C₂, hC₂, hb₂⟩ := besselY_small_bound (n + 1)
  refine ⟨(n : ℝ) * C₁ + C₂ + 1, by positivity, fun t ht => ?_⟩
  unfold besselYd
  have hzp : t ^ (-((n + 1 : ℕ) : ℤ)) = t ^ (-(n : ℤ)) / t := by
    rw [Nat.cast_succ, neg_add, zpow_add₀ ht.1.ne', zpow_neg_one, div_eq_mul_inv]
  have h1 : |(n : ℝ) / t * OMA.S_mo_424317.besselY n t| ≤
      (n : ℝ) * C₁ * (1 + |Real.log t|) * t ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos ht.1, hzp]
    have := mul_le_mul_of_nonneg_left (hb₁ t ht) (div_nonneg (Nat.cast_nonneg n) ht.1.le)
    linarith [show (n : ℝ) / t * (C₁ * (1 + |Real.log t|) * t ^ (-(n : ℤ))) =
      (n : ℝ) * C₁ * (1 + |Real.log t|) * (t ^ (-(n : ℤ)) / t) by ring]
  have h2 := hb₂ t ht
  have h3 := abs_sub ((n : ℝ) / t * OMA.S_mo_424317.besselY n t)
    (OMA.S_mo_424317.besselY (n + 1) t)
  have hpos : 0 ≤ (1 + |Real.log t|) * t ^ (-((n + 1 : ℕ) : ℤ)) :=
    mul_nonneg (by positivity) (zpow_nonneg ht.1.le _)
  nlinarith

private lemma besselY_large_bound (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 1 ≤ t →
      |OMA.S_mo_424317.besselY n t| ≤ M * t ^ (-(1 / 2 : ℝ)) ∧
        |besselYd n t| ≤ M * t ^ (-(1 / 2 : ℝ)) := by
  let u (t : ℝ) : ℝ := √t * OMA.S_mo_424317.besselY n t
  let v (t : ℝ) : ℝ := (1 / (2 * √t)) * OMA.S_mo_424317.besselY n t + √t * besselYd n t
  let E (t : ℝ) : ℝ := v t ^ 2 + u t ^ 2
  set K : ℝ := |(n : ℝ) ^ 2 - 1 / 4|
  let Φ (t : ℝ) : ℝ := E t * Real.exp (K / t)
  have hΦd : ∀ t : ℝ, 1 ≤ t →
      HasDerivAt Φ ((2 * ((n : ℝ) ^ 2 - 1 / 4) * u t * v t - K * E t) / t ^ 2 *
        Real.exp (K / t)) t := by
    intro t ht1
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hs : 0 < √t := Real.sqrt_pos.mpr ht
    have hsq : √t ^ 2 = t := Real.sq_sqrt ht.le
    have hdu : HasDerivAt u (v t) t :=
      (Real.hasDerivAt_sqrt ht.ne').mul (hasDerivAt_besselY n ht)
    have hdv : HasDerivAt v ((((n : ℝ) ^ 2 - 1 / 4) / t ^ 2 - 1) * u t) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 / (2 * √x)) (-1 / (4 * t * √t)) t := by
        have h0 : HasDerivAt (fun x : ℝ => (2 * √x)⁻¹) (-1 / (4 * t * √t)) t :=
          (((Real.hasDerivAt_sqrt ht.ne').const_mul 2).inv (by positivity)).congr_deriv
            (by field_simp; rw [hsq]; ring)
        exact h0.congr_of_eventuallyEq (Eventually.of_forall fun x => one_div (2 * √x))
      have h2 := (h1.mul (hasDerivAt_besselY n ht)).add
        ((Real.hasDerivAt_sqrt ht.ne').mul (hasDerivAt_besselYd n ht))
      refine h2.congr_deriv ?_
      dsimp [u]; field_simp; rw [hsq]; ring
    have hdE : HasDerivAt E (2 * ((n : ℝ) ^ 2 - 1 / 4) * u t * v t / t ^ 2) t := by
      exact ((hdv.pow 2).add (hdu.pow 2)).congr_deriv (by field_simp; ring)
    have hdexp : HasDerivAt (fun x : ℝ => Real.exp (K / x))
        (Real.exp (K / t) * (-K / t ^ 2)) t := by
      have hk : HasDerivAt (fun x : ℝ => K / x) (-K / t ^ 2) t := by
        simpa [div_eq_mul_inv, sq, neg_div, mul_comm] using (hasDerivAt_inv ht.ne').const_mul K
      exact hk.exp
    exact (hdE.mul hdexp).congr_deriv (by field_simp; ring)
  have hΦle : ∀ t : ℝ, 1 ≤ t → Φ t ≤ Φ 1 := by
    intro t ht1
    have hanti : AntitoneOn Φ (Ici 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
        (fun x hx => (hΦd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hΦd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      rw [(hΦd x (interior_subset hx)).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x))
        (Real.exp_pos _).le
      have habs : 2 * ((n : ℝ) ^ 2 - 1 / 4) * u x * v x ≤ K * (2 * |u x| * |v x|) := by
        have := le_abs_self (((n : ℝ) ^ 2 - 1 / 4) * (2 * u x * v x))
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        dsimp [K]; linarith
      have ham : 2 * |u x| * |v x| ≤ E x := by
        dsimp [E]; nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
      nlinarith [abs_nonneg ((n : ℝ) ^ 2 - 1 / 4)]
    exact hanti (le_rfl : (1 : ℝ) ≤ 1) ht1 ht1
  set B : ℝ := √(Φ 1) + 1
  refine ⟨2 * B, by positivity, fun t ht1 => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  have hEB : E t ≤ B ^ 2 := by
    have h1 : E t ≤ Φ t := le_mul_of_one_le_right (by dsimp [E]; positivity)
      (Real.one_le_exp (by positivity))
    have h2 : Φ 1 ≤ B ^ 2 := by
      have hΦ0 : 0 ≤ Φ 1 := mul_nonneg (by dsimp [E]; positivity) (Real.exp_pos _).le
      dsimp [B]; nlinarith [Real.sq_sqrt hΦ0, Real.sqrt_nonneg (Φ 1)]
    exact (h1.trans (hΦle t ht1)).trans h2
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hub : |u t| ≤ B := abs_le.mpr (abs_le_of_sq_le_sq'
    (by dsimp [E] at hEB; nlinarith [sq_nonneg (v t)]) hB0)
  have hvb : |v t| ≤ B := abs_le.mpr (abs_le_of_sq_le_sq'
    (by dsimp [E] at hEB; nlinarith [sq_nonneg (u t)]) hB0)
  have hrp : t ^ (-(1 / 2 : ℝ)) = 1 / √t := by
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hrp]
  have hYb : |OMA.S_mo_424317.besselY n t| ≤ B / √t := by
    rw [le_div_iff₀ hs, mul_comm, ← abs_of_pos hs, ← abs_mul]; exact hub
  have hBpos : 0 < B := by dsimp [B]; positivity
  refine ⟨by rw [mul_one_div, two_mul, add_div]; linarith [div_pos hBpos hs], ?_⟩
  have hdb : √t * |besselYd n t| ≤ 2 * B := by
    have heq : √t * besselYd n t = v t - u t / (2 * t) := by
      dsimp [u, v]; field_simp; rw [Real.sq_sqrt ht.le]; ring
    have h1 : |√t * besselYd n t| ≤ |v t| + |u t| / (2 * t) := by
      rw [heq]; refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * t by linarith)]
    rw [abs_mul, abs_of_pos hs] at h1
    have h2 : |u t| / (2 * t) ≤ B := by
      rw [div_le_iff₀ (show (0 : ℝ) < 2 * t by linarith)]; nlinarith
    linarith
  rw [mul_one_div, le_div_iff₀ hs, mul_comm]; exact hdb

private lemma tendsto_mul_besselY_one_zero :
    Tendsto (fun t : ℝ => t * OMA.S_mo_424317.besselY 1 t) (𝓝[>] 0) (𝓝 (-(2 / Real.pi))) := by
  have hsumJ : Summable (fun k : ℕ => (1 : ℝ) / ((k.factorial : ℕ) : ℝ)) := by
    simpa using Real.summable_pow_div_factorial 1
  set CJ : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k.factorial : ℕ) : ℝ)
  have hCJ : 0 ≤ CJ := tsum_nonneg fun _ => by positivity
  have hJ1 : ∀ t ∈ Ioc (0 : ℝ) 1, |OMA.S_mo_424317.besselJ 1 t| ≤ CJ * t := by
    intro t ⟨ht0, ht1⟩
    have hs := summable_even_series zero_le_one (jCoeff_abs 1) 1 t
    have hu : t / 2 ≤ 1 := by linarith
    calc |OMA.S_mo_424317.besselJ 1 t|
        ≤ ∑' k : ℕ, ‖jCoeff 1 k * (t / 2) ^ (1 + 2 * k)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' k : ℕ, (1 / ((k.factorial : ℕ) : ℝ)) * t := by
          refine Summable.tsum_le_tsum (fun k => ?_) hs.norm (hsumJ.mul_right t)
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (show (0 : ℝ) < t / 2 by linarith),
            pow_add, pow_one]
          have hp : (t / 2) * (t / 2) ^ (2 * k) ≤ t := by
            have := pow_le_one₀ (by linarith) hu (n := 2 * k); nlinarith
          exact mul_le_mul (jCoeff_abs 1 k) hp (by positivity) (by positivity)
      _ = CJ * t := tsum_mul_right
  have hR1 : ∀ t ∈ Ioc (0 : ℝ) 1, |besselReg 1 t| ≤ 3 * CJ * t := by
    intro t ⟨ht0, ht1⟩
    have hs := summable_even_series (by positivity) (rCoeff_abs 1) 1 t
    calc |besselReg 1 t|
        ≤ ∑' k : ℕ, ‖rCoeff 1 k * (t / 2) ^ (1 + 2 * k)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' k : ℕ, ((3 : ℝ) / ((k.factorial : ℕ) : ℝ)) * t := by
          have hsR : Summable (fun k : ℕ => (3 : ℝ) / ((k.factorial : ℕ) : ℝ) * t) :=
            ((hsumJ.mul_left (3 : ℝ)).mul_right t).congr fun k => by ring
          refine Summable.tsum_le_tsum (fun k => ?_) hs.norm hsR
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (show (0 : ℝ) < t / 2 by linarith),
            pow_add, pow_one]
          have hp : (t / 2) * (t / 2) ^ (2 * k) ≤ t := by
            have := pow_le_one₀ (by linarith) (show t / 2 ≤ 1 by linarith) (n := 2 * k); nlinarith
          have hrc : |rCoeff 1 k| ≤ (3 : ℝ) / ((k.factorial : ℕ) : ℝ) := by
            have h0 := rCoeff_abs 1 k; norm_num at h0; exact h0
          exact mul_le_mul hrc hp (by positivity) (by positivity)
      _ = 3 * CJ * t := by
          have : (∑' k : ℕ, (3 : ℝ) / ((k.factorial : ℕ) : ℝ) * t) =
              ∑' k : ℕ, (3 * t) * ((1 : ℝ) / ((k.factorial : ℕ) : ℝ)) :=
            tsum_congr fun k => by ring
          rw [this, tsum_mul_left]; dsimp [CJ]; ring
  have hlogt : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht0_lim : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_id.continuousWithinAt
  have hrem_lim : Tendsto (fun t : ℝ =>
      (2 / Real.pi) * CJ *
        (t * (|t * Real.log t| + (Real.log 2 + |Real.eulerMascheroniConstant|) * t)) +
        (1 / Real.pi) * (3 * CJ) * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 := hlogt.abs
    have h2 := (h1.add (ht0_lim.const_mul (Real.log 2 + |Real.eulerMascheroniConstant|)))
    have h3 := (ht0_lim.mul h2).const_mul ((2 / Real.pi) * CJ)
    have h4 := (ht0_lim.pow 2).const_mul ((1 / Real.pi) * (3 * CJ))
    simpa using h3.add h4
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (eventually_mem_nhdsWithin.mono fun _ _ => norm_nonneg _) ?_ hrem_lim)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  rw [Real.norm_eq_abs, besselY_eq]
  have hF1 : t * ((1 / Real.pi) * besselFin 1 t) = 2 / Real.pi := by
    unfold besselFin; simp
    have htne : t ≠ 0 := ht.1.ne'; field_simp
  have hrew : t * ((2 / Real.pi) * (Real.log (t / 2) + Real.eulerMascheroniConstant) *
        OMA.S_mo_424317.besselJ 1 t -
      (1 / Real.pi) * besselFin 1 t - (1 / Real.pi) * besselReg 1 t) - -(2 / Real.pi) =
      (2 / Real.pi) * (t * (Real.log (t / 2) + Real.eulerMascheroniConstant)) *
        OMA.S_mo_424317.besselJ 1 t - (1 / Real.pi) * t * besselReg 1 t := by
    linarith
  rw [hrew]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 / Real.pi by positivity), abs_mul,
      abs_of_pos ht.1, Real.log_div ht.1.ne' two_ne_zero]
    have hl : t * |Real.log t - Real.log 2 + Real.eulerMascheroniConstant| ≤
        |t * Real.log t| + (Real.log 2 + |Real.eulerMascheroniConstant|) * t := by
      have h1 := (abs_add_le (Real.log t - Real.log 2) Real.eulerMascheroniConstant).trans
        (add_le_add_left (abs_sub (Real.log t) (Real.log 2)) _)
      rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))] at h1
      rw [abs_mul, abs_of_pos ht.1]
      nlinarith [ht.1]
    have := mul_le_mul hl (hJ1 t ht) (abs_nonneg _) (by
      have ht0 : 0 < t := ht.1
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 / Real.pi by positivity)
    linarith
  · rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / Real.pi by positivity), abs_of_pos ht.1]
    have := mul_le_mul_of_nonneg_left (hR1 t ht)
      (mul_nonneg (show (0 : ℝ) ≤ 1 / Real.pi by positivity) ht.1.le)
    nlinarith

/-! ### Section 2: Truncated Mellin transforms and meromorphic/entire continuations -/

private lemma cpow_add_one_ne {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    z ^ (w + 1) = z ^ w * z := by
  rw [Complex.cpow_add _ _ hz, Complex.cpow_one]

private lemma hasDerivAt_ofReal_cpow_pos {t : ℝ} (ht : 0 < t) (r : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ r) (r * (t : ℂ) ^ (r - 1)) t := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t : ℂ)⁻¹) t := by
    simpa only [Complex.ofReal_inv] using (Real.hasDerivAt_log ht.ne').ofReal_comp
  have hexp := (hlog.const_mul r).cexp
  have hev : (fun x : ℝ => Complex.exp (r * (Real.log x : ℂ))) =ᶠ[𝓝 t]
      fun x : ℝ => (x : ℂ) ^ r := by
    filter_upwards [Ioi_mem_nhds ht] with x (hx : 0 < x)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, mul_comm]
  refine (hexp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [Complex.cpow_sub _ _ htC, Complex.cpow_one, Complex.cpow_def_of_ne_zero htC,
    ← Complex.ofReal_log ht.le]
  field_simp [htC]

private lemma tendsto_rpow_nhds_zero_of_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun a : ℝ => a ^ p) (𝓝 0) (𝓝 0) := by
  simpa only [Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto

private lemma tendsto_setIntegral_Ioc_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IntegrableOn f (Ioo 0 1)) :
    Tendsto (fun a : ℝ => ∫ t in Ioc a 1, f t) (𝓝[>] 0) (𝓝 (∫ t in Ioo (0 : ℝ) 1, f t)) := by
  have h1 : Tendsto (fun a : ℝ => ∫ t in Ioo (0 : ℝ) 1, Set.indicator (Ioc a 1) f t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioo (0 : ℝ) 1, f t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
      (Eventually.of_forall fun _ => hf.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun _ => ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ =>
        norm_indicator_le_norm_self _ _)
      hf.norm
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT ht.1] with a ha
          exact (Set.indicator_of_mem (show t ∈ Ioc a 1 from ⟨ha.2, ht.2.le⟩) f).symm))
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    show Ioc a 1 ∩ Ioo 0 1 = Ioo a 1 by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ => ⟨h1, h4⟩,
        fun ⟨h1, h2⟩ => ⟨⟨h1, h2.le⟩, ⟨lt_trans ha.1 h1, h2⟩⟩⟩,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_rpow_log_Ioo {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => t ^ (δ - 1) * (1 + |Real.log t|)) (Ioo 0 1) := by
  have hlog : ∀ t ∈ Ioo (0 : ℝ) 1, |Real.log t| ≤ (2 / δ) * t ^ (-(δ / 2)) := by
    intro t ⟨ht0, ht1⟩
    rw [abs_of_neg (Real.log_neg ht0 ht1)]
    have h1 := Real.add_one_le_exp (-(δ / 2) * Real.log t)
    rw [mul_comm, Real.exp_mul, Real.exp_log ht0] at h1
    have h2 : (δ / 2) * (-Real.log t) ≤ t ^ (-(δ / 2)) := by linarith
    have := (le_div_iff₀ (show 0 < δ / 2 by linarith)).mpr
      (by linarith : (-Real.log t) * (δ / 2) ≤ t ^ (-(δ / 2)))
    refine this.trans_eq ?_; field_simp
  have hint1 : IntegrableOn (fun t : ℝ => t ^ (δ - 1)) (Ioo 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < δ - 1)).1.mono_set
      Ioo_subset_Ioc_self
  have hint2 : IntegrableOn (fun t : ℝ => t ^ (δ / 2 - 1)) (Ioo 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < δ / 2 - 1)).1.mono_set
      Ioo_subset_Ioc_self
  have hdom : IntegrableOn (fun t : ℝ => t ^ (δ - 1) + (2 / δ) * t ^ (δ / 2 - 1)) (Ioo 0 1) :=
    hint1.add (hint2.const_mul _)
  refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
  · exact ((continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx.1)).mul
      (continuousOn_const.add (Real.continuousOn_log.mono
        (fun x hx => ne_of_gt hx.1)).abs)).aestronglyMeasurable measurableSet_Ioo
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (by positivity)),
      mul_add, mul_one]
    refine add_le_add_right ?_ _
    calc t ^ (δ - 1) * |Real.log t|
        ≤ t ^ (δ - 1) * ((2 / δ) * t ^ (-(δ / 2))) :=
          mul_le_mul_of_nonneg_left (hlog t ht) (Real.rpow_nonneg ht.1.le _)
      _ = (2 / δ) * t ^ (δ / 2 - 1) := by
          rw [mul_left_comm, ← Real.rpow_add ht.1]; congr 2; ring

private lemma norm_cpow_of_pos {t : ℝ} (ht : 0 < t) (w : ℂ) :
    ‖(t : ℂ) ^ w‖ = t ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht w

private lemma integrableOn_mellin1 (n : ℕ) {z : ℂ} (hz : (n : ℝ) < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ))
      (Ioo 0 1) := by
  obtain ⟨C, _, hC⟩ := besselY_small_bound n
  have hdom := (integrableOn_rpow_log_Ioo (sub_pos.mpr hz)).const_mul C
  refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
  · have hc : ContinuousOn (fun t : ℝ =>
        (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ)) (Ioo 0 1) := by
      intro t ht
      refine ContinuousWithinAt.mul ?_
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          ((continuousOn_besselY n).mono Ioo_subset_Ioi_self t ht))
      exact ((Complex.continuousAt_ofReal_cpow_const t (z - 1)
        (Or.inr ht.1.ne')).continuousWithinAt)
    exact hc.aestronglyMeasurable measurableSet_Ioo
  · rw [norm_mul, norm_cpow_of_pos ht.1, Complex.norm_real, Real.norm_eq_abs, Complex.sub_re,
      Complex.one_re]
    calc t ^ (z.re - 1) * |OMA.S_mo_424317.besselY n t|
        ≤ t ^ (z.re - 1) * (C * (1 + |Real.log t|) * t ^ (-(n : ℤ))) :=
          mul_le_mul_of_nonneg_left (hC t ⟨ht.1, ht.2.le⟩) (Real.rpow_nonneg ht.1.le _)
      _ = C * (t ^ (z.re - (n : ℝ) - 1) * (1 + |Real.log t|)) := by
          rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
          have : t ^ (z.re - 1) * t ^ (-(n : ℝ)) = t ^ (z.re - (n : ℝ) - 1) := by
            rw [← Real.rpow_add ht.1]; congr 1; ring
          rw [← this]; ring

private lemma integrableOn_mellin2 (n : ℕ) {z : ℂ} (hz : z.re < 1 / 2) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ))
      (Ioi 1) := by
  obtain ⟨M, _, hM⟩ := besselY_large_bound n
  have hdom : IntegrableOn (fun t : ℝ => M * t ^ (z.re - 3 / 2)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 3 / 2 < -1) zero_lt_one).const_mul M
  refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  · have htpos : ∀ x ∈ Ioi (1 : ℝ), 0 < x := fun x hx => lt_trans zero_lt_one hx
    have hc : ContinuousOn (fun t : ℝ =>
        (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ)) (Ioi 1) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t (z - 1)
        (Or.inr (htpos t ht).ne')).continuousWithinAt.mul
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          ((continuousOn_besselY n).mono (fun x hx => htpos x hx) t ht))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, norm_cpow_of_pos ht0, Complex.norm_real, Real.norm_eq_abs, Complex.sub_re,
      Complex.one_re]
    calc t ^ (z.re - 1) * |OMA.S_mo_424317.besselY n t|
        ≤ t ^ (z.re - 1) * (M * t ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hM t ht.le).1 (Real.rpow_nonneg ht0.le _)
      _ = M * t ^ (z.re - 3 / 2) := by
          rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; ring

private noncomputable def rawF1 (n : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ)

private noncomputable def rawF2 (n : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ)

private lemma differentiableOn_rawF1 (n : ℕ) :
    DifferentiableOn ℂ (rawF1 n) {z : ℂ | (n : ℝ) < z.re} := by
  intro z₀ hz₀
  dsimp at hz₀
  set ε : ℝ := (z₀.re - (n : ℝ)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  set σ : ℝ := (n : ℝ) + ε
  have hσ : (n : ℝ) < σ := by dsimp [σ]; linarith
  obtain ⟨C, _, hC⟩ := besselY_small_bound n
  let bound (t : ℝ) : ℝ := C * (t ^ (σ - (n : ℝ) - 1) * (1 + |Real.log t|) * |Real.log t|)
  have hbound_int : IntegrableOn bound (Ioo 0 1) := by
    have hlog : ∀ t ∈ Ioo (0 : ℝ) 1, |Real.log t| ≤ (4 / ε) * t ^ (-(ε / 4)) := by
      intro t ⟨ht0, ht1⟩
      rw [abs_of_neg (Real.log_neg ht0 ht1)]
      have h1 := Real.add_one_le_exp (-(ε / 4) * Real.log t)
      rw [mul_comm, Real.exp_mul, Real.exp_log ht0] at h1
      have h2 := (le_div_iff₀ (show 0 < ε / 4 by linarith)).mpr
        (show (-Real.log t) * (ε / 4) ≤ t ^ (-(ε / 4)) by linarith)
      exact h2.trans_eq (by field_simp)
    have hdom := (integrableOn_rpow_log_Ioo (show 0 < 3 * ε / 4 by linarith)).const_mul
      (C * (4 / ε))
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    · exact (continuousOn_const.mul (((continuousOn_id.rpow_const
        fun x hx => Or.inl (ne_of_gt hx.1)).mul (continuousOn_const.add
          (Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1).abs)).mul
          (Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1).abs)).aestronglyMeasurable
        measurableSet_Ioo
    · have hsn : σ - (n : ℝ) - 1 = ε - 1 := by dsimp [σ]; ring
      have ht0 : 0 < t := ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [bound]; positivity)]
      dsimp [bound]; rw [hsn]
      calc C * (t ^ (ε - 1) * (1 + |Real.log t|) * |Real.log t|)
          ≤ C * (t ^ (ε - 1) * (1 + |Real.log t|) * ((4 / ε) * t ^ (-(ε / 4)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlog t ht) (by positivity))
              (by positivity)
        _ = C * (4 / ε) * (t ^ (3 * ε / 4 - 1) * (1 + |Real.log t|)) := by
            have : t ^ (ε - 1) * t ^ (-(ε / 4)) = t ^ (3 * ε / 4 - 1) := by
              rw [← Real.rpow_add ht.1]; congr 1; ring
            rw [← this]; ring
  have hd : HasDerivAt (rawF1 n)
      (∫ t in Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (z₀ - 1) * Complex.log (t : ℂ) * (OMA.S_mo_424317.besselY n t : ℂ)) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z (t : ℝ) => (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ))
      (F' := fun z (t : ℝ) =>
        (t : ℂ) ^ (z - 1) * Complex.log (t : ℂ) * (OMA.S_mo_424317.besselY n t : ℂ))
      (Metric.ball_mem_nhds z₀ hε) ?_ (integrableOn_mellin1 n hz₀) ?_ ?_ hbound_int ?_).2
    · filter_upwards with z
      have hc : ContinuousOn (fun t : ℝ =>
          (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ)) (Ioo 0 1) := fun t ht =>
        (Complex.continuousAt_ofReal_cpow_const t (z - 1)
          (Or.inr ht.1.ne')).continuousWithinAt.mul
          (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            ((continuousOn_besselY n).mono Ioo_subset_Ioi_self t ht))
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z₀ - 1) * Complex.log (t : ℂ) *
          (OMA.S_mo_424317.besselY n t : ℂ)) (Ioo 0 1) := fun t ht =>
        ((Complex.continuousAt_ofReal_cpow_const t (z₀ - 1)
          (Or.inr ht.1.ne')).continuousWithinAt.mul
          ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            ((Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1) t ht)).congr
            (fun x hx => (Complex.ofReal_log hx.1.le).symm) (Complex.ofReal_log ht.1.le).symm)).mul
          (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            ((continuousOn_besselY n).mono Ioo_subset_Ioi_self t ht))
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht z hz => ?_
      have hzre : σ ≤ z.re := by
        have : |z.re - z₀.re| < ε :=
          lt_of_le_of_lt (Complex.abs_re_le_norm (z - z₀))
            (by simpa only [Metric.mem_ball, dist_eq_norm] using hz)
        rw [abs_lt] at this; dsimp [σ, ε] at *; linarith
      rw [norm_mul, norm_mul, norm_cpow_of_pos ht.1, ← Complex.ofReal_log ht.1.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Complex.sub_re, Complex.one_re]
      have hpow : t ^ (z.re - 1) ≤ t ^ (σ - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)
      calc t ^ (z.re - 1) * |Real.log t| * |OMA.S_mo_424317.besselY n t|
          ≤ t ^ (σ - 1) * |Real.log t| *
              (C * (1 + |Real.log t|) * t ^ (-(n : ℤ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
              (hC t ⟨ht.1, ht.2.le⟩) (abs_nonneg _)
              (mul_nonneg (Real.rpow_nonneg ht.1.le _) (abs_nonneg _))
        _ = bound t := by
            dsimp [bound]; rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
            have : t ^ (σ - 1) * t ^ (-(n : ℝ)) = t ^ (σ - (n : ℝ) - 1) := by
              rw [← Real.rpow_add ht.1]; congr 1; ring
            rw [← this]; ring
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht z _ => ?_
      have h1 := ((hasDerivAt_id' z).sub_const (1 : ℂ)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr ht.1.ne'))
      simpa [one_mul] using h1.mul_const (OMA.S_mo_424317.besselY n t : ℂ)
  exact hd.differentiableAt.differentiableWithinAt

private lemma aestronglyMeasurable_mellin2 (n : ℕ) (z : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ => (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ))
      (volume.restrict (Ioi 1)) :=
  (ContinuousOn.mul
    (fun t (ht : 1 < t) => (Complex.continuousAt_ofReal_cpow_const t (z - 1)
      (Or.inr (lt_trans zero_lt_one ht).ne')).continuousWithinAt)
    (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_besselY n).mono (Ioi_subset_Ioi zero_le_one)))
    ).aestronglyMeasurable measurableSet_Ioi

private lemma aestronglyMeasurable_mellin2_deriv (n : ℕ) (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ =>
      (t : ℂ) ^ (z - 1) * Complex.log (t : ℂ) * (OMA.S_mo_424317.besselY n t : ℂ))
      (volume.restrict (Ioi 1)) := by
  have hlog : ContinuousOn (fun t : ℝ => Complex.log (t : ℂ)) (Ioi 1) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun _ hx => (lt_trans zero_lt_one hx).ne')).congr
      fun x (hx : 1 < x) => (Complex.ofReal_log (lt_trans zero_lt_one hx).le).symm
  have hpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z - 1)) (Ioi 1) := fun t (ht : 1 < t) =>
    (Complex.continuousAt_ofReal_cpow_const t (z - 1)
      (Or.inr (lt_trans zero_lt_one ht).ne')).continuousWithinAt
  have hY : ContinuousOn (fun t : ℝ => (OMA.S_mo_424317.besselY n t : ℂ)) (Ioi 1) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_besselY n).mono (Ioi_subset_Ioi zero_le_one))
  exact ((hpow.mul hlog).mul hY).aestronglyMeasurable measurableSet_Ioi

private lemma differentiableOn_rawF2 (n : ℕ) :
    DifferentiableOn ℂ (rawF2 n) {z : ℂ | z.re < 1 / 2} := by
  intro z₀ hz₀
  dsimp at hz₀
  set ε : ℝ := (1 / 2 - z₀.re) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  set σ : ℝ := 1 / 2 - ε
  obtain ⟨M, _, hM⟩ := besselY_large_bound n
  let bound (t : ℝ) : ℝ := M * (2 / ε) * t ^ (σ + ε / 2 - 3 / 2)
  have hbound_int : IntegrableOn bound (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by dsimp [σ]; linarith) zero_lt_one).const_mul _
  have hlog : ∀ t ∈ Ioi (1 : ℝ), |Real.log t| ≤ (2 / ε) * t ^ (ε / 2) := by
    intro t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [abs_of_pos (Real.log_pos ht)]
    have h1 := Real.add_one_le_exp ((ε / 2) * Real.log t)
    rw [mul_comm, Real.exp_mul, Real.exp_log ht0] at h1
    have h2 := (le_div_iff₀ (show 0 < ε / 2 by linarith)).mpr
      (show Real.log t * (ε / 2) ≤ t ^ (ε / 2) by linarith)
    exact h2.trans_eq (by field_simp)
  have hd : HasDerivAt (rawF2 n)
      (∫ t in Ioi (1 : ℝ),
        (t : ℂ) ^ (z₀ - 1) * Complex.log (t : ℂ) * (OMA.S_mo_424317.besselY n t : ℂ)) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z (t : ℝ) => (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ))
      (F' := fun z (t : ℝ) =>
        (t : ℂ) ^ (z - 1) * Complex.log (t : ℂ) * (OMA.S_mo_424317.besselY n t : ℂ))
      (Metric.ball_mem_nhds z₀ hε) ?_ (integrableOn_mellin2 n hz₀) ?_ ?_ hbound_int ?_).2
    · exact Eventually.of_forall (aestronglyMeasurable_mellin2 n)
    · exact aestronglyMeasurable_mellin2_deriv n z₀
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz => ?_
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hzre : z.re ≤ σ := by
        have : |z.re - z₀.re| < ε :=
          lt_of_le_of_lt (Complex.abs_re_le_norm (z - z₀))
            (by simpa only [Metric.mem_ball, dist_eq_norm] using hz)
        rw [abs_lt] at this; dsimp [σ, ε] at *; linarith
      rw [norm_mul, norm_mul, norm_cpow_of_pos ht0, ← Complex.ofReal_log ht0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Complex.sub_re, Complex.one_re]
      have hpow : t ^ (z.re - 1) ≤ t ^ (σ - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      calc t ^ (z.re - 1) * |Real.log t| * |OMA.S_mo_424317.besselY n t|
          ≤ t ^ (σ - 1) * ((2 / ε) * t ^ (ε / 2)) * (M * t ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul (mul_le_mul hpow (hlog t ht) (abs_nonneg _) (by positivity))
              (hM t ht.le).1 (abs_nonneg _) (by positivity)
        _ = bound t := by
            dsimp [bound]
            have : t ^ (σ - 1) * t ^ (ε / 2) * t ^ (-(1 / 2 : ℝ)) =
                t ^ (σ + ε / 2 - 3 / 2) := by
              rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
            rw [← this]; ring
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z _ => ?_
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have h1 := ((hasDerivAt_id' z).sub_const (1 : ℂ)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr ht0.ne'))
      simpa [one_mul] using h1.mul_const (OMA.S_mo_424317.besselY n t : ℂ)
  exact hd.differentiableAt.differentiableWithinAt

private noncomputable def ibpPrim (n : ℕ) (w : ℂ) (t : ℝ) : ℂ :=
  -(t : ℂ) ^ (w - 1) * (besselYd n t : ℂ) +
    (w - 2) * (t : ℂ) ^ (w - 2) * (OMA.S_mo_424317.besselY n t : ℂ)

private lemma interval_mellin_ibp (n : ℕ) (w : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ibpPrim n w b - ibpPrim n w a =
      (∫ t in Ioc a b, (t : ℂ) ^ (w - 1) * (OMA.S_mo_424317.besselY n t : ℂ)) -
      ((n : ℂ) ^ 2 - (w - 2) ^ 2) *
        ∫ t in Ioc a b, (t : ℂ) ^ (w - 3) * (OMA.S_mo_424317.besselY n t : ℂ) := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (ibpPrim n w)
      ((t : ℂ) ^ (w - 1) * (OMA.S_mo_424317.besselY n t : ℂ) -
        ((n : ℂ) ^ 2 - (w - 2) ^ 2) *
          ((t : ℂ) ^ (w - 3) * (OMA.S_mo_424317.besselY n t : ℂ))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hp1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (w - 1)) ((w - 1) * (t : ℂ) ^ (w - 2)) t := by
      simpa only [show w - 1 - 1 = w - 2 by ring] using hasDerivAt_ofReal_cpow_pos ht0 (w - 1)
    have hp2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (w - 2)) ((w - 2) * (t : ℂ) ^ (w - 3)) t := by
      simpa only [show w - 2 - 1 = w - 3 by ring] using hasDerivAt_ofReal_cpow_pos ht0 (w - 2)
    have hY : HasDerivAt (fun x : ℝ => (OMA.S_mo_424317.besselY n x : ℂ)) (besselYd n t : ℂ) t :=
      (hasDerivAt_besselY n ht0).ofReal_comp
    have hYd : HasDerivAt (fun x : ℝ => (besselYd n x : ℂ))
        ((-(besselYd n t) / t +
          ((n : ℝ) ^ 2 / t ^ 2 - 1) * OMA.S_mo_424317.besselY n t : ℝ) : ℂ) t :=
      (hasDerivAt_besselYd n ht0).ofReal_comp
    have hcomb := ((hp1.neg.mul hYd).add ((hp2.const_mul (w - 2)).mul hY))
    refine hcomb.congr_deriv ?_
    have hc1 : (t : ℂ) ^ (w - 1) = (t : ℂ) ^ (w - 3) * (t : ℂ) ^ 2 := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ htC]; congr 1; push_cast; ring
    have hc2 : (t : ℂ) ^ (w - 2) = (t : ℂ) ^ (w - 3) * (t : ℂ) := by
      rw [← cpow_add_one_ne htC]; congr 1; ring
    simp only [Pi.neg_apply, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_one]
    rw [hc1, hc2]; field_simp [htC]; ring
  have hcont : ∀ c : ℂ, ContinuousOn
      (fun t : ℝ => (t : ℂ) ^ c * (OMA.S_mo_424317.besselY n t : ℂ)) (Icc a b) := fun c t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    exact (Complex.continuousAt_ofReal_cpow_const t c
      (Or.inr ht0.ne')).continuousWithinAt.mul
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        ((continuousOn_besselY n).mono (fun x hx => lt_of_lt_of_le ha hx.1) t ht))
  have hi1 : IntervalIntegrable
      (fun t : ℝ => (t : ℂ) ^ (w - 1) * (OMA.S_mo_424317.besselY n t : ℂ)) volume a b :=
    (hcont (w - 1)).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable
      (fun t : ℝ => (t : ℂ) ^ (w - 3) * (OMA.S_mo_424317.besselY n t : ℂ)) volume a b :=
    (hcont (w - 3)).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.sub (hi2.const_mul _))
  rw [intervalIntegral.integral_sub hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab] at hftc
  exact hftc.symm

private noncomputable def stepF1 (n : ℕ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (G (z + 2) + (besselYd n 1 : ℂ) - z * (OMA.S_mo_424317.besselY n 1 : ℂ)) /
    ((n : ℂ) ^ 2 - z ^ 2)

private noncomputable def stepF2 (n : ℕ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (besselYd n 1 : ℂ) - (z - 2) * (OMA.S_mo_424317.besselY n 1 : ℂ) +
    ((n : ℂ) ^ 2 - (z - 2) ^ 2) * G (z - 2)

private lemma rawF1_shift (n : ℕ) {z : ℂ} (hz : (n : ℝ) < z.re) :
    ((n : ℂ) ^ 2 - z ^ 2) * rawF1 n z =
      rawF1 n (z + 2) + (besselYd n 1 : ℂ) - z * (OMA.S_mo_424317.besselY n 1 : ℂ) := by
  have hz2 : (n : ℝ) < (z + 2).re := by simp; linarith
  have hlim1 : Tendsto (fun a : ℝ =>
      ∫ t in Ioc a 1, (t : ℂ) ^ (z + 2 - 1) * (OMA.S_mo_424317.besselY n t : ℂ))
      (𝓝[>] 0) (𝓝 (rawF1 n (z + 2))) := by
    exact tendsto_setIntegral_Ioc_Ioo (integrableOn_mellin1 n hz2)
  have hlim2 : Tendsto (fun a : ℝ =>
      ∫ t in Ioc a 1, (t : ℂ) ^ (z + 2 - 3) * (OMA.S_mo_424317.besselY n t : ℂ))
      (𝓝[>] 0) (𝓝 (rawF1 n z)) := by
    have hrew : z + 2 - 3 = z - 1 := by ring
    rw [hrew]
    exact tendsto_setIntegral_Ioc_Ioo (integrableOn_mellin1 n hz)
  have hprim0 : Tendsto (ibpPrim n (z + 2)) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C₁, _, hC₁⟩ := besselY_small_bound n
    obtain ⟨C₂, _, hC₂⟩ := besselYd_small_bound n
    set δ : ℝ := z.re - (n : ℝ)
    have hδ : 0 < δ := sub_pos.mpr hz
    have hrpow0 : Tendsto (fun a : ℝ => (C₂ + ‖z‖ * C₁) * (1 + 2 / δ) * a ^ (δ / 2))
        (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_rpow_nhds_zero_of_pos (show 0 < δ / 2 by linarith)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this.const_mul ((C₂ + ‖z‖ * C₁) * (1 + 2 / δ))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (eventually_mem_nhdsWithin.mono fun _ _ => norm_nonneg _) ?_ hrpow0)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    have hlog : 1 + |Real.log a| ≤ (1 + 2 / δ) * a ^ (-(δ / 2)) := by
      rw [abs_of_neg (Real.log_neg ha.1 ha.2)]
      have h1 := Real.add_one_le_exp (-(δ / 2) * Real.log a)
      rw [mul_comm, Real.exp_mul, Real.exp_log ha.1] at h1
      have h2 : -Real.log a ≤ (2 / δ) * a ^ (-(δ / 2)) := by
        have := (le_div_iff₀ (show 0 < δ / 2 by linarith)).mpr
          (show (-Real.log a) * (δ / 2) ≤ a ^ (-(δ / 2)) by linarith)
        exact this.trans_eq (by field_simp)
      have h3 : (1 : ℝ) ≤ a ^ (-(δ / 2)) := by
        rw [Real.rpow_neg ha.1.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos ha.1 _)).mpr
          (Real.rpow_le_one ha.1.le ha.2.le (by linarith))
      linarith
    unfold ibpPrim
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, norm_cpow_of_pos ha.1, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, norm_mul, norm_cpow_of_pos ha.1, Complex.norm_real, Real.norm_eq_abs]
    have hr1 : (z + 2 - 1).re = z.re + 1 := by simp; ring
    have hr2 : (z + 2 - 2).re = z.re := by simp
    have hsz : z + 2 - 2 = z := by ring
    rw [hr1, hr2, hsz]
    have hb1 : a ^ (z.re + 1) * |besselYd n a| ≤ C₂ * (1 + 2 / δ) * a ^ (δ / 2) := by
      calc a ^ (z.re + 1) * |besselYd n a|
          ≤ a ^ (z.re + 1) * (C₂ * (1 + |Real.log a|) * a ^ (-((n + 1 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_left (hC₂ a ⟨ha.1, ha.2.le⟩) (Real.rpow_nonneg ha.1.le _)
        _ = C₂ * ((1 + |Real.log a|) * a ^ δ) := by
            rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, Nat.cast_succ]
            have : a ^ (z.re + 1) * a ^ (-((n : ℝ) + 1)) = a ^ δ := by
              rw [← Real.rpow_add ha.1]; congr 1; dsimp [δ]; ring
            rw [← this]; ring
        _ ≤ C₂ * ((1 + 2 / δ) * a ^ (-(δ / 2)) * a ^ δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg ha.1.le _))
              (by positivity)
        _ = C₂ * (1 + 2 / δ) * a ^ (δ / 2) := by
            have : a ^ (-(δ / 2)) * a ^ δ = a ^ (δ / 2) := by
              rw [← Real.rpow_add ha.1]; congr 1; ring
            rw [mul_assoc (1 + 2 / δ), this]; ring
    have hb2 : ‖z‖ * a ^ z.re * |OMA.S_mo_424317.besselY n a| ≤
        ‖z‖ * C₁ * (1 + 2 / δ) * a ^ (δ / 2) := by
      calc ‖z‖ * a ^ z.re * |OMA.S_mo_424317.besselY n a|
          ≤ ‖z‖ * a ^ z.re * (C₁ * (1 + |Real.log a|) * a ^ (-(n : ℤ))) :=
            mul_le_mul_of_nonneg_left (hC₁ a ⟨ha.1, ha.2.le⟩)
              (mul_nonneg (norm_nonneg z) (Real.rpow_nonneg ha.1.le _))
        _ = ‖z‖ * C₁ * ((1 + |Real.log a|) * a ^ δ) := by
            rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
            have : a ^ z.re * a ^ (-(n : ℝ)) = a ^ δ := by
              rw [← Real.rpow_add ha.1]; congr 1
            rw [← this]; ring
        _ ≤ ‖z‖ * C₁ * ((1 + 2 / δ) * a ^ (-(δ / 2)) * a ^ δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg ha.1.le _))
              (by positivity)
        _ = ‖z‖ * C₁ * (1 + 2 / δ) * a ^ (δ / 2) := by
            have : a ^ (-(δ / 2)) * a ^ δ = a ^ (δ / 2) := by
              rw [← Real.rpow_add ha.1]; congr 1; ring
            rw [mul_assoc (1 + 2 / δ), this]; ring
    linarith
  have hlhs : Tendsto (fun a : ℝ => ibpPrim n (z + 2) 1 - ibpPrim n (z + 2) a) (𝓝[>] 0)
      (𝓝 (ibpPrim n (z + 2) 1 - 0)) := tendsto_const_nhds.sub hprim0
  have hrhs : Tendsto (fun a : ℝ =>
      (∫ t in Ioc a 1, (t : ℂ) ^ (z + 2 - 1) * (OMA.S_mo_424317.besselY n t : ℂ)) -
        ((n : ℂ) ^ 2 - (z + 2 - 2) ^ 2) *
          ∫ t in Ioc a 1, (t : ℂ) ^ (z + 2 - 3) * (OMA.S_mo_424317.besselY n t : ℂ))
      (𝓝[>] 0) (𝓝 (rawF1 n (z + 2) - ((n : ℂ) ^ 2 - (z + 2 - 2) ^ 2) * rawF1 n z)) :=
    hlim1.sub (hlim2.const_mul _)
  have hEq := tendsto_nhds_unique (hlhs.congr' (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    exact interval_mellin_ibp n (z + 2) ha.1 ha.2.le)) hrhs
  have hp1 : ibpPrim n (z + 2) 1 =
      -(besselYd n 1 : ℂ) + z * (OMA.S_mo_424317.besselY n 1 : ℂ) := by
    unfold ibpPrim; simp
  rw [hp1, sub_zero, show z + 2 - 2 = z by ring] at hEq
  linear_combination hEq

private lemma tendsto_mellin2_improper (n : ℕ) {z : ℂ} (hz : z.re < 3 / 2) :
    Tendsto (fun R : ℝ =>
        ∫ t in Ioc (1 : ℝ) R, (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ))
      atTop (𝓝 (stepF2 n (rawF2 n) z)) := by
  have hz2 : (z - 2).re < 1 / 2 := by simp; linarith
  have hlim2 : Tendsto (fun R : ℝ =>
      ∫ t in Ioc (1 : ℝ) R, (t : ℂ) ^ (z - 3) * (OMA.S_mo_424317.besselY n t : ℂ))
      atTop (𝓝 (rawF2 n (z - 2))) := by
    have hrew : z - 3 = z - 2 - 1 := by ring
    rw [hrew]
    have ht := intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_mellin2 n hz2) tendsto_id
    refine ht.congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
    exact intervalIntegral.integral_of_le hR
  have hprimR : Tendsto (ibpPrim n z) atTop (𝓝 0) := by
    obtain ⟨M, _, hM⟩ := besselY_large_bound n
    have hr1 : Tendsto (fun R : ℝ => M * (1 + ‖z - 2‖) * R ^ (z.re - 3 / 2)) atTop (𝓝 0) := by
      have hr0 : Tendsto (fun R : ℝ => R ^ (-(3 / 2 - z.re))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < 3 / 2 - z.re)
      simpa only [neg_sub, mul_zero] using hr0.const_mul (M * (1 + ‖z - 2‖))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hr1)
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    unfold ibpPrim
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, norm_cpow_of_pos hR0, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, norm_mul, norm_cpow_of_pos hR0, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.one_re, Complex.sub_re, Complex.re_ofNat]
    have h1 : R ^ (z.re - 1) * |besselYd n R| ≤ M * R ^ (z.re - 3 / 2) := by
      calc R ^ (z.re - 1) * |besselYd n R|
          ≤ R ^ (z.re - 1) * (M * R ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hM R hR).2 (Real.rpow_nonneg hR0.le _)
        _ = M * R ^ (z.re - 3 / 2) := by
            rw [mul_left_comm, ← Real.rpow_add hR0]; congr 2; ring
    have h2 : ‖z - 2‖ * R ^ (z.re - 2) * |OMA.S_mo_424317.besselY n R| ≤
        ‖z - 2‖ * M * R ^ (z.re - 3 / 2) := by
      have hp : R ^ (z.re - 2) ≤ R ^ (z.re - 1) :=
        Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      calc ‖z - 2‖ * R ^ (z.re - 2) * |OMA.S_mo_424317.besselY n R|
          ≤ ‖z - 2‖ * R ^ (z.re - 1) * (M * R ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (hM R hR).1
              (abs_nonneg _) (by positivity)
        _ = ‖z - 2‖ * M * R ^ (z.re - 3 / 2) := by
            have : R ^ (z.re - 1) * R ^ (-(1 / 2 : ℝ)) = R ^ (z.re - 3 / 2) := by
              rw [← Real.rpow_add hR0]; congr 1; ring
            rw [← this]; ring
    linarith
  have hp1 : -ibpPrim n z 1 =
      (besselYd n 1 : ℂ) - (z - 2) * (OMA.S_mo_424317.besselY n 1 : ℂ) := by
    unfold ibpPrim; simp; ring
  have hcomb := (hprimR.sub (tendsto_const_nhds (x := ibpPrim n z 1))).add
    (hlim2.const_mul ((n : ℂ) ^ 2 - (z - 2) ^ 2))
  rw [zero_sub, hp1] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
  have hibp := interval_mellin_ibp n z zero_lt_one hR
  linear_combination hibp

private lemma rawF2_shift (n : ℕ) {z : ℂ} (hz : z.re < 1 / 2) :
    rawF2 n z = stepF2 n (rawF2 n) z := by
  have h1 := tendsto_mellin2_improper n (by linarith : z.re < 3 / 2)
  have h2 : Tendsto (fun R : ℝ =>
      ∫ t in Ioc (1 : ℝ) R, (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ))
      atTop (𝓝 (rawF2 n z)) := by
    refine (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_mellin2 n hz) tendsto_id).congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
    exact intervalIntegral.integral_of_le hR
  exact tendsto_nhds_unique h2 h1

private noncomputable def iterF1 (n : ℕ) : ℕ → ℂ → ℂ
  | 0 => rawF1 n
  | m + 1 => stepF1 n (iterF1 n m)

private noncomputable def iterF2 (n : ℕ) : ℕ → ℂ → ℂ
  | 0 => rawF2 n
  | m + 1 => stepF2 n (iterF2 n m)

private lemma sq_sub_ne_zero_of_not_pole {n : ℕ} {z : ℂ}
    (hz : z ∉ OMA.S_mo_424317.besselYMellinPoles n) : (n : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
  intro h0
  apply hz
  have hfac : ((n : ℂ) - z) * ((n : ℂ) + z) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact ⟨0, by simp; linear_combination -h1⟩
  · exact ⟨n, by linear_combination h2⟩

private lemma add_two_not_pole {n : ℕ} {z : ℂ}
    (hz : z ∉ OMA.S_mo_424317.besselYMellinPoles n) :
    z + 2 ∉ OMA.S_mo_424317.besselYMellinPoles n := by
  rintro ⟨k, hk⟩
  exact hz ⟨k + 1, by push_cast; linear_combination hk⟩

private lemma iterF1_step_eq (n m : ℕ) {z : ℂ}
    (hz : z ∉ OMA.S_mo_424317.besselYMellinPoles n) (hre : (n : ℝ) - 2 * (m : ℝ) < z.re) :
    iterF1 n (m + 1) z = iterF1 n m z := by
  induction m generalizing z with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hre
    dsimp [iterF1, stepF1]
    rw [div_eq_iff (sq_sub_ne_zero_of_not_pole hz), mul_comm (rawF1 n z)]
    exact (rawF1_shift n hre).symm
  | succ m ih =>
    change stepF1 n (iterF1 n (m + 1)) z = stepF1 n (iterF1 n m) z
    dsimp only [stepF1]
    rw [ih (add_two_not_pole hz)
      (by simp only [Complex.add_re, Complex.re_ofNat]; push_cast at hre; linarith)]

private lemma iterF1_eq_of_le (n : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {z : ℂ}
    (hz : z ∉ OMA.S_mo_424317.besselYMellinPoles n) (hre : (n : ℝ) - 2 * (m₁ : ℝ) < z.re) :
    iterF1 n m₂ z = iterF1 n m₁ z := by
  induction hle with
  | refl => rfl
  | @step k hmk ih =>
    have hk : (m₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
    rw [iterF1_step_eq n k hz (by linarith), ih]

private lemma differentiableOn_iterF1 (n m : ℕ) :
    DifferentiableOn ℂ (iterF1 n m)
      ({z : ℂ | (n : ℝ) - 2 * (m : ℝ) < z.re} ∩ (OMA.S_mo_424317.besselYMellinPoles n)ᶜ) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, sub_zero, iterF1]
    exact (differentiableOn_rawF1 n).mono inter_subset_left
  | succ m ih =>
    intro z ⟨hre, hz⟩
    dsimp [iterF1, stepF1]
    have hshift : DifferentiableWithinAt ℂ (fun w => iterF1 n m (w + 2))
        ({w : ℂ | (n : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) < w.re} ∩
          (OMA.S_mo_424317.besselYMellinPoles n)ᶜ) z := by
      refine (ih (z + 2) ⟨by
        change (n : ℝ) - 2 * (m : ℝ) < (z + 2).re
        change (n : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) < z.re at hre
        simp only [Complex.add_re, Complex.re_ofNat]; push_cast at hre; linarith,
        add_two_not_pole hz⟩).comp z
        ((differentiableAt_id.add (differentiableAt_const 2)).differentiableWithinAt) ?_
      intro w ⟨hw1, hw2⟩
      refine ⟨?_, add_two_not_pole hw2⟩
      change (n : ℝ) - 2 * (m : ℝ) < (w + 2).re
      change (n : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) < w.re at hw1
      simp only [Complex.add_re, Complex.re_ofNat]; push_cast at hw1; linarith
    have hid : DifferentiableWithinAt ℂ (fun w : ℂ => w)
        ({w : ℂ | (n : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) < w.re} ∩
          (OMA.S_mo_424317.besselYMellinPoles n)ᶜ) z := differentiableWithinAt_id
    have hnum := (hshift.add (differentiableWithinAt_const (besselYd n 1 : ℂ))).sub
      (hid.mul (differentiableWithinAt_const (OMA.S_mo_424317.besselY n 1 : ℂ)))
    have hden := (differentiableWithinAt_const ((n : ℂ) ^ 2)).sub (hid.pow 2)
    exact hnum.div hden (sq_sub_ne_zero_of_not_pole hz)

private lemma isClosed_poles (n : ℕ) : IsClosed (OMA.S_mo_424317.besselYMellinPoles n) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  by_cases him : z.im = 0
  · let S : Finset ℕ := Finset.range (⌊((n : ℝ) - z.re) / 2⌋₊ + 2)
    have hpos : ∀ k : ℕ, 0 < ‖z - ((n : ℂ) - 2 * (k : ℂ))‖ := fun k =>
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hz ⟨k, h⟩)
    let vals : Finset ℝ := insert (1 : ℝ) (S.image fun k : ℕ => ‖z - ((n : ℂ) - 2 * (k : ℂ))‖)
    obtain ⟨ε, hεm, hεmin⟩ := vals.exists_min_image id (Finset.insert_nonempty _ _)
    have hε0 : 0 < ε := by
      rcases Finset.mem_insert.mp hεm with rfl | h
      · exact zero_lt_one
      · rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; exact hpos k
    refine ⟨ε, hε0, fun w hw ⟨k, hk⟩ => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    by_cases hkS : k ∈ S
    · have hle : ε ≤ ‖z - ((n : ℂ) - 2 * (k : ℂ))‖ :=
        hεmin _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkS))
      have : ‖z - ((n : ℂ) - 2 * (k : ℂ))‖ = ‖w - z‖ := by rw [← hk, norm_sub_rev]
      linarith
    · have hge : ⌊((n : ℝ) - z.re) / 2⌋₊ + 2 ≤ k := by
        simpa [S, Finset.mem_range] using hkS
      have h1 : ((n : ℝ) - z.re) / 2 < (k : ℝ) - 1 := by
        have := Nat.lt_floor_add_one (((n : ℝ) - z.re) / 2)
        have hge' : (⌊((n : ℝ) - z.re) / 2⌋₊ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hge
        linarith
      have hε1 : ε ≤ 1 := hεmin 1 (Finset.mem_insert_self _ _)
      have hre : 2 < z.re - w.re := by
        have : w.re = (n : ℝ) - 2 * (k : ℝ) := by change _ = _ at hk; rw [hk]; simp
        linarith
      have : z.re - w.re ≤ ‖w - z‖ := by
        rw [norm_sub_rev]; exact (le_abs_self _).trans (Complex.abs_re_le_norm (z - w))
      linarith
  · refine ⟨|z.im|, abs_pos.mpr him, fun w hw ⟨k, hk⟩ => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hwim : w.im = 0 := by change _ = _ at hk; rw [hk]; simp
    have : |z.im| ≤ ‖w - z‖ := by
      have := Complex.abs_im_le_norm (w - z)
      simpa [hwim] using this
    linarith

private noncomputable def contF1 (n : ℕ) (z : ℂ) : ℂ :=
  iterF1 n (⌊((n : ℝ) + 1 - z.re) / 2⌋₊ + 1) z

private lemma contF1_eq_iter (n m : ℕ) {z : ℂ}
    (hz : z ∉ OMA.S_mo_424317.besselYMellinPoles n) (hre : (n : ℝ) - 2 * (m : ℝ) < z.re) :
    contF1 n z = iterF1 n m z := by
  unfold contF1
  set k := ⌊((n : ℝ) + 1 - z.re) / 2⌋₊ + 1
  rcases le_total m k with hmk | hkm
  · exact iterF1_eq_of_le n hmk hz hre
  · have hkr : (n : ℝ) - 2 * (k : ℝ) < z.re := by
      have := Nat.lt_floor_add_one (((n : ℝ) + 1 - z.re) / 2)
      have hk' : (k : ℝ) = (⌊((n : ℝ) + 1 - z.re) / 2⌋₊ : ℝ) + 1 := by dsimp [k]; push_cast; ring
      linarith
    exact (iterF1_eq_of_le n hkm hz hkr).symm

private lemma contF1_eq_raw (n : ℕ) {z : ℂ} (hre : (n : ℝ) < z.re) :
    contF1 n z = rawF1 n z := by
  have hz : z ∉ OMA.S_mo_424317.besselYMellinPoles n := by
    rintro ⟨k, hk⟩
    have : z.re = (n : ℝ) - 2 * (k : ℝ) := by change _ = _ at hk; rw [hk]; simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  simpa [iterF1] using contF1_eq_iter n 0 hz (by simpa using hre)

private lemma differentiableOn_contF1 (n : ℕ) :
    DifferentiableOn ℂ (contF1 n) (OMA.S_mo_424317.besselYMellinPoles n)ᶜ := by
  intro z hz
  obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) - z.re) / 2)
  have hre : (n : ℝ) - 2 * (m : ℝ) < z.re := by linarith
  let U : Set ℂ :=
    {w : ℂ | (n : ℝ) - 2 * (m : ℝ) < w.re} ∩ (OMA.S_mo_424317.besselYMellinPoles n)ᶜ
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isClosed_poles n).isOpen_compl
  have hd : DifferentiableAt ℂ (iterF1 n m) z :=
    (differentiableOn_iterF1 n m).differentiableAt (hUo.mem_nhds ⟨hre, hz⟩)
  have heq : contF1 n =ᶠ[𝓝 z] iterF1 n m := by
    filter_upwards [hUo.mem_nhds ⟨hre, hz⟩] with w hw
    exact contF1_eq_iter n m hw.2 hw.1
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private lemma analyticAt_contF1 (n : ℕ) {z : ℂ}
    (hz : z ∉ OMA.S_mo_424317.besselYMellinPoles n) : AnalyticAt ℂ (contF1 n) z :=
  (differentiableOn_contF1 n).analyticAt ((isClosed_poles n).isOpen_compl.mem_nhds hz)

private lemma meromorphicAt_contF1 (n : ℕ) (z : ℂ) : MeromorphicAt (contF1 n) z := by
  have hstep : ∀ m : ℕ, ∀ w : ℂ, (n : ℝ) - 2 * (m : ℝ) < w.re → MeromorphicAt (contF1 n) w := by
    intro m
    induction m with
    | zero =>
      intro w hw
      simp only [Nat.cast_zero, mul_zero, sub_zero] at hw
      have hnp : w ∉ OMA.S_mo_424317.besselYMellinPoles n := by
        rintro ⟨k, hk⟩
        have : w.re = (n : ℝ) - 2 * (k : ℝ) := by change _ = _ at hk; rw [hk]; simp
        linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (analyticAt_contF1 n hnp).meromorphicAt
    | succ m ih =>
      intro w hw
      by_cases hnp : w ∉ OMA.S_mo_424317.besselYMellinPoles n
      · exact (analyticAt_contF1 n hnp).meromorphicAt
      · have hw2 : (n : ℝ) - 2 * (m : ℝ) < (w + 2).re := by
          simp; push_cast at hw; linarith
        have hm_shift : MeromorphicAt (fun u => contF1 n (u + 2)) w :=
          (meromorphicAt_comp_add_const_iff_meromorphicAt (c := (2 : ℂ))).mpr (ih (w + 2) hw2)
        have hnum : MeromorphicAt (fun u =>
            contF1 n (u + 2) + (besselYd n 1 : ℂ) -
              u * (OMA.S_mo_424317.besselY n 1 : ℂ)) w :=
          (hm_shift.add (analyticAt_const.meromorphicAt)).sub
            ((analyticAt_id.mul analyticAt_const).meromorphicAt)
        have hden : MeromorphicAt (fun u => (n : ℂ) ^ 2 - u ^ 2) w :=
          (analyticAt_const.sub (analyticAt_id.pow 2)).meromorphicAt
        have hquot : MeromorphicAt (stepF1 n (contF1 n)) w := hnum.div hden
        refine hquot.congr ?_
        have hopen : IsOpen ({u : ℂ | (n : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) < u.re}) :=
          isOpen_lt continuous_const Complex.continuous_re
        have hpunct : ∀ᶠ u : ℂ in 𝓝[≠] w, u ∉ OMA.S_mo_424317.besselYMellinPoles n := by
          have : ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℂ, 0 < ‖u - w‖ → ‖u - w‖ < ε →
              u ∉ OMA.S_mo_424317.besselYMellinPoles n := by
            push Not at hnp
            rcases hnp with ⟨k₀, rfl⟩
            refine ⟨1, zero_lt_one, fun u hu1 hu2 ⟨k, hk⟩ => ?_⟩
            rw [hk] at hu1 hu2
            have heq : ((n : ℂ) - 2 * (k : ℂ)) - ((n : ℂ) - 2 * (k₀ : ℂ)) =
                (2 : ℂ) * (((k₀ : ℤ) - (k : ℤ) : ℤ) : ℂ) := by push_cast; ring
            rw [heq, norm_mul, Complex.norm_ofNat, Complex.norm_intCast] at hu1 hu2
            have hne : (k₀ : ℤ) - (k : ℤ) ≠ 0 := fun h => by simp [h] at hu1
            have hge : (1 : ℝ) ≤ |(((k₀ : ℤ) - (k : ℤ) : ℤ) : ℝ)| := by
              exact_mod_cast Int.one_le_abs hne
            linarith
          obtain ⟨ε, hε, hball⟩ := this
          rw [eventually_nhdsWithin_iff]
          filter_upwards [Metric.ball_mem_nhds w hε] with u hu hne
          exact hball u (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
            (by simpa only [Metric.mem_ball, dist_eq_norm] using hu)
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hw), hpunct] with u hu1 hu2
        have h1 := contF1_eq_iter n (m + 1) hu2 hu1
        have h2 := contF1_eq_iter n m (add_two_not_pole hu2)
          (by simp; push_cast at hu1; linarith)
        rw [h1]; dsimp [iterF1, stepF1]; rw [h2]
  obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) - z.re) / 2)
  exact hstep m z (by linarith)

private lemma iterF2_step_eq (n m : ℕ) {z : ℂ} (hre : z.re < 1 / 2 + 2 * (m : ℝ)) :
    iterF2 n (m + 1) z = iterF2 n m z := by
  induction m generalizing z with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero] at hre
    exact (rawF2_shift n hre).symm
  | succ m ih =>
    change stepF2 n (iterF2 n (m + 1)) z = stepF2 n (iterF2 n m) z
    dsimp only [stepF2]
    rw [ih (by simp only [Complex.sub_re, Complex.re_ofNat]; push_cast at hre; linarith)]

private lemma iterF2_eq_of_le (n : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {z : ℂ}
    (hre : z.re < 1 / 2 + 2 * (m₁ : ℝ)) :
    iterF2 n m₂ z = iterF2 n m₁ z := by
  induction hle with
  | refl => rfl
  | @step k hmk ih =>
    have hk : (m₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
    rw [iterF2_step_eq n k (by linarith), ih]

private lemma differentiableOn_iterF2 (n m : ℕ) :
    DifferentiableOn ℂ (iterF2 n m) {z : ℂ | z.re < 1 / 2 + 2 * (m : ℝ)} := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, iterF2]
    exact differentiableOn_rawF2 n
  | succ m ih =>
    intro z hre
    dsimp [iterF2, stepF2]
    have hshift : DifferentiableWithinAt ℂ (fun w => iterF2 n m (w - 2))
        {w : ℂ | w.re < 1 / 2 + 2 * ((m + 1 : ℕ) : ℝ)} z :=
      (ih (z - 2) (by dsimp at hre ⊢; simp; push_cast at hre; linarith)).comp z
        ((differentiableAt_id.sub (differentiableAt_const 2)).differentiableWithinAt)
        (fun w hw => by dsimp at hw ⊢; simp; push_cast at hw; linarith)
    exact ((differentiableWithinAt_const _).sub
      ((differentiableWithinAt_id.sub (differentiableWithinAt_const 2)).mul
        (differentiableWithinAt_const _))).add
      (((differentiableWithinAt_const _).sub
        ((differentiableWithinAt_id.sub (differentiableWithinAt_const 2)).pow 2)).mul hshift)

private noncomputable def contF2 (n : ℕ) (z : ℂ) : ℂ :=
  iterF2 n (⌊(z.re + 1) / 2⌋₊ + 1) z

private lemma contF2_eq_iter (n m : ℕ) {z : ℂ} (hre : z.re < 1 / 2 + 2 * (m : ℝ)) :
    contF2 n z = iterF2 n m z := by
  unfold contF2
  set k := ⌊(z.re + 1) / 2⌋₊ + 1
  rcases le_total m k with hmk | hkm
  · exact iterF2_eq_of_le n hmk hre
  · have hkr : z.re < 1 / 2 + 2 * (k : ℝ) := by
      have := Nat.lt_floor_add_one ((z.re + 1) / 2)
      have hk' : (k : ℝ) = (⌊(z.re + 1) / 2⌋₊ : ℝ) + 1 := by dsimp [k]; push_cast; ring
      linarith
    exact (iterF2_eq_of_le n hkm hkr).symm

private lemma contF2_eq_raw (n : ℕ) {z : ℂ} (hre : z.re < 1 / 2) :
    contF2 n z = rawF2 n z := by
  simpa [iterF2] using contF2_eq_iter n 0 (by simpa using hre)

private lemma differentiable_contF2 (n : ℕ) : Differentiable ℂ (contF2 n) := by
  intro z
  obtain ⟨m, hm⟩ := exists_nat_gt (z.re / 2)
  have hre : z.re < 1 / 2 + 2 * (m : ℝ) := by linarith
  have hUo : IsOpen {w : ℂ | w.re < 1 / 2 + 2 * (m : ℝ)} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hd := (differentiableOn_iterF2 n m).differentiableAt (hUo.mem_nhds hre)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hUo.mem_nhds hre] with w hw
  exact contF2_eq_iter n m hw

private lemma tendsto_contF2 (n : ℕ) {z : ℂ} (hz : z.re < 3 / 2) :
    Tendsto (fun R : ℝ =>
        ∫ t in Ioc (1 : ℝ) R, (t : ℂ) ^ (z - 1) * (OMA.S_mo_424317.besselY n t : ℂ))
      atTop (𝓝 (contF2 n z)) := by
  have heq : contF2 n z = stepF2 n (rawF2 n) z :=
    contF2_eq_iter n 1 (by norm_num; linarith)
  rw [heq]; exact tendsto_mellin2_improper n hz

/-! ### Section 3: Base case `n = 0` via Laplace transform, Beta integral, and reflection -/

private lemma integral_one_sub_pow_mul_log (k : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ k * Real.log x =
      -hR (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  let P (x : ℝ) : ℝ := ((1 - (1 - x) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) * Real.log x
  let Q (x : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), (1 - x) ^ j
  have hgeom : ∀ x : ℝ, 1 - (1 - x) ^ (k + 1) = x * Q x := fun x => by
    dsimp [Q]
    have := geom_sum_mul (1 - x) (k + 1)
    linarith
  have hd : ∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 →
      P 1 - P a = (∫ x in Ioc a 1, (1 - x) ^ k * Real.log x) +
        (1 / ((k + 1 : ℕ) : ℝ)) * ∫ x in Ioc a 1, Q x := by
    intro a ha
    have hder : ∀ x ∈ Set.uIcc a 1, HasDerivAt P
        ((1 - x) ^ k * Real.log x + (1 / ((k + 1 : ℕ) : ℝ)) * Q x) x := by
      intro x hx
      rw [Set.uIcc_of_le ha.2.le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le ha.1 hx.1
      have h1 : HasDerivAt (fun y : ℝ => (1 - (1 - y) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ))
          ((1 - x) ^ k) x := by
        have hp := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).pow (k + 1)).const_sub 1
        refine (hp.div_const ((k + 1 : ℕ) : ℝ)).congr_deriv ?_
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Pi.sub_apply, Nat.add_sub_cancel]; push_cast at hk1 ⊢; field_simp; ring
      refine (h1.mul (Real.hasDerivAt_log hx0.ne')).congr_deriv ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hxne : x ≠ 0 := hx0.ne'
      rw [hgeom x]; field_simp
    have hi1 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ k * Real.log x) volume a 1 :=
      (((continuous_const.sub continuous_id).pow k).continuousOn.mul
        (Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le ha.1 hx.1).ne')
        ).intervalIntegrable_of_Icc ha.2.le
    have hi2 : IntervalIntegrable Q volume a 1 :=
      (continuous_finsetSum _ fun j _ =>
        (continuous_const.sub continuous_id).pow j).intervalIntegrable a 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hi1.add (hi2.const_mul _))
    rw [intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le ha.2.le, intervalIntegral.integral_of_le ha.2.le] at hftc
    exact hftc.symm
  have hint1 : IntegrableOn (fun x : ℝ => (1 - x) ^ k * Real.log x) (Ioo 0 1) := by
    refine (integrableOn_rpow_log_Ioo zero_lt_one).mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
    · exact (((continuous_const.sub continuous_id).pow k).continuousOn.mul
        (Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1)).aestronglyMeasurable
        measurableSet_Ioo
    · rw [Real.norm_eq_abs, abs_mul, sub_self, Real.rpow_zero, one_mul,
        abs_of_pos (pow_pos (sub_pos.mpr hx.2) k)]
      calc (1 - x) ^ k * |Real.log x| ≤ 1 * |Real.log x| :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1]))
              (abs_nonneg _)
        _ ≤ 1 + |Real.log x| := by linarith
  have hint2 : IntegrableOn Q (Ioo 0 1) :=
    ((continuous_finsetSum _ fun j _ =>
      (continuous_const.sub continuous_id).pow j).intervalIntegrable 0 1).1.mono_set
      Ioo_subset_Ioc_self
  have hP0 : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have hlogx : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have hQc : Tendsto (fun x : ℝ => Q x / ((k + 1 : ℕ) : ℝ)) (𝓝[>] 0)
        (𝓝 (Q 0 / ((k + 1 : ℕ) : ℝ))) :=
      ((continuous_finsetSum _ fun j _ => (continuous_const.sub continuous_id).pow j).div_const
        _).continuousAt.continuousWithinAt
    simpa [P, hgeom, mul_div_assoc, mul_assoc, mul_left_comm, mul_comm] using hQc.mul hlogx
  have hlhs : Tendsto (fun a : ℝ => P 1 - P a) (𝓝[>] 0) (𝓝 0) := by
    have hP1 : P 1 = 0 := by simp [P]
    simpa [hP1] using (tendsto_const_nhds (x := P 1)).sub hP0
  have hlim1 : Tendsto (fun a : ℝ => ∫ x in Ioc a 1, (1 - x) ^ k * Real.log x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ k * Real.log x)) := by
    exact tendsto_setIntegral_Ioc_Ioo hint1
  have hlim2 : Tendsto (fun a : ℝ => ∫ x in Ioc a 1, Q x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, Q x)) := by
    exact tendsto_setIntegral_Ioc_Ioo hint2
  have hEq : (0 : ℝ) = (∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ k * Real.log x) +
      (1 / ((k + 1 : ℕ) : ℝ)) * ∫ x in Ioo (0 : ℝ) 1, Q x :=
    tendsto_nhds_unique
      (hlhs.congr' (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha; exact hd a ha))
      (hlim1.add (hlim2.const_mul _))
  have hQint : ∫ x in Ioo (0 : ℝ) 1, Q x = hR (k + 1) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [Q]
    have hsum : (∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range (k + 1), (1 - x) ^ j) =
        ∑ j ∈ Finset.range (k + 1), ∫ x in (0 : ℝ)..1, (1 - x) ^ j :=
      intervalIntegral.integral_finsetSum fun j _ =>
        ((continuous_const.sub continuous_id).pow j).intervalIntegrable 0 1
    rw [hsum]
    have hterm : ∀ j : ℕ, ∫ x in (0 : ℝ)..1, (1 - x) ^ j = 1 / ((j + 1 : ℕ) : ℝ) := fun j => by
      rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ j) 1, sub_self, sub_zero,
        integral_pow]; simp
    simp_rw [hterm]
    have hharm : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) = hR m := fun m => by
      induction m with
      | zero => simp [hR]
      | succ m ih => rw [Finset.sum_range_succ, ih, hR_succ]
    simpa only [Nat.cast_add, Nat.cast_one] using hharm (k + 1)
  rw [hQint] at hEq
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp at hEq ⊢; linarith

private lemma integrableOn_exp_abs_log :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * (1 + |Real.log u|)) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext u; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun h => if h1 : u < 1 then Or.inl ⟨h, h1⟩ else Or.inr (not_lt.mp h1),
      fun h => h.elim (fun h => h.1) (fun h => lt_of_lt_of_le zero_lt_one h)⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_rpow_log_Ioo zero_lt_one).mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
    · exact ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_const.add (Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1).abs)
        ).aestronglyMeasurable measurableSet_Ioo
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sub_self, Real.rpow_zero, one_mul]
      exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith [hu.1]))
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hdom : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(1 / 2 : ℝ) * u)) (Ioi 1) :=
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 1).const_mul 2)
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    · exact ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_const.add (Real.continuousOn_log.mono
          fun x hx => (lt_trans zero_lt_one hx).ne').abs)).aestronglyMeasurable measurableSet_Ioi
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (Real.log_pos hu)]
      have h1 : 1 + Real.log u ≤ 2 * Real.exp (u / 2) := by
        have hl : Real.log u ≤ u - 1 := by
          have := Real.add_one_le_exp (Real.log u)
          linarith [Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hu)]
        have he := Real.add_one_le_exp (u / 2)
        linarith
      calc Real.exp (-u) * (1 + Real.log u)
          ≤ Real.exp (-u) * (2 * Real.exp (u / 2)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma integral_exp_mul_log :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.log u = -Real.eulerMascheroniConstant := by
  let fn (m : ℕ) (u : ℝ) : ℝ :=
    if u < ((m + 1 : ℕ) : ℝ) then (1 - u / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * Real.log u else 0
  have hlim_int : Tendsto (fun m : ℕ => ∫ u in Ioi (0 : ℝ), fn m u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.log u)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun u => Real.exp (-u) * (1 + |Real.log u|)) ?_ integrableOn_exp_abs_log ?_ ?_
    · intro m
      have hEq : Set.EqOn (fn m)
          (Set.indicator (Ioo 0 ((m + 1 : ℕ) : ℝ))
            (fun u => (1 - u / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * Real.log u)) (Ioi 0) := by
        intro u (hu : 0 < u)
        simp only [fn, Set.indicator_apply, mem_Ioo, hu, true_and]
      refine AEStronglyMeasurable.congr ?_
        (Filter.EventuallyEq.symm (ae_restrict_of_forall_mem measurableSet_Ioi hEq))
      have hm : AEStronglyMeasurable
          (Set.indicator (Ioo 0 ((m + 1 : ℕ) : ℝ))
            (fun u => (1 - u / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * Real.log u)) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          ((((continuous_const.sub (continuous_id.div_const _)).pow (m + 1)).continuousOn.mul
            (Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1)).aestronglyMeasurable
            measurableSet_Ioo)
      exact hm.restrict
    · intro m
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => ?_
      dsimp [fn]
      split_ifs with hlt
      · rw [abs_mul]
        have hpos : 0 ≤ 1 - u / ((m + 1 : ℕ) : ℝ) :=
          sub_nonneg.mpr ((div_le_one (by positivity)).mpr hlt.le)
        rw [abs_of_nonneg (pow_nonneg hpos _)]
        have hle : (1 - u / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ Real.exp (-u) := by
          calc (1 - u / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)
              ≤ (Real.exp (-(u / ((m + 1 : ℕ) : ℝ)))) ^ (m + 1) :=
                pow_le_pow_left₀ hpos
                  (by linarith [Real.add_one_le_exp (-(u / ((m + 1 : ℕ) : ℝ)))]) _
            _ = Real.exp (-u) := by
                rw [← Real.exp_nat_mul]; congr 1
                have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp
        exact mul_le_mul hle (by linarith [abs_nonneg (Real.log u)]) (abs_nonneg _)
          (Real.exp_pos _).le
      · rw [abs_zero]; positivity
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => ?_
      have hexp : Tendsto (fun k : ℕ => (1 + (-u) / (k : ℝ)) ^ k) atTop (𝓝 (Real.exp (-u))) :=
        Real.tendsto_one_add_div_pow_exp (-u)
      have hsh := (hexp.comp (tendsto_add_atTop_nat 1)).mul_const (Real.log u)
      refine hsh.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_gt u
      filter_upwards [Ici_mem_atTop M] with m (hm : M ≤ m)
      have hlt : u < ((m + 1 : ℕ) : ℝ) := lt_trans hM (by exact_mod_cast Nat.lt_succ_of_le hm)
      dsimp [fn, Function.comp]; rw [if_pos hlt]; ring_nf
  have heval : ∀ m : ℕ, ∫ u in Ioi (0 : ℝ), fn m u =
      (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) *
        (Real.log ((m + 1 : ℕ) : ℝ) - hR (m + 2)) := by
    intro m
    set N : ℝ := ((m + 1 : ℕ) : ℝ)
    have hN : 0 < N := by dsimp [N]; positivity
    have h1 : ∫ u in Ioi (0 : ℝ), fn m u =
        ∫ u in Ioo (0 : ℝ) N, (1 - u / N) ^ (m + 1) * Real.log u := by
      have : ∫ u in Ioi (0 : ℝ), fn m u =
          ∫ u in Ioi (0 : ℝ), (Ioo 0 N).indicator
            (fun u => (1 - u / N) ^ (m + 1) * Real.log u) u :=
        setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => by
          simp [fn, N, Set.indicator_apply, hu]
      rw [this, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr Ioo_subset_Ioi_self]
    rw [h1]
    have hsub : ∫ u in Ioo (0 : ℝ) N, (1 - u / N) ^ (m + 1) * Real.log u =
        N * ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (m + 1) * Real.log (N * x) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hN.le, ← intervalIntegral.integral_of_le zero_le_one]
      have hc : ∫ x in (0 : ℝ)..1, (1 - (N * x) / N) ^ (m + 1) * Real.log (N * x) =
          N⁻¹ * ∫ u in (0 : ℝ)..N, (1 - u / N) ^ (m + 1) * Real.log u := by
        simpa only [mul_zero, mul_one, smul_eq_mul] using
          (intervalIntegral.integral_comp_mul_left
            (fun u : ℝ => (1 - u / N) ^ (m + 1) * Real.log u) hN.ne' (a := 0) (b := 1))
      have hc' : ∫ x in (0 : ℝ)..1, (1 - x) ^ (m + 1) * Real.log (N * x) =
          N⁻¹ * ∫ u in (0 : ℝ)..N, (1 - u / N) ^ (m + 1) * Real.log u := by
        rw [← hc]; exact intervalIntegral.integral_congr fun x _ => by
          rw [mul_div_cancel_left₀ x hN.ne']
      rw [hc', mul_inv_cancel_left₀ hN.ne']
    rw [hsub]
    have hsplit : ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (m + 1) * Real.log (N * x) =
        Real.log N * (∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (m + 1)) +
          ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (m + 1) * Real.log x := by
      have hcongr : ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (m + 1) * Real.log (N * x) =
          ∫ x in Ioo (0 : ℝ) 1,
            (Real.log N * (1 - x) ^ (m + 1) + (1 - x) ^ (m + 1) * Real.log x) :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx => by
          rw [Real.log_mul hN.ne' hx.1.ne']; ring
      have hiA : IntegrableOn (fun x : ℝ => (1 - x) ^ (m + 1)) (Ioo 0 1) :=
        (((continuous_const.sub continuous_id).pow (m + 1)).intervalIntegrable 0 1).1.mono_set
          Ioo_subset_Ioc_self
      have hiB : IntegrableOn (fun x : ℝ => (1 - x) ^ (m + 1) * Real.log x) (Ioo 0 1) := by
        refine (integrableOn_rpow_log_Ioo zero_lt_one).mono'
          ((((continuous_const.sub continuous_id).pow (m + 1)).continuousOn.mul
            (Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1)).aestronglyMeasurable
            measurableSet_Ioo)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
        rw [Real.norm_eq_abs, abs_mul, sub_self, Real.rpow_zero, one_mul,
          abs_of_pos (pow_pos (sub_pos.mpr hx.2) _)]
        have := pow_le_one₀ (show (0 : ℝ) ≤ 1 - x by linarith [hx.2])
          (show 1 - x ≤ 1 by linarith [hx.1]) (n := m + 1)
        nlinarith [abs_nonneg (Real.log x)]
      rw [hcongr, integral_add (hiA.const_mul _) hiB, integral_const_mul]
    have hpow : ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (m + 1) = 1 / ((m + 2 : ℕ) : ℝ) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (m + 1)) 1, sub_self, sub_zero,
        integral_pow]; push_cast; ring
    rw [hsplit, hpow, integral_one_sub_pow_mul_log (m + 1)]; dsimp [N]; ring
  have hrhs : Tendsto (fun m : ℕ =>
      (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) *
        (Real.log ((m + 1 : ℕ) : ℝ) - hR (m + 2))) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have hrat : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hz : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun m => by simp only [Function.comp_apply]; push_cast; ring
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hz
      rw [sub_zero] at h1
      refine h1.congr fun m => ?_
      have : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at this ⊢; field_simp; ring
    have heul : Tendsto (fun m : ℕ => Real.log ((m + 1 : ℕ) : ℝ) - hR (m + 2)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) := by
      have h1 := (Real.tendsto_eulerMascheroniSeq.comp (tendsto_add_atTop_nat 1)).neg
      have h2 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun m => by simp only [Function.comp_apply]; push_cast; ring
      have hlg : Tendsto
          (fun m : ℕ => Real.log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
        simpa only [Real.log_one, Function.comp_def] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
      have h3 : Tendsto (fun m : ℕ => -Real.eulerMascheroniSeq (m + 1) -
          1 / ((m + 2 : ℕ) : ℝ) +
          Real.log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)))
          atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
        simpa using (h1.sub h2).add hlg
      refine h3.congr fun m => ?_
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Real.eulerMascheroniSeq, Real.log_div hm1 hm2,
        show m + 2 = (m + 1) + 1 from rfl, hR_succ,
        show ((m + 1 : ℕ) : ℝ) + 1 = (((m + 1) + 1 : ℕ) : ℝ) by push_cast; ring]
      unfold hR; ring
    simpa using hrat.mul heul
  exact tendsto_nhds_unique (hlim_int.congr fun m => heval m) hrhs

private noncomputable def lapY0 (s : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * OMA.S_mo_424317.besselY 0 t

private lemma besselY0_global_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t →
      |OMA.S_mo_424317.besselY 0 t| ≤ K * (1 + |Real.log t|) := by
  obtain ⟨C, hC, hsmall⟩ := besselY_small_bound 0
  obtain ⟨M, hM, hlarge⟩ := besselY_large_bound 0
  refine ⟨C + M, by positivity, fun t ht => ?_⟩
  by_cases h1 : t ≤ 1
  · have := hsmall t ⟨ht, h1⟩
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at this
    nlinarith [abs_nonneg (Real.log t)]
  · push Not at h1
    have := (hlarge t h1.le).1
    have hr : t ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg ht.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1.le (by norm_num))
    nlinarith [abs_nonneg (Real.log t)]

private lemma integrableOn_exp_besselY0 {s : ℝ} (hs : 0 < s) (p : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * t ^ p * OMA.S_mo_424317.besselY 0 t)
      (Ioi 0) := by
  obtain ⟨K, _, hK⟩ := besselY0_global_bound
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-u) * (1 + |Real.log u|)) (Ioi 0) :=
    integrableOn_exp_abs_log
  have hdom : IntegrableOn
      (fun t : ℝ => K * ((2 * (p + 1 : ℕ) / s) ^ p * (1 + |Real.log s|)) *
        (Real.exp (-(s / 2) * t) * (1 + |Real.log (s / 2 * t)|) +
          Real.exp (-(s / 2) * t) * (1 + |Real.log 2|))) (Ioi 0) := by
    have hsc : IntegrableOn
        (fun t : ℝ => Real.exp (-(s / 2) * t) * (1 + |Real.log (s / 2 * t)|)) (Ioi 0) := by
      have h2 : 0 < s / 2 := by linarith
      have := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ => Real.exp (-u) * (1 + |Real.log u|)) 0 h2).mpr (by simpa using h1)
      exact this.congr_fun (fun t _ => by ring) measurableSet_Ioi
    have hexp : IntegrableOn
        (fun t : ℝ => Real.exp (-(s / 2) * t) * (1 + |Real.log 2|)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).mul_const _
    exact (hsc.add hexp).const_mul _
  refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_)
  · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_id.pow p)).continuousOn.mul (continuousOn_besselY 0)).aestronglyMeasurable
      measurableSet_Ioi
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (pow_pos ht p)]
    have hpow : Real.exp (-(s / 2) * t) * t ^ p ≤ (2 * (p + 1 : ℕ) / s) ^ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp only [pow_zero, mul_one]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (show -(s / 2) ≤ 0 by linarith) ht.le)
      · have he : s / (2 * (p + 1 : ℕ)) * t ≤ Real.exp (s / (2 * (p : ℕ)) * t) := by
          have h1' := Real.add_one_le_exp (s / (2 * (p : ℕ)) * t)
          have hle : (p : ℝ) ≤ (p + 1 : ℕ) := by push_cast; linarith
          have : s / (2 * (p + 1 : ℕ)) * t ≤ s / (2 * (p : ℕ)) * t :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)) ht.le
          linarith
        have hp' := pow_le_pow_left₀ (by positivity) he p
        have hps : (p : ℝ) * (s / (2 * (p : ℝ)) * t) = s / 2 * t := by
          have : (p : ℝ) ≠ 0 := by positivity
          field_simp
        rw [← Real.exp_nat_mul, hps, mul_pow] at hp'
        have hm := mul_le_mul_of_nonneg_left hp' (Real.exp_pos (-(s / 2) * t)).le
        rw [← Real.exp_add, show -(s / 2) * t + s / 2 * t = 0 by ring, Real.exp_zero,
          ← mul_assoc] at hm
        have hpos : 0 < (s / (2 * (p + 1 : ℕ))) ^ p := by positivity
        have := (le_div_iff₀' hpos).mpr (by linarith : (s / (2 * (p + 1 : ℕ))) ^ p *
          (Real.exp (-(s / 2) * t) * t ^ p) ≤ 1)
        exact this.trans_eq (by rw [one_div, ← inv_pow, inv_div])
    have hlog : 1 + |Real.log t| ≤
        (1 + |Real.log s|) * (1 + |Real.log (s / 2 * t)| + (1 + |Real.log 2|)) := by
      have hreq : Real.log t = Real.log (s / 2 * t) - Real.log s + Real.log 2 := by
        rw [Real.log_mul (by linarith) ht.ne', Real.log_div hs.ne' two_ne_zero]; ring
      rw [hreq]
      have h1 := (abs_add_le (Real.log (s / 2 * t) - Real.log s) (Real.log 2)).trans
        (add_le_add_left (abs_sub _ _) _)
      nlinarith [abs_nonneg (Real.log s), abs_nonneg (Real.log (s / 2 * t)),
        abs_nonneg (Real.log 2)]
    have hexp_sp : Real.exp (-s * t) = Real.exp (-(s / 2) * t) * Real.exp (-(s / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_sp]
    calc Real.exp (-(s / 2) * t) * Real.exp (-(s / 2) * t) * t ^ p *
          |OMA.S_mo_424317.besselY 0 t|
        = Real.exp (-(s / 2) * t) * (Real.exp (-(s / 2) * t) * t ^ p) *
            |OMA.S_mo_424317.besselY 0 t| := by ring
      _ ≤ Real.exp (-(s / 2) * t) * (2 * (p + 1 : ℕ) / s) ^ p *
            (K * ((1 + |Real.log s|) * (1 + |Real.log (s / 2 * t)| + (1 + |Real.log 2|)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
            ((hK t ht).trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
            (abs_nonneg _) (by positivity)
      _ = _ := by ring

private lemma tendsto_besselY0_sub_log :
    Tendsto (fun u : ℝ => OMA.S_mo_424317.besselY 0 u -
      (2 / Real.pi) * (Real.log (u / 2) + Real.eulerMascheroniConstant))
      (𝓝[>] 0) (𝓝 0) := by
  let d (u : ℝ) : ℝ := OMA.S_mo_424317.besselY 0 u -
    (2 / Real.pi) * (Real.log (u / 2) + Real.eulerMascheroniConstant)
  change Tendsto d (𝓝[>] 0) (𝓝 0)
  have hR0 : Continuous (besselReg 0) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_even_series (by positivity) (rCoeff_abs 0) 0 t).continuousAt
  have hR0v : besselReg 0 0 = 0 := by
    unfold besselReg
    rw [(summable_even_series (by positivity) (rCoeff_abs 0) 0 0).tsum_eq_zero_add]
    have hzp : ∀ k : ℕ, (0 : ℝ) ^ (2 * (k + 1)) = 0 := fun k => zero_pow (by omega)
    simp [rCoeff, hR, hzp]
  have hJdiff : ∀ t : ℝ, |t| ≤ 1 →
      |OMA.S_mo_424317.besselJ 0 t - 1| ≤
        (∑' k : ℕ, (1 : ℝ) / (((k + 1).factorial : ℕ) : ℝ)) * t ^ 2 := by
    intro t ht
    have hs := summable_even_series zero_le_one (jCoeff_abs 0) 0 t
    have heq : OMA.S_mo_424317.besselJ 0 t - 1 =
        ∑' k : ℕ, jCoeff 0 (k + 1) * (t / 2) ^ (2 * (k + 1)) := by
      unfold OMA.S_mo_424317.besselJ
      change (∑' k : ℕ, jCoeff 0 k * (t / 2) ^ (0 + 2 * k)) - 1 = _
      rw [hs.tsum_eq_zero_add]; simp [jCoeff]
    rw [heq, ← Real.norm_eq_abs]
    have hs' : Summable (fun k : ℕ => ‖jCoeff 0 (k + 1) * (t / 2) ^ (2 * (k + 1))‖) := by
      simpa only [zero_add] using (summable_nat_add_iff 1).mpr hs.norm
    have hs1 : Summable (fun k : ℕ => (1 : ℝ) / ((k.factorial : ℕ) : ℝ)) :=
      (Real.summable_pow_div_factorial 1).congr fun k => by simp
    have hsB : Summable (fun k : ℕ => (1 : ℝ) / (((k + 1).factorial : ℕ) : ℝ)) :=
      (summable_nat_add_iff 1).mpr hs1
    refine (norm_tsum_le_tsum_norm hs').trans ?_
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k => ?_) hs' (hsB.mul_right _)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hp : |t / 2| ^ (2 * (k + 1)) ≤ t ^ 2 := by
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add, sq_abs]
      have h1 : |t / 2| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have h2 := pow_le_one₀ (abs_nonneg _) h1 (n := 2 * k)
      have h3 : (t / 2) ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg (t / 2)]
    exact mul_le_mul (jCoeff_abs 0 (k + 1)) hp (by positivity) (by positivity)
  set C1 : ℝ := ∑' k : ℕ, (1 : ℝ) / (((k + 1).factorial : ℕ) : ℝ)
  have hlt1 : Tendsto (fun u : ℝ =>
      (2 / Real.pi) * C1 * (u * |u * Real.log u| +
        (Real.log 2 + |Real.eulerMascheroniConstant|) * u ^ 2) +
        (1 / Real.pi) * |besselReg 0 u|) (𝓝[>] 0) (𝓝 0) := by
    have hl : Tendsto (fun u : ℝ => u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have hu : Tendsto (fun u : ℝ => u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuous_id.continuousWithinAt
    have hr : Tendsto (fun u : ℝ => |besselReg 0 u|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [hR0v, abs_zero] using ((hR0.tendsto 0).mono_left nhdsWithin_le_nhds).abs
    have ha := ((hu.mul hl.abs).add ((hu.pow 2).const_mul
      (Real.log 2 + |Real.eulerMascheroniConstant|))).const_mul ((2 / Real.pi) * C1)
    simpa using ha.add (hr.const_mul (1 / Real.pi))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlt1)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  have hdeq : d u = (2 / Real.pi) * (Real.log (u / 2) + Real.eulerMascheroniConstant) *
      (OMA.S_mo_424317.besselJ 0 u - 1) - (1 / Real.pi) * besselReg 0 u := by
    dsimp [d]; rw [besselY_eq]; simp [besselFin]; ring
  rw [hdeq, Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity), Real.log_div hu.1.ne' two_ne_zero]
    have h1 := hJdiff u (by rw [abs_of_pos hu.1]; exact hu.2.le)
    have h2 : |Real.log u - Real.log 2 + Real.eulerMascheroniConstant| * u ^ 2 ≤
        u * |u * Real.log u| +
          (Real.log 2 + |Real.eulerMascheroniConstant|) * u ^ 2 := by
      have := (abs_add_le (Real.log u - Real.log 2) Real.eulerMascheroniConstant).trans
        (add_le_add_left (abs_sub _ _) _)
      rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))] at this
      rw [abs_mul, abs_of_pos hu.1]; nlinarith [sq_nonneg u]
    have hC1 : 0 ≤ C1 := tsum_nonneg fun _ => by positivity
    have hm1 : |Real.log u - Real.log 2 + Real.eulerMascheroniConstant| *
        |OMA.S_mo_424317.besselJ 0 u - 1| ≤
        C1 * (u * |u * Real.log u| +
          (Real.log 2 + |Real.eulerMascheroniConstant|) * u ^ 2) := by
      calc |Real.log u - Real.log 2 + Real.eulerMascheroniConstant| *
            |OMA.S_mo_424317.besselJ 0 u - 1|
          ≤ |Real.log u - Real.log 2 + Real.eulerMascheroniConstant| * (C1 * u ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = C1 * (|Real.log u - Real.log 2 + Real.eulerMascheroniConstant| * u ^ 2) := by ring
        _ ≤ C1 * (u * |u * Real.log u| +
            (Real.log 2 + |Real.eulerMascheroniConstant|) * u ^ 2) :=
            mul_le_mul_of_nonneg_left h2 hC1
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hm1
      (show 0 ≤ 2 / Real.pi by positivity)).trans_eq (mul_assoc _ _ _).symm
  · rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / Real.pi by positivity)]

private lemma lapY0_large_tendsto :
    Tendsto (fun m : ℕ =>
      ((m + 1 : ℕ) : ℝ) * lapY0 ((m + 1 : ℕ) : ℝ) +
        (2 / Real.pi) * Real.log (2 * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  have hscale : ∀ x : ℝ, 0 < x → x * lapY0 x =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * OMA.S_mo_424317.besselY 0 (u / x) := by
    intro x hx
    unfold lapY0
    have hc := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ => Real.exp (-x * t) * OMA.S_mo_424317.besselY 0 t) 0 (inv_pos.mpr hx)
    simp only [mul_zero, inv_inv, smul_eq_mul] at hc
    rw [← hc]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    congr 2
    · rw [← mul_assoc, neg_mul, mul_inv_cancel₀ hx.ne', neg_one_mul]
    · rw [div_eq_inv_mul]
  have hrem : ∀ x : ℝ, 1 ≤ x →
      x * lapY0 x + (2 / Real.pi) * Real.log (2 * x) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
          (OMA.S_mo_424317.besselY 0 (u / x) -
            (2 / Real.pi) * (Real.log (u / (2 * x)) + Real.eulerMascheroniConstant)) := by
    intro x hx1
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hi1 : IntegrableOn
        (fun u : ℝ => Real.exp (-u) * OMA.S_mo_424317.besselY 0 (u / x)) (Ioi 0) := by
      have hi0 : IntegrableOn (fun t : ℝ => Real.exp (-x * t) * OMA.S_mo_424317.besselY 0 t)
          (Ioi 0) := (integrableOn_exp_besselY0 hx 0).congr_fun
            (fun t _ => by simp only [pow_zero, mul_one]) measurableSet_Ioi
      have := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun t : ℝ => Real.exp (-x * t) * OMA.S_mo_424317.besselY 0 t) 0
        (inv_pos.mpr hx)).mpr (by rwa [mul_zero])
      exact this.congr_fun (fun u _ => by
        dsimp only; rw [div_eq_inv_mul]
        congr 2; rw [← mul_assoc, neg_mul, mul_inv_cancel₀ hx.ne', neg_one_mul])
        measurableSet_Ioi
    have hiL : IntegrableOn (fun u : ℝ => Real.exp (-u) * Real.log u) (Ioi 0) :=
      integrableOn_exp_abs_log.mono'
        ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
          (Real.continuousOn_log.mono fun u hu => ne_of_gt hu) |>.aestronglyMeasurable
          measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => by
          simp only [Real.norm_eq_abs]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (Real.log u)])
            (Real.exp_pos _).le)
    have hiE : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have hexp1 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) = 1 := by
      simpa using integral_exp_neg_Ioi_zero
    have hi2 : IntegrableOn (fun u : ℝ => Real.exp (-u) *
        ((2 / Real.pi) * (Real.log (u / (2 * x)) + Real.eulerMascheroniConstant))) (Ioi 0) := by
      have hcon : Set.EqOn
          (fun u : ℝ => Real.exp (-u) *
            ((2 / Real.pi) * (Real.log (u / (2 * x)) + Real.eulerMascheroniConstant)))
          (fun u : ℝ => (2 / Real.pi) * (Real.exp (-u) * Real.log u) +
            ((2 / Real.pi) * (Real.eulerMascheroniConstant - Real.log (2 * x))) *
              Real.exp (-u)) (Ioi 0) := fun u (hu : 0 < u) => by
        dsimp only; rw [Real.log_div hu.ne' (by positivity)]; ring
      exact IntegrableOn.congr_fun ((hiL.const_mul _).add (hiE.const_mul _)) hcon.symm
        measurableSet_Ioi
    have hint2 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
        ((2 / Real.pi) * (Real.log (u / (2 * x)) + Real.eulerMascheroniConstant)) =
        -(2 / Real.pi) * Real.log (2 * x) := by
      have hcon : ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
          ((2 / Real.pi) * (Real.log (u / (2 * x)) + Real.eulerMascheroniConstant)) =
          ∫ u in Ioi (0 : ℝ), ((2 / Real.pi) * (Real.exp (-u) * Real.log u) +
            ((2 / Real.pi) * (Real.eulerMascheroniConstant - Real.log (2 * x))) *
              Real.exp (-u)) :=
        setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => by
          rw [Real.log_div hu.ne' (by positivity)]; ring
      rw [hcon, integral_add (hiL.const_mul _) (hiE.const_mul _), integral_const_mul,
        integral_const_mul, integral_exp_mul_log, hexp1]; ring
    have hrew' : x * lapY0 x + 2 / Real.pi * Real.log (2 * x) =
        x * lapY0 x - (-(2 / Real.pi) * Real.log (2 * x)) := by ring
    rw [hrew', hscale x hx, ← hint2, ← integral_sub hi1 hi2]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  have hrem_zero : Tendsto (fun m : ℕ =>
      ((m + 1 : ℕ) : ℝ) * lapY0 ((m + 1 : ℕ) : ℝ) +
        (2 / Real.pi) * Real.log (2 * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    obtain ⟨K, hK, hKb⟩ := besselY0_global_bound
    let d (u : ℝ) : ℝ := OMA.S_mo_424317.besselY 0 u -
      (2 / Real.pi) * (Real.log (u / 2) + Real.eulerMascheroniConstant)
    have hd0 : Tendsto d (𝓝[>] 0) (𝓝 0) := tendsto_besselY0_sub_log
    obtain ⟨δ, hδ, hdb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd0 1 zero_lt_one
    have hdom : ∀ u : ℝ, 0 < u → ∀ m : ℕ,
        |d (u / ((m + 1 : ℕ) : ℝ))| ≤
          (K + 1) * (1 + Real.log 2 + |Real.eulerMascheroniConstant|) * (1 + |Real.log δ|) *
            (1 + |Real.log u|) := by
      intro u hu m
      set v := u / ((m + 1 : ℕ) : ℝ)
      have hv : 0 < v := by dsimp [v]; positivity
      have hvu : v ≤ u := div_le_self hu.le (by exact_mod_cast Nat.succ_pos m)
      by_cases hlt : v < δ
      · have := hdb (show v ∈ Ioi 0 from hv) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hv]; exact hlt)
        rw [Real.dist_eq, sub_zero] at this
        have hbig : (1 : ℝ) ≤ (K + 1) *
            (1 + Real.log 2 + |Real.eulerMascheroniConstant|) * (1 + |Real.log δ|) *
            (1 + |Real.log u|) := by
          have hL1 : (1 : ℝ) ≤ K + 1 := by linarith [hK]
          have hL2 : (1 : ℝ) ≤ 1 + Real.log 2 + |Real.eulerMascheroniConstant| := by
            linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
              abs_nonneg Real.eulerMascheroniConstant]
          have hL3 : (1 : ℝ) ≤ 1 + |Real.log δ| := by linarith [abs_nonneg (Real.log δ)]
          have hL4 : (1 : ℝ) ≤ 1 + |Real.log u| := by linarith [abs_nonneg (Real.log u)]
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1 hL2) hL3) hL4
        linarith
      · push Not at hlt
        have hlogv : |Real.log v| ≤ |Real.log δ| + |Real.log u| := by
          rcases le_or_gt v 1 with hv1 | hv1
          · rw [abs_of_nonpos (Real.log_nonpos hv.le hv1)]
            have := Real.log_le_log hδ hlt
            have := neg_le_abs (Real.log δ)
            linarith [abs_nonneg (Real.log u)]
          · rw [abs_of_pos (Real.log_pos hv1)]
            have := Real.log_le_log hv hvu
            have := le_abs_self (Real.log u)
            linarith [abs_nonneg (Real.log δ)]
        have h1 : |d v| ≤ (K + 1) * (1 + Real.log 2 + |Real.eulerMascheroniConstant|) *
            (1 + |Real.log v|) := by
          dsimp [d]
          have hlg : |(2 / Real.pi) * (Real.log (v / 2) + Real.eulerMascheroniConstant)| ≤
              (2 / Real.pi) * (|Real.log v| + |Real.log 2| + |Real.eulerMascheroniConstant|) := by
            rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 / Real.pi by positivity),
              Real.log_div hv.ne' two_ne_zero]
            exact mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)) (by positivity)
          have ha := (abs_sub _ _).trans (add_le_add (hKb v hv) hlg)
          rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))] at ha
          have h2pi : (2 : ℝ) / Real.pi ≤ 1 := by
            rw [div_le_one Real.pi_pos]; exact Real.two_le_pi
          have hlg2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
          have hγ : 0 ≤ |Real.eulerMascheroniConstant| := abs_nonneg _
          have hlv : 0 ≤ |Real.log v| := abs_nonneg _
          have ha1 : K * (1 + |Real.log v|) ≤
              K * ((1 + Real.log 2 + |Real.eulerMascheroniConstant|) * (1 + |Real.log v|)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
              (by linarith)) hK.le
          have ha2 : (2 / Real.pi) *
              (|Real.log v| + Real.log 2 + |Real.eulerMascheroniConstant|) ≤
              (1 + Real.log 2 + |Real.eulerMascheroniConstant|) * (1 + |Real.log v|) :=
            (mul_le_mul_of_nonneg_right h2pi (by positivity)).trans
              (by linarith [mul_nonneg (add_nonneg hlg2 hγ) hlv])
          linarith [ha, ha1, ha2]
        set L : ℝ := 1 + Real.log 2 + |Real.eulerMascheroniConstant|
        have hL : 0 ≤ L := by
          dsimp [L]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
            abs_nonneg Real.eulerMascheroniConstant]
        calc |d v| ≤ (K + 1) * L * (1 + |Real.log δ| + |Real.log u|) :=
              h1.trans (mul_le_mul_of_nonneg_left (by linarith [hlogv]) (by positivity))
          _ ≤ (K + 1) * L * ((1 + |Real.log δ|) * (1 + |Real.log u|)) :=
              mul_le_mul_of_nonneg_left
                (by linarith [mul_nonneg (abs_nonneg (Real.log δ)) (abs_nonneg (Real.log u))])
                (by positivity)
          _ = (K + 1) * L * (1 + |Real.log δ|) * (1 + |Real.log u|) := by ring
    set Cdom : ℝ :=
      (K + 1) * (1 + Real.log 2 + |Real.eulerMascheroniConstant|) * (1 + |Real.log δ|)
    have htd := MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun (m : ℕ) (u : ℝ) => Real.exp (-u) * d (u / ((m + 1 : ℕ) : ℝ)))
      (fun u => Cdom * (Real.exp (-u) * (1 + |Real.log u|)))
      (fun m => by
        have hc : ContinuousOn
            (fun u : ℝ => Real.exp (-u) * d (u / ((m + 1 : ℕ) : ℝ))) (Ioi 0) :=
          fun u (hu : 0 < u) => by
            have hv : 0 < u / ((m + 1 : ℕ) : ℝ) := by positivity
            have hb : ContinuousAt
                (fun r : ℝ => OMA.S_mo_424317.besselY 0 (r / ((m + 1 : ℕ) : ℝ))) u :=
              ContinuousAt.comp (g := OMA.S_mo_424317.besselY 0)
                ((continuousOn_besselY 0 _ hv).continuousAt (Ioi_mem_nhds hv))
                (continuousAt_id.div_const _)
            have hl : ContinuousAt (fun r : ℝ => Real.log (r / ((m + 1 : ℕ) : ℝ) / 2)) u :=
              ContinuousAt.comp (g := Real.log)
                (Real.continuousAt_log (show u / ((m + 1 : ℕ) : ℝ) / 2 ≠ 0 by positivity))
                ((continuousAt_id.div_const _).div_const _)
            exact ((Real.continuous_exp.comp continuous_neg).continuousAt.mul
              (hb.sub (continuousAt_const.mul (hl.add continuousAt_const)))).continuousWithinAt
        exact hc.aestronglyMeasurable measurableSet_Ioi)
      (integrableOn_exp_abs_log.const_mul Cdom)
      (fun m => ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-u) * |d (u / ((m + 1 : ℕ) : ℝ))|
            ≤ Real.exp (-u) * (Cdom * (1 + |Real.log u|)) :=
              mul_le_mul_of_nonneg_left (hdom u hu m) (Real.exp_pos _).le
          _ = _ := by ring)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => by
        have hv : Tendsto (fun m : ℕ => u / ((m + 1 : ℕ) : ℝ)) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul u).congr
              (fun m => by push_cast; ring) |>.trans_eq (by rw [mul_zero]))
            (Eventually.of_forall fun m => show 0 < u / ((m + 1 : ℕ) : ℝ) by positivity)
        simpa using (hd0.comp hv).const_mul (Real.exp (-u)))
    simp only [integral_zero] at htd
    refine htd.congr fun m => ?_
    rw [hrem ((m + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.succ_pos m)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    dsimp [d]; congr 4; ring
  exact hrem_zero

private lemma laplace_besselY_zero {s : ℝ} (hs : 0 < s) :
    lapY0 s = -(2 / Real.pi) * Real.log (s + √(1 + s ^ 2)) / √(1 + s ^ 2) := by
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt lapY0
        (-(∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * t * OMA.S_mo_424317.besselY 0 t)) x := by
    intro x hx
    set ε := x / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x hε)
      (Eventually.of_forall fun y =>
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (continuousOn_besselY 0)).aestronglyMeasurable measurableSet_Ioi)
      ((integrableOn_exp_besselY0 hx 0).congr_fun
        (fun t _ => by simp only [pow_zero, mul_one]) measurableSet_Ioi)
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_id).neg.continuousOn.mul (continuousOn_besselY 0)).aestronglyMeasurable
        measurableSet_Ioi)
      (F := fun y (t : ℝ) => Real.exp (-y * t) * OMA.S_mo_424317.besselY 0 t)
      (F' := fun y (t : ℝ) => -(Real.exp (-y * t) * t) * OMA.S_mo_424317.besselY 0 t)
      (s := Metric.ball x ε)
      (bound := fun t => |Real.exp (-ε * t) * t * OMA.S_mo_424317.besselY 0 t|) ?_
      (by simpa only [pow_one] using (integrableOn_exp_besselY0 hε 1).abs) ?_).2
    · refine hd.congr_deriv ?_
      rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) y hy => ?_
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hyε : ε ≤ y := by rw [abs_lt] at hy; dsimp [ε] at *; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos ht,
        abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos ht]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith)) ht.le) (abs_nonneg _)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ y _ => ?_
      have h1 := (((hasDerivAt_id' y).neg).mul_const t).exp.mul_const
        (OMA.S_mo_424317.besselY 0 t)
      exact h1.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hode : ∀ x : ℝ, 0 < x →
      (1 + x ^ 2) * (-(∫ t in Ioi (0 : ℝ),
        Real.exp (-x * t) * t * OMA.S_mo_424317.besselY 0 t)) +
        x * lapY0 x = -(2 / Real.pi) := by
    intro x hx
    let P (t : ℝ) : ℝ := Real.exp (-x * t) * (t * besselYd 0 t + x * t *
      OMA.S_mo_424317.besselY 0 t)
    have hPder : ∀ t : ℝ, 0 < t → HasDerivAt P
        (-(1 + x ^ 2) * (Real.exp (-x * t) * t * OMA.S_mo_424317.besselY 0 t) +
          x * (Real.exp (-x * t) * OMA.S_mo_424317.besselY 0 t)) t := by
      intro t ht
      have he : HasDerivAt (fun u : ℝ => Real.exp (-x * u)) (Real.exp (-x * t) * (-x)) t :=
        (((hasDerivAt_id' t).const_mul (-x)).exp).congr_deriv (by ring)
      have h1 := (hasDerivAt_id' t).mul (hasDerivAt_besselYd 0 ht)
      have h2 := ((hasDerivAt_id' t).const_mul x).mul (hasDerivAt_besselY 0 ht)
      refine (he.mul (h1.add h2)).congr_deriv ?_
      have htne : t ≠ 0 := ht.ne'
      simp only [Pi.add_apply, Pi.mul_apply, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, zero_sub]
      field_simp; ring
    have hP0 : Tendsto P (𝓝[>] 0) (𝓝 (2 / Real.pi)) := by
      have he0 : Tendsto (fun t : ℝ => Real.exp (-x * t)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun t : ℝ => Real.exp (-x * t)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hd0 : Tendsto (fun t : ℝ => t * besselYd 0 t) (𝓝[>] 0) (𝓝 (2 / Real.pi)) := by
        have := tendsto_mul_besselY_one_zero.neg
        simpa [besselYd] using this
      have hy0 : Tendsto (fun t : ℝ => x * t * OMA.S_mo_424317.besselY 0 t) (𝓝[>] 0) (𝓝 0) := by
        obtain ⟨K, _, hK⟩ := besselY0_global_bound
        have hlt : Tendsto (fun t : ℝ => x * K * (t + |t * Real.log t|)) (𝓝[>] 0) (𝓝 0) := by
          have hl : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
            simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
          have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa using (hid.add hl.abs).const_mul (x * K)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlt)
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos ht, abs_mul,
          abs_of_pos ht]
        have := mul_le_mul_of_nonneg_left (hK t ht) (mul_nonneg hx.le ht.le)
        linarith
      simpa [P] using he0.mul (hd0.add hy0)
    have hPinf : Tendsto P atTop (𝓝 0) := by
      obtain ⟨M, hM0, hM⟩ := besselY_large_bound 0
      have hdec : Tendsto (fun t : ℝ => M * (1 + x) * (Real.exp (-x * t) * t)) atTop (𝓝 0) := by
        have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h2 := (h1.comp (tendsto_id.const_mul_atTop hx)).const_mul (M * (1 + x) / x)
        rw [mul_zero] at h2
        refine h2.congr fun t => ?_
        simp only [Function.comp_apply, id_eq, pow_one]
        have hne : x ≠ 0 := hx.ne'
        rw [show -(x * t) = -x * t by ring]; field_simp [hne]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdec)
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hr : t ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg ht0.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow ht (by norm_num))
      have hb1 : |besselYd 0 t| ≤ M := (hM t ht).2.trans (mul_le_of_le_one_right (by linarith) hr)
      have hb2 : |OMA.S_mo_424317.besselY 0 t| ≤ M :=
        (hM t ht).1.trans (mul_le_of_le_one_right (by linarith) hr)
      dsimp [P]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos hx]
      have hsum : t * |besselYd 0 t| + x * t * |OMA.S_mo_424317.besselY 0 t| ≤
          M * (1 + x) * t := by
        nlinarith [mul_le_mul_of_nonneg_left hb1 ht0.le,
          mul_le_mul_of_nonneg_left hb2 (mul_nonneg hx.le ht0.le)]
      have := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-x * t)).le
      linarith
    have hi0 : IntegrableOn (fun t => Real.exp (-x * t) * OMA.S_mo_424317.besselY 0 t) (Ioi 0) :=
      by simpa only [pow_zero, mul_one] using integrableOn_exp_besselY0 hx 0
    have hi1 : IntegrableOn (fun t => Real.exp (-x * t) * t * OMA.S_mo_424317.besselY 0 t)
        (Ioi 0) := by simpa only [pow_one] using integrableOn_exp_besselY0 hx 1
    have hint := (hi1.const_mul (-(1 + x ^ 2))).add (hi0.const_mul x)
    let P' : ℝ → ℝ := fun t => if t = 0 then 2 / Real.pi else P t
    have hP'c : ContinuousWithinAt P' (Ici 0) 0 := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδP⟩ := Metric.tendsto_nhdsWithin_nhds.mp hP0 ε hε
      refine ⟨δ, hδ, fun t (ht : 0 ≤ t) htδ => ?_⟩
      rcases eq_or_lt_of_le ht with rfl | htp
      · simpa [P'] using hε
      · simpa only [P', if_neg htp.ne', if_pos rfl] using hδP htp htδ
    have hP'd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt P'
        (-(1 + x ^ 2) * (Real.exp (-x * t) * t * OMA.S_mo_424317.besselY 0 t) +
          x * (Real.exp (-x * t) * OMA.S_mo_424317.besselY 0 t)) t := fun t (ht : 0 < t) =>
      (hPder t ht).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u); exact if_neg hu.ne')
    have hP'inf : Tendsto P' atTop (𝓝 0) := hPinf.congr' (by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u); exact (if_neg hu.ne').symm)
    have hftc : (∫ t in Ioi (0 : ℝ),
        (-(1 + x ^ 2) * (Real.exp (-x * t) * t * OMA.S_mo_424317.besselY 0 t) +
          x * (Real.exp (-x * t) * OMA.S_mo_424317.besselY 0 t))) = 0 - P' 0 :=
      MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hP'c hP'd hint hP'inf
    simp only [P', if_pos rfl] at hftc
    rw [integral_add (hi1.const_mul _) (hi0.const_mul _), integral_const_mul,
      integral_const_mul] at hftc
    unfold lapY0; linarith
  let Ψ (x : ℝ) : ℝ := √(1 + x ^ 2) * lapY0 x + (2 / Real.pi) * Real.log (x + √(1 + x ^ 2))
  have hΨd : ∀ x : ℝ, 0 < x → HasDerivAt Ψ 0 x := by
    intro x hx
    have hs1 : 0 < 1 + x ^ 2 := by positivity
    have hsq : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr hs1
    have hdsq : HasDerivAt (fun y : ℝ => √(1 + y ^ 2)) (x / √(1 + x ^ 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).congr_deriv (by ring)
      exact (h1.sqrt hs1.ne').congr_deriv (mul_div_mul_left x _ two_ne_zero)
    have hdlog : HasDerivAt (fun y : ℝ => Real.log (y + √(1 + y ^ 2)))
        (1 / √(1 + x ^ 2)) x := by
      have hpos : x + √(1 + x ^ 2) ≠ 0 := (add_pos hx hsq).ne'
      have h0 := ((hasDerivAt_id' x).add hdsq).log hpos
      refine h0.congr_deriv ?_
      have h1 : (1 : ℝ) + x / √(1 + x ^ 2) = (x + √(1 + x ^ 2)) / √(1 + x ^ 2) := by
        rw [one_add_div hsq.ne', add_comm]
      change (1 + x / √(1 + x ^ 2)) / (x + √(1 + x ^ 2)) = 1 / √(1 + x ^ 2)
      rw [h1, div_right_comm, div_self hpos]
    have hcomb := (hdsq.mul (hderiv x hx)).add (hdlog.const_mul (2 / Real.pi))
    refine hcomb.congr_deriv ?_
    set I : ℝ := -(∫ t in Ioi (0 : ℝ),
      Real.exp (-x * t) * t * OMA.S_mo_424317.besselY 0 t)
    change x / √(1 + x ^ 2) * lapY0 x + √(1 + x ^ 2) * I +
      (2 / Real.pi) * (1 / √(1 + x ^ 2)) = 0
    have ho : (1 + x ^ 2) * I + x * lapY0 x = -(2 / Real.pi) := hode x hx
    have hsq0 : √(1 + x ^ 2) ≠ 0 := hsq.ne'
    have hsq2 : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt hs1.le
    calc x / √(1 + x ^ 2) * lapY0 x + √(1 + x ^ 2) * I +
          (2 / Real.pi) * (1 / √(1 + x ^ 2))
        = (√(1 + x ^ 2) * √(1 + x ^ 2) * I + x * lapY0 x + 2 / Real.pi) / √(1 + x ^ 2) := by
            field_simp [hsq0]; ring
      _ = 0 := by
            rw [hsq2, show (1 + x ^ 2) * I + x * lapY0 x + 2 / Real.pi = 0 by linarith [ho],
              zero_div]
  have hΨconst : ∀ x : ℝ, 0 < x → Ψ x = Ψ s := by
    intro x hx
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy => (hΨd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hΨd y hy).deriv) hx hs
  have hΨlim : Tendsto Ψ atTop (𝓝 0) := by
    have hrem_zero := lapY0_large_tendsto
    have hΨseq : Tendsto (fun m : ℕ => Ψ ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hlog_diff : Tendsto (fun m : ℕ =>
          (2 / Real.pi) * (Real.log (((m + 1 : ℕ) : ℝ) + √(1 + ((m + 1 : ℕ) : ℝ) ^ 2)) -
            Real.log (2 * ((m + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ =>
            (1 + √(1 + (1 / ((m + 1 : ℕ) : ℝ)) ^ 2)) / 2) atTop (𝓝 1) := by
          have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have hs := (tendsto_const_nhds (x := (1 : ℝ)).add (hz.pow 2)).sqrt
          have h0 := (tendsto_const_nhds (x := (1 : ℝ)).add hs).div_const 2
          rw [show ((1 : ℝ) + √(1 + 0 ^ 2)) / 2 = 1 by norm_num] at h0
          exact h0.congr fun m => by push_cast; rfl
        have h2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (2 / Real.pi)
        simp only [Real.log_one, mul_zero] at h2
        refine h2.congr fun m => ?_
        set x : ℝ := ((m + 1 : ℕ) : ℝ)
        have hx : 0 < x := by dsimp [x]; positivity
        change (2 / Real.pi) * Real.log ((1 + √(1 + (1 / x) ^ 2)) / 2) =
          (2 / Real.pi) * (Real.log (x + √(1 + x ^ 2)) - Real.log (2 * x))
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 2
        have hx0 : x ≠ 0 := hx.ne'
        have hsq : √(1 + x ^ 2) = x * √(1 + (1 / x) ^ 2) := by
          have hmul : x ^ 2 * (1 + (1 / x) ^ 2) = 1 + x ^ 2 := by
            rw [mul_add, mul_one, one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hx0), add_comm]
          rw [← hmul, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
        rw [hsq, show x + x * √(1 + (1 / x) ^ 2) = x * (1 + √(1 + (1 / x) ^ 2)) by ring,
          mul_comm (2 : ℝ) x, mul_div_mul_left _ _ hx0]
      have hsq_rat : Tendsto (fun m : ℕ =>
          √(1 + ((m + 1 : ℕ) : ℝ) ^ 2) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h0 := (tendsto_const_nhds (x := (1 : ℝ)).add (hz.pow 2)).sqrt
        rw [show √((1 : ℝ) + 0 ^ 2) = 1 by norm_num] at h0
        refine h0.congr fun m => ?_
        set x : ℝ := ((m + 1 : ℕ) : ℝ)
        have hx : 0 < x := by dsimp [x]; positivity
        have hx0 : x ≠ 0 := hx.ne'
        have hmx : (m : ℝ) + 1 = x := by dsimp [x]; push_cast; rfl
        change √(1 + (1 / ((m : ℝ) + 1)) ^ 2) = √(1 + x ^ 2) / x
        have hrew : 1 + (1 / x) ^ 2 = (1 + x ^ 2) / x ^ 2 := by
          rw [add_div, div_self (pow_ne_zero 2 hx0), one_div_pow, add_comm]
        rw [hmx, hrew, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
      have hdiff_sq : Tendsto (fun m : ℕ =>
          (√(1 + ((m + 1 : ℕ) : ℝ) ^ 2) / ((m + 1 : ℕ) : ℝ) - 1) *
            (-(2 / Real.pi) * Real.log (2 * ((m + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
        have hlt : Tendsto (fun m : ℕ =>
            (2 / Real.pi) * (2 * ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 / Real.pi)
          rw [mul_zero] at this
          refine this.congr fun m => ?_
          set x : ℝ := ((m + 1 : ℕ) : ℝ)
          have hx0 : x ≠ 0 := by dsimp [x]; positivity
          have hmx : (m : ℝ) + 1 = x := by dsimp [x]; push_cast; rfl
          change 4 / Real.pi * (1 / ((m : ℝ) + 1)) = 2 / Real.pi * (2 * x) / x ^ 2
          rw [hmx, show 2 / Real.pi * (2 * x) = 4 / Real.pi * x by ring, sq,
            mul_div_assoc, show x / (x * x) = 1 * x / (x * x) by rw [one_mul],
            mul_div_mul_right _ _ hx0]
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlt)
        filter_upwards with m
        set x : ℝ := ((m + 1 : ℕ) : ℝ)
        have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
        have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
          abs_of_pos (show (0 : ℝ) < 2 / Real.pi by positivity),
          abs_of_pos (Real.log_pos (by linarith))]
        have hsub : |√(1 + x ^ 2) / x - 1| ≤ 1 / x ^ 2 := by
          have hge : 1 ≤ √(1 + x ^ 2) / x :=
            (one_le_div hx).mpr ((Real.sqrt_sq hx.le).symm.trans_le
              (Real.sqrt_le_sqrt (by linarith)))
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          have hle : √(1 + x ^ 2) ≤ x + 1 / x := by
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            have hx0 : x ≠ 0 := hx.ne'
            have : (x + 1 / x) ^ 2 = x ^ 2 + 2 + 1 / x ^ 2 := by
              rw [add_sq, one_div, inv_pow]; simp only [mul_assoc, mul_inv_cancel₀ hx0, mul_one]
              ring
            rw [this]; linarith [show (0 : ℝ) ≤ 1 / x ^ 2 by positivity]
          have := (div_le_div_iff_of_pos_right hx).mpr hle
          have hrew : (x + 1 / x) / x - 1 = 1 / x ^ 2 := by
            rw [add_div, div_self hx.ne', div_div, ← sq]; ring
          linarith
        have hlog : Real.log (2 * x) ≤ 2 * x :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        have hlog0 : 0 ≤ Real.log (2 * x) := (Real.log_pos (by linarith)).le
        calc |√(1 + x ^ 2) / x - 1| * (2 / Real.pi * Real.log (2 * x))
            ≤ (1 / x ^ 2) * (2 / Real.pi * (2 * x)) :=
              mul_le_mul hsub (mul_le_mul_of_nonneg_left hlog (by positivity))
                (by positivity) (by positivity)
          _ = 2 / Real.pi * (2 * x) / x ^ 2 := by ring
      have hcomb := ((hsq_rat.mul hrem_zero).add hdiff_sq).add hlog_diff
      simp only [mul_zero, add_zero] at hcomb
      refine hcomb.congr fun m => ?_
      set x : ℝ := ((m + 1 : ℕ) : ℝ)
      have hx : x ≠ 0 := by dsimp [x]; positivity
      dsimp [Ψ]; field_simp; ring
    have hconst_seq : Tendsto (fun m : ℕ => Ψ ((m + 1 : ℕ) : ℝ)) atTop (𝓝 (Ψ s)) :=
      tendsto_const_nhds.congr fun m => (hΨconst ((m + 1 : ℕ) : ℝ) (by positivity)).symm
    have hΨs : Ψ s = 0 := tendsto_nhds_unique hconst_seq hΨseq
    exact tendsto_const_nhds.congr' (by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx; rw [hΨconst x hx, hΨs])
  have hΨs : Ψ s = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx; exact (hΨconst x hx).symm)) hΨlim
  dsimp [Ψ] at hΨs
  have hsq : √(1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [eq_div_iff hsq]; linarith

private lemma digamma_reflection {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt (fun α : ℝ => Real.Gamma (w + α / 2) / Real.Gamma (1 - w + α / 2))
      (-(Real.pi / 2) * Real.Gamma w * Real.cos (Real.pi * w) /
        (Real.Gamma (1 - w) * Real.sin (Real.pi * w))) 0 := by
  have hw0 : 0 < w := hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have hdG : ∀ u : ℝ, 0 < u → HasDerivAt Real.Gamma (deriv Real.Gamma u) u := fun u hu =>
    (Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
  have hrefl : HasDerivAt (fun u : ℝ => Real.Gamma u * Real.Gamma (1 - u))
      (deriv Real.Gamma w * Real.Gamma (1 - w) - Real.Gamma w * deriv Real.Gamma (1 - w)) w := by
    have h2 : HasDerivAt (fun u : ℝ => Real.Gamma (1 - u)) (-deriv Real.Gamma (1 - w)) w := by
      have h0 := (hdG (1 - w) hw1).comp w ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id' w))
      exact h0.congr_deriv (by simp)
    exact ((hdG w hw0).mul h2).congr_deriv (by ring)
  have hsin_pos : 0 < Real.sin (Real.pi * w) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos, hw.2])
  have hrhs : HasDerivAt (fun u : ℝ => Real.pi / Real.sin (Real.pi * u))
      (-(Real.pi ^ 2) * Real.cos (Real.pi * w) / Real.sin (Real.pi * w) ^ 2) w := by
    have hs : HasDerivAt (fun u : ℝ => Real.sin (Real.pi * u))
        (Real.cos (Real.pi * w) * Real.pi) w := by
      simpa [mul_comm] using ((hasDerivAt_id' w).const_mul Real.pi).sin
    exact ((hasDerivAt_const w Real.pi).div hs hsin_pos.ne').congr_deriv (by ring)
  have hrefl_eq : deriv Real.Gamma w * Real.Gamma (1 - w) -
      Real.Gamma w * deriv Real.Gamma (1 - w) =
      -(Real.pi ^ 2) * Real.cos (Real.pi * w) / Real.sin (Real.pi * w) ^ 2 :=
    ((hrhs.congr_of_eventuallyEq
      (Eventually.of_forall fun u => Real.Gamma_mul_Gamma_one_sub u)).unique hrefl).symm
  have hGw : 0 < Real.Gamma w := Real.Gamma_pos_of_pos hw0
  have hG1w : 0 < Real.Gamma (1 - w) := Real.Gamma_pos_of_pos hw1
  have h1 : HasDerivAt (fun α : ℝ => Real.Gamma (w + α / 2)) (deriv Real.Gamma w / 2) 0 := by
    have hg : HasDerivAt (fun α : ℝ => w + α / 2) (1 / 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) w).add ((hasDerivAt_id' (0 : ℝ)).div_const 2)).congr_deriv
        (by ring)
    have hd0 : HasDerivAt Real.Gamma (deriv Real.Gamma w) (w + (0 : ℝ) / 2) := by
      simpa only [zero_div, add_zero] using hdG w hw0
    change HasDerivAt (Real.Gamma ∘ fun α : ℝ => w + α / 2) (deriv Real.Gamma w / 2) 0
    exact (HasDerivAt.comp (0 : ℝ) hd0 hg).congr_deriv (by ring)
  have h2 : HasDerivAt (fun α : ℝ => Real.Gamma (1 - w + α / 2))
      (deriv Real.Gamma (1 - w) / 2) 0 := by
    have hg : HasDerivAt (fun α : ℝ => 1 - w + α / 2) (1 / 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 - w)).add
        ((hasDerivAt_id' (0 : ℝ)).div_const 2)).congr_deriv (by ring)
    have hd0 : HasDerivAt Real.Gamma (deriv Real.Gamma (1 - w)) (1 - w + (0 : ℝ) / 2) := by
      simpa only [zero_div, add_zero] using hdG (1 - w) hw1
    change HasDerivAt (Real.Gamma ∘ fun α : ℝ => 1 - w + α / 2)
      (deriv Real.Gamma (1 - w) / 2) 0
    exact (HasDerivAt.comp (0 : ℝ) hd0 hg).congr_deriv (by ring)
  have hG10 : Real.Gamma (1 - w + (0 : ℝ) / 2) ≠ 0 := by simpa using hG1w.ne'
  refine (h1.div h2 hG10).congr_deriv ?_
  simp only [zero_div, add_zero]
  have hprod := Real.Gamma_mul_Gamma_one_sub w
  have hsin_ne : Real.sin (Real.pi * w) ≠ 0 := hsin_pos.ne'
  have hG1_ne : Real.Gamma (1 - w) ≠ 0 := hG1w.ne'
  have hnum : (deriv Real.Gamma w / 2 * Real.Gamma (1 - w) -
      Real.Gamma w * (deriv Real.Gamma (1 - w) / 2)) =
      -(Real.pi ^ 2) * Real.cos (Real.pi * w) / (2 * Real.sin (Real.pi * w) ^ 2) := by
    have : deriv Real.Gamma w / 2 * Real.Gamma (1 - w) -
        Real.Gamma w * (deriv Real.Gamma (1 - w) / 2) =
        (deriv Real.Gamma w * Real.Gamma (1 - w) -
          Real.Gamma w * deriv Real.Gamma (1 - w)) / 2 := by ring
    rw [this, hrefl_eq]; ring
  rw [hnum]
  have hpi_eq : Real.pi = Real.Gamma w * Real.Gamma (1 - w) * Real.sin (Real.pi * w) := by
    rw [hprod, div_mul_cancel₀ _ hsin_ne]
  have hpi2 : Real.pi ^ 2 =
      Real.pi * (Real.Gamma w * Real.Gamma (1 - w) * Real.sin (Real.pi * w)) := by
    rw [sq]; exact congrArg (Real.pi * ·) hpi_eq
  rw [hpi2]; field_simp

private lemma sinh_beta_integral {x α : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hα : -x < α) :
    ∫ θ in Ioi (0 : ℝ), Real.exp (-α * θ) * (Real.sinh θ) ^ (-x) =
      (2 : ℝ) ^ (x - 1) * Real.Gamma (1 - x) *
        (Real.Gamma ((x + α) / 2) / Real.Gamma (1 - x / 2 + α / 2)) := by
  let g (u : ℝ) : ℝ := u ^ ((x + α) / 2 - 1) * (1 - u) ^ (-x)
  let φ (θ : ℝ) : ℝ := Real.exp (-2 * θ)
  have hφd : ∀ θ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-2 * Real.exp (-2 * θ)) (Ioi 0) θ :=
    fun θ _ => by
      have h0 : HasDerivAt φ (-2 * Real.exp (-2 * θ)) θ :=
        (((hasDerivAt_id' θ).const_mul (-2 : ℝ)).exp).congr_deriv (by ring)
      exact h0.hasDerivWithinAt
  have hφinj : Set.InjOn φ (Ioi 0) := fun a _ b _ h => by
    have := Real.exp_injective h; linarith
  have hφimg : φ '' Ioi (0 : ℝ) = Ioo 0 1 := by
    ext u; simp only [φ, mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨-Real.log u / 2, ?_, ?_⟩
      · have := Real.log_neg hu0 hu1; linarith
      · rw [show -2 * (-Real.log u / 2) = Real.log u by ring, Real.exp_log hu0]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφd
    hφinj g
  rw [hφimg] at hchg
  have hpoint : ∀ θ : ℝ, 0 < θ →
      |-2 * Real.exp (-2 * θ)| • g (φ θ) =
        (2 : ℝ) ^ (1 - x) * (Real.exp (-α * θ) * (Real.sinh θ) ^ (-x)) := by
    intro θ hθ
    have he : 0 < Real.exp (-2 * θ) := Real.exp_pos _
    have h1e : 0 < 1 - Real.exp (-2 * θ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hsh : Real.sinh θ = (1 - Real.exp (-2 * θ)) / (2 * Real.exp (-θ)) := by
      rw [Real.sinh_eq]
      have : Real.exp (-2 * θ) = Real.exp (-θ) * Real.exp (-θ) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1' : Real.exp (-θ) * Real.exp θ = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2' : Real.exp (-θ) * Real.exp (-θ) = Real.exp (-2 * θ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hne : Real.exp (-θ) ≠ 0 := (Real.exp_pos _).ne'
      rw [eq_div_iff (mul_ne_zero two_ne_zero hne)]
      calc (Real.exp θ - Real.exp (-θ)) / 2 * (2 * Real.exp (-θ))
          = Real.exp (-θ) * Real.exp θ - Real.exp (-θ) * Real.exp (-θ) := by ring
        _ = 1 - Real.exp (-2 * θ) := by rw [h1', h2']
    have hshr : (Real.sinh θ) ^ (-x) =
        (2 : ℝ) ^ x * Real.exp (-x * θ) * (1 - Real.exp (-2 * θ)) ^ (-x) := by
      rw [hsh, Real.div_rpow h1e.le (by positivity), Real.mul_rpow zero_le_two (Real.exp_pos _).le,
        ← Real.exp_mul, div_eq_mul_inv, mul_inv, ← Real.rpow_neg zero_le_two, ← Real.exp_neg,
        neg_neg, show -(-θ * -x) = -x * θ by ring]; ring
    dsimp [g, φ]
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos he,
      ← Real.exp_mul, hshr]
    have hexp : (2 : ℝ) * (Real.exp (-2 * θ) * Real.exp (-2 * θ * ((x + α) / 2 - 1))) =
        (2 : ℝ) ^ (1 - x) * (Real.exp (-α * θ) * ((2 : ℝ) ^ x * Real.exp (-x * θ))) := by
      have h2 : (2 : ℝ) ^ (1 - x) * (2 : ℝ) ^ x = 2 := by
        rw [← Real.rpow_add two_pos]; simp
      have he' : Real.exp (-2 * θ) * Real.exp (-2 * θ * ((x + α) / 2 - 1)) =
          Real.exp (-α * θ) * Real.exp (-x * θ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [he']; linear_combination (Real.exp (-α * θ) * Real.exp (-x * θ)) * h2.symm
    linear_combination (1 - Real.exp (-2 * θ)) ^ (-x) * hexp
  have hlhs : ∫ u in Ioo (0 : ℝ) 1, g u =
      (2 : ℝ) ^ (1 - x) * ∫ θ in Ioi (0 : ℝ), Real.exp (-α * θ) * (Real.sinh θ) ^ (-x) := by
    rw [hchg, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun θ hθ => hpoint θ hθ
  have hbeta : ((∫ u in Ioo (0 : ℝ) 1, g u : ℝ) : ℂ) =
      Complex.betaIntegral (((x + α) / 2 : ℝ) : ℂ) (((1 - x : ℝ) : ℂ)) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine (integral_ofReal (𝕜 := ℂ) (f := g)).symm.trans
      (setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_)
    dsimp only [g]
    have h1 : ((u ^ ((x + α) / 2 - 1) : ℝ) : ℂ) = (u : ℂ) ^ ((((x + α) / 2 : ℝ) : ℂ) - 1) := by
      rw [Complex.ofReal_cpow hu.1.le]; push_cast; rfl
    have h2 : (((1 - u) ^ (-x) : ℝ) : ℂ) = (1 - (u : ℂ)) ^ ((((1 - x : ℝ) : ℂ)) - 1) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_cpow (sub_pos.mpr hu.2).le]; congr 1; push_cast; ring
    rw [← h1, ← h2, ← Complex.ofReal_mul]; rfl
  have hu_pos : 0 < (x + α) / 2 := by linarith
  have hv_pos : 0 < 1 - x := by linarith [hx.2]
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp [hu_pos]) (by simp [hv_pos]),
    ← Complex.ofReal_add, show (x + α) / 2 + (1 - x) = 1 - x / 2 + α / 2 by ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div] at hbeta
  have hbetaR : ∫ u in Ioo (0 : ℝ) 1, g u =
      Real.Gamma ((x + α) / 2) * Real.Gamma (1 - x) / Real.Gamma (1 - x / 2 + α / 2) :=
    Complex.ofReal_injective hbeta
  rw [hlhs] at hbetaR
  have h2 : (2 : ℝ) ^ (1 - x) * (2 : ℝ) ^ (x - 1) = 1 := by
    rw [← Real.rpow_add two_pos]; simp
  have := congrArg ((2 : ℝ) ^ (x - 1) * ·) hbetaR
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (x - 1)) ((2 : ℝ) ^ (1 - x)), h2, one_mul] at this
  rw [this]; ring

private lemma integrableOn_sinh_mellin {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {β : ℝ} (hβ : -x < β) :
    IntegrableOn (fun θ : ℝ => (1 + θ) * Real.exp (-β * θ) * (Real.sinh θ) ^ (-x)) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext θ; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun h => if h1 : θ < 1 then Or.inl ⟨h, h1⟩ else Or.inr (not_lt.mp h1),
      fun h => h.elim (fun h => h.1) (fun h => lt_of_lt_of_le zero_lt_one h)⟩
  have hsh_ge_θ : ∀ θ : ℝ, 0 < θ → θ ≤ Real.sinh θ := fun θ hθ => by
    have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Ici (0 : ℝ))
      Real.continuous_sinh.continuousOn
      (fun t _ => Real.differentiableAt_sinh.differentiableWithinAt)
      (fun t _ => by rw [Real.deriv_sinh]; exact Real.one_le_cosh t)
      (0 : ℝ) (mem_Ici.mpr (le_refl (0 : ℝ))) θ (mem_Ici.mpr hθ.le) hθ.le
    simpa only [Real.sinh_zero, sub_zero, one_mul] using hmvt
  have hsh_ge_exp : ∀ θ : ℝ, 1 ≤ θ → Real.exp θ / 4 ≤ Real.sinh θ := fun θ hθ => by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp θ :=
      (by linarith : (2 : ℝ) ≤ θ + 1).trans (Real.add_one_le_exp θ)
    linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun θ : ℝ => 2 * Real.exp (|β|) * θ ^ (-x)) (Ioo 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith [hx.2] : -1 < -x)).1.mono_set
        Ioo_subset_Ioc_self).const_mul _
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => ?_)
    · exact (((continuous_const.add continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
        (Real.continuous_sinh.continuousOn.rpow_const
          fun t ht => Or.inl (Real.sinh_pos_iff.mpr ht.1).ne')).aestronglyMeasurable
        measurableSet_Ioo
    · have hθ0 : 0 < θ := hθ.1
      have hsp : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ0
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : (Real.sinh θ) ^ (-x) ≤ θ ^ (-x) := by
        rw [Real.rpow_neg hsp.le, Real.rpow_neg hθ.1.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hθ.1 _)
          (Real.rpow_le_rpow hθ.1.le (hsh_ge_θ θ hθ.1) hx.1.le)
      have h2 : Real.exp (-β * θ) ≤ Real.exp (|β|) :=
        Real.exp_le_exp.mpr (by
          have := neg_le_abs β; nlinarith [hθ.1, hθ.2, abs_nonneg β])
      exact mul_le_mul (mul_le_mul (by linarith [hθ.2]) h2 (Real.exp_pos _).le zero_le_two)
        h1 (by positivity) (by positivity)
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    set η := (x + β) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    have hdom : IntegrableOn
        (fun θ : ℝ => (4 : ℝ) ^ x * (2 / η) * Real.exp (-η * θ)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul _
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun θ hθ => ?_)
    · exact (((continuous_const.add continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
        (Real.continuous_sinh.continuousOn.rpow_const fun t (ht : 1 < t) =>
          Or.inl (Real.sinh_pos_iff.mpr (lt_trans zero_lt_one ht)).ne')).aestronglyMeasurable
        measurableSet_Ioi
    · have hθ0 : 0 < θ := lt_trans zero_lt_one hθ
      have hsp : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ0
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : (Real.sinh θ) ^ (-x) ≤ (4 : ℝ) ^ x * Real.exp (-x * θ) := by
        rw [Real.rpow_neg hsp.le]
        have := inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (by positivity) (hsh_ge_exp θ hθ.le) hx.1.le)
        refine this.trans_eq ?_
        rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), inv_div, div_eq_mul_inv,
          ← Real.exp_mul, ← Real.exp_neg]; congr 2; ring
      have h2 : 1 + θ ≤ (2 / η) * Real.exp (η * θ) := by
        have := Real.add_one_le_exp (η * θ)
        have hθ1 : 1 < θ := hθ
        have hlin : (1 + θ) * (η / 2) ≤ η * θ := by nlinarith [hη, hθ1]
        have h3 := (le_div_iff₀ (show 0 < η / 2 by linarith)).mpr (by linarith :
          (1 + θ) * (η / 2) ≤ Real.exp (η * θ))
        exact h3.trans_eq (by field_simp)
      calc (1 + θ) * Real.exp (-β * θ) * (Real.sinh θ) ^ (-x)
          ≤ (2 / η) * Real.exp (η * θ) * Real.exp (-β * θ) *
              ((4 : ℝ) ^ x * Real.exp (-x * θ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) h1
              (by positivity) (by positivity)
        _ = (4 : ℝ) ^ x * (2 / η) * Real.exp (-η * θ) := by
            have : Real.exp (η * θ) * Real.exp (-β * θ) * Real.exp (-x * θ) =
                Real.exp (-η * θ) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [η]; ring
            rw [← this]; ring

private lemma arsinh_mellin {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∫ s in Ioi (0 : ℝ), s ^ (-x) * (Real.log (s + √(1 + s ^ 2)) / √(1 + s ^ 2)) =
      (2 : ℝ) ^ (x - 2) * Real.Gamma (1 - x) * Real.cos (Real.pi * x / 2) *
        Real.Gamma (x / 2) ^ 2 := by
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hsub : ∫ s in Ioi (0 : ℝ), s ^ (-x) * (Real.log (s + √(1 + s ^ 2)) / √(1 + s ^ 2)) =
      ∫ θ in Ioi (0 : ℝ), θ * (Real.sinh θ) ^ (-x) := by
    have hshd : ∀ θ ∈ Ioi (0 : ℝ), HasDerivWithinAt Real.sinh (Real.cosh θ) (Ioi 0) θ :=
      fun θ _ => Real.hasDerivAt_sinh θ |>.hasDerivWithinAt
    have hshinj : Set.InjOn Real.sinh (Ioi 0) :=
      (fun _ _ _ _ h => Real.sinh_injective h)
    have hshimg : Real.sinh '' Ioi (0 : ℝ) = Ioi 0 := by
      ext s; simp only [mem_image, mem_Ioi]
      refine ⟨?_, fun hs => ⟨Real.log (s + √(1 + s ^ 2)), ?_, ?_⟩⟩
      · rintro ⟨θ, hθ, rfl⟩; exact Real.sinh_pos_iff.mpr hθ
      · refine Real.log_pos ?_
        have : (1 : ℝ) ≤ √(1 + s ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
        linarith
      · have hp : 0 < s + √(1 + s ^ 2) := by positivity
        rw [Real.sinh_eq, Real.exp_log hp, Real.exp_neg, Real.exp_log hp]
        have hinv : (s + √(1 + s ^ 2))⁻¹ = √(1 + s ^ 2) - s := by
          rw [inv_eq_iff_eq_inv, inv_eq_one_div, eq_div_iff (by
            have : s < √(1 + s ^ 2) :=
              (Real.sqrt_sq hs.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith))
            linarith)]
          nlinarith [Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)]
        rw [hinv]; ring
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hshd
      hshinj (fun s => s ^ (-x) * (Real.log (s + √(1 + s ^ 2)) / √(1 + s ^ 2)))
    rw [hshimg] at hchg; rw [hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ (hθ : 0 < θ) => ?_
    have hcs : √(1 + Real.sinh θ ^ 2) = Real.cosh θ := by
      rw [← Real.sqrt_sq (Real.cosh_pos θ).le]
      congr 1; linarith [Real.cosh_sq_sub_sinh_sq θ]
    have hsc : Real.sinh θ + Real.cosh θ = Real.exp θ := by
      rw [Real.sinh_eq, Real.cosh_eq]; ring
    simp only [smul_eq_mul, abs_of_pos (Real.cosh_pos θ), hcs, hsc, Real.log_exp]
    have hcne : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
    field_simp
  rw [hsub]
  set ε : ℝ := x / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [hx.1]
  have hdom := integrableOn_sinh_mellin hx1 (β := -ε) (by dsimp [ε]; linarith [hx.1])
  have hint0 : IntegrableOn (fun θ : ℝ => Real.exp (-(0 : ℝ) * θ) * (Real.sinh θ) ^ (-x))
      (Ioi 0) := by
    refine (integrableOn_sinh_mellin hx1 (β := 0) (by linarith [hx.1])).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (Real.continuous_sinh.continuousOn.rpow_const
          fun t (ht : 0 < t) => Or.inl (Real.sinh_pos_iff.mpr ht).ne')).aestronglyMeasurable
        measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun θ (hθ : 0 < θ) => by
        have hsp : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
        simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, mul_one, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hsp _)]
        exact le_mul_of_one_le_left (by positivity) (by linarith))
  have hd1 : HasDerivAt
      (fun α : ℝ => ∫ θ in Ioi (0 : ℝ), Real.exp (-α * θ) * (Real.sinh θ) ^ (-x))
      (∫ θ in Ioi (0 : ℝ), -(θ * Real.exp (-(0 : ℝ) * θ)) * (Real.sinh θ) ^ (-x)) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun α (θ : ℝ) => Real.exp (-α * θ) * (Real.sinh θ) ^ (-x))
      (F' := fun α (θ : ℝ) => -(θ * Real.exp (-α * θ)) * (Real.sinh θ) ^ (-x))
      (Metric.ball_mem_nhds 0 hε)
      (Eventually.of_forall fun α =>
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (Real.continuous_sinh.continuousOn.rpow_const fun t (ht : 0 < t) =>
            Or.inl (Real.sinh_pos_iff.mpr ht).ne')).aestronglyMeasurable measurableSet_Ioi))
      hint0
      ((((continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).neg).continuousOn.mul
        (Real.continuous_sinh.continuousOn.rpow_const
          fun t (ht : 0 < t) => Or.inl (Real.sinh_pos_iff.mpr ht).ne')).aestronglyMeasurable
        measurableSet_Ioi)
      ?_ hdom ?_).2
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun θ (hθ : 0 < θ) α hα => ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hα
      have hsp : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_pos hθ,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hsp _)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith [hα.1]))
        (Real.exp_pos _).le (by linarith)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun θ _ α _ => ?_
      have h0 := ((((hasDerivAt_id' α).neg).mul_const θ).exp).mul_const ((Real.sinh θ) ^ (-x))
      exact h0.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hd1' : HasDerivAt
      (fun α : ℝ => ∫ θ in Ioi (0 : ℝ), Real.exp (-α * θ) * (Real.sinh θ) ^ (-x))
      (-(∫ θ in Ioi (0 : ℝ), θ * (Real.sinh θ) ^ (-x))) 0 := by
    refine hd1.congr_deriv ?_
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, neg_mul, integral_neg]
  have hd2 : HasDerivAt
      (fun α : ℝ => (2 : ℝ) ^ (x - 1) * Real.Gamma (1 - x) *
        (Real.Gamma (x / 2 + α / 2) / Real.Gamma (1 - x / 2 + α / 2)))
      ((2 : ℝ) ^ (x - 1) * Real.Gamma (1 - x) *
        (-(Real.pi / 2) * Real.Gamma (x / 2) * Real.cos (Real.pi * (x / 2)) /
          (Real.Gamma (1 - x / 2) * Real.sin (Real.pi * (x / 2))))) 0 :=
    (digamma_reflection ⟨by linarith [hx.1], by linarith [hx.2]⟩).const_mul _
  have hev : (fun α : ℝ => ∫ θ in Ioi (0 : ℝ), Real.exp (-α * θ) * (Real.sinh θ) ^ (-x)) =ᶠ[𝓝 0]
      fun α : ℝ => (2 : ℝ) ^ (x - 1) * Real.Gamma (1 - x) *
        (Real.Gamma (x / 2 + α / 2) / Real.Gamma (1 - x / 2 + α / 2)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with α hα
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hα
    rw [sinh_beta_integral hx1 (by dsimp [ε] at hα; linarith),
      show (x + α) / 2 = x / 2 + α / 2 by ring]
  have hEq := (hd1'.congr_of_eventuallyEq hev.symm).unique hd2
  have hrefl := Real.Gamma_mul_Gamma_one_sub (x / 2)
  have hsin : 0 < Real.sin (Real.pi * (x / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hx.1])
      (by nlinarith [Real.pi_pos, hx.2])
  have hG1 : 0 < Real.Gamma (1 - x / 2) := Real.Gamma_pos_of_pos (by linarith [hx.2])
  have hpi_div : Real.pi / (Real.Gamma (1 - x / 2) * Real.sin (Real.pi * (x / 2))) =
      Real.Gamma (x / 2) := by
    have : Real.Gamma (x / 2) * (Real.Gamma (1 - x / 2) * Real.sin (Real.pi * (x / 2))) =
        Real.pi := by
      rw [← mul_assoc, hrefl, div_mul_cancel₀ _ hsin.ne']
    exact (div_eq_iff (by positivity)).mpr this.symm
  have h2pow : (2 : ℝ) ^ (x - 1) / 2 = (2 : ℝ) ^ (x - 2) := by
    rw [show x - 1 = (x - 2) + 1 by ring, Real.rpow_add_one two_pos.ne', mul_div_cancel_right₀ _
      two_ne_zero]
  have hrhs : -((2 : ℝ) ^ (x - 1) * Real.Gamma (1 - x) *
      (-(Real.pi / 2) * Real.Gamma (x / 2) * Real.cos (Real.pi * (x / 2)) /
        (Real.Gamma (1 - x / 2) * Real.sin (Real.pi * (x / 2))))) =
      (2 : ℝ) ^ (x - 2) * Real.Gamma (1 - x) * Real.cos (Real.pi * x / 2) *
        Real.Gamma (x / 2) ^ 2 := by
    calc -((2 : ℝ) ^ (x - 1) * Real.Gamma (1 - x) *
          (-(Real.pi / 2) * Real.Gamma (x / 2) * Real.cos (Real.pi * (x / 2)) /
            (Real.Gamma (1 - x / 2) * Real.sin (Real.pi * (x / 2)))))
        = ((2 : ℝ) ^ (x - 1) / 2) * Real.Gamma (1 - x) * Real.cos (Real.pi * x / 2) *
            Real.Gamma (x / 2) *
            (Real.pi / (Real.Gamma (1 - x / 2) * Real.sin (Real.pi * (x / 2)))) := by
          rw [show Real.pi * (x / 2) = Real.pi * x / 2 by ring]; ring
      _ = (2 : ℝ) ^ (x - 2) * Real.Gamma (1 - x) * Real.cos (Real.pi * x / 2) *
            Real.Gamma (x / 2) ^ 2 := by
          rw [h2pow, hpi_div]; ring
  linarith

private lemma gamma_laplace_scale {x t : ℝ} (hx : x < 1) (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), s ^ (-x) * Real.exp (-s * t) = Real.Gamma (1 - x) * t ^ (x - 1) := by
  have h1x : 0 < 1 - x := by linarith
  have hG : Real.Gamma (1 - x) = ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((1 - x) - 1) :=
    Real.Gamma_eq_integral h1x
  have hc := MeasureTheory.integral_comp_mul_right_Ioi
    (fun u : ℝ => Real.exp (-u) * u ^ (-x)) 0 ht
  simp only [zero_mul, smul_eq_mul] at hc
  have hrew : ∫ s in Ioi (0 : ℝ), Real.exp (-(s * t)) * (s * t) ^ (-x) =
      t ^ (-x) * ∫ s in Ioi (0 : ℝ), s ^ (-x) * Real.exp (-s * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    rw [Real.mul_rpow hs.le ht.le, neg_mul]; ring
  rw [show (1 - x) - 1 = -x by ring] at hG
  rw [← hG, hrew] at hc
  have hm := congrArg (fun r : ℝ => t ^ x * r) hc
  rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul,
    ← mul_assoc, ← Real.rpow_neg_one t, ← Real.rpow_add ht,
    show x + -1 = x - 1 by ring, mul_comm] at hm
  exact hm

private lemma mellin_besselY_zero_real {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    contF1 0 (x : ℂ) + contF2 0 (x : ℂ) = OMA.S_mo_424317.besselYMellinFormula 0 (x : ℂ) := by
  have hint_t : IntegrableOn
      (fun t : ℝ => t ^ (x - 1) * OMA.S_mo_424317.besselY 0 t) (Ioi 0) := by
    have hsp : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h => if h1 : t ≤ 1 then Or.inl ⟨h, h1⟩ else Or.inr (not_le.mp h1),
        fun h => h.elim (fun h => h.1) (fun h => lt_trans zero_lt_one h)⟩
    have hi1 : IntegrableOn (fun t : ℝ => t ^ (x - 1) * OMA.S_mo_424317.besselY 0 t) (Ioo 0 1) := by
      have h0 : IntegrableOn (fun t : ℝ =>
          ((t : ℂ) ^ ((x : ℂ) - 1) * (OMA.S_mo_424317.besselY 0 t : ℂ)).re) (Ioo 0 1) :=
        Complex.reCLM.integrable_comp (integrableOn_mellin1 0 (z := (x : ℂ)) (by simp [hx.1]))
      refine h0.congr_fun (fun t ht => ?_) measurableSet_Ioo
      dsimp only
      have hc : (t : ℂ) ^ ((x : ℂ) - 1) = ((t ^ (x - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow ht.1.le]; push_cast; rfl
      rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hi2 : IntegrableOn (fun t : ℝ => t ^ (x - 1) * OMA.S_mo_424317.besselY 0 t) (Ioi 1) := by
      have h0 : IntegrableOn (fun t : ℝ =>
          ((t : ℂ) ^ ((x : ℂ) - 1) * (OMA.S_mo_424317.besselY 0 t : ℂ)).re) (Ioi 1) :=
        Complex.reCLM.integrable_comp
          (integrableOn_mellin2 0 (z := (x : ℂ)) (by simp; linarith [hx.2]))
      refine h0.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hc : (t : ℂ) ^ ((x : ℂ) - 1) = ((t ^ (x - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow ht0.le]; push_cast; rfl
      rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hsp]; exact (hi1.congr_set_ae Ioo_ae_eq_Ioc.symm).union hi2
  let Φ (p : ℝ × ℝ) : ℝ := p.1 ^ (-x) * Real.exp (-p.1 * p.2) * OMA.S_mo_424317.besselY 0 p.2
  have hΦint : IntegrableOn Φ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas : AEStronglyMeasurable Φ
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hc : ContinuousOn Φ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
        ((continuousOn_fst.rpow_const fun p hp => Or.inl (ne_of_gt hp.1)).mul
          (Real.continuous_exp.comp_continuousOn
            (continuousOn_fst.neg.mul continuousOn_snd))).mul
          ((continuousOn_besselY 0).comp continuousOn_snd fun _ hq => hq.2)
      exact hc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    refine (integrable_prod_iff' hmeas).mpr ⟨?_, ?_⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_
      have h1 : IntegrableOn (fun s : ℝ => s ^ (-x) * Real.exp (-s * t)) (Ioi 0) := by
        have hG := Real.GammaIntegral_convergent (by linarith [hx.2] : 0 < 1 - x)
        rw [show (1 - x) - 1 = -x by ring] at hG
        have := (MeasureTheory.integrableOn_Ioi_comp_mul_right_iff
          (fun u : ℝ => Real.exp (-u) * u ^ (-x)) 0 ht).mpr (by simpa using hG)
        have h2 : IntegrableOn
            (fun s : ℝ => t ^ x * (Real.exp (-(s * t)) * (s * t) ^ (-x))) (Ioi 0) :=
          this.const_mul (t ^ x)
        refine IntegrableOn.congr_fun h2 (fun s (hs : 0 < s) => ?_) measurableSet_Ioi
        rw [Real.mul_rpow hs.le ht.le, neg_mul]
        have : t ^ x * t ^ (-x) = 1 := by rw [← Real.rpow_add ht]; simp
        linear_combination s ^ (-x) * Real.exp (-(s * t)) * this
      exact h1.mul_const (OMA.S_mo_424317.besselY 0 t)
    · have heval : ∀ t ∈ Ioi (0 : ℝ),
          (∫ s in Ioi (0 : ℝ), ‖Φ (s, t)‖) =
            Real.Gamma (1 - x) * (t ^ (x - 1) * |OMA.S_mo_424317.besselY 0 t|) := by
        intro t (ht : 0 < t)
        have hcon : ∫ s in Ioi (0 : ℝ), ‖Φ (s, t)‖ =
            (∫ s in Ioi (0 : ℝ), s ^ (-x) * Real.exp (-s * t)) *
              |OMA.S_mo_424317.besselY 0 t| := by
          rw [← integral_mul_const]
          refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
          dsimp [Φ]
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _),
            abs_of_pos (Real.exp_pos _)]
        rw [hcon, gamma_laplace_scale (by linarith [hx.2]) ht, mul_assoc]
      exact IntegrableOn.congr_fun (hint_t.norm.const_mul (Real.Gamma (1 - x)))
        (fun t (ht : 0 < t) => by
          rw [heval t ht, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos ht _)]) measurableSet_Ioi
  have hfub : (∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), Φ (s, t)) =
      ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), Φ (s, t) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hΦint
    exact MeasureTheory.integral_integral_swap hΦint
  have hlhs : (∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), Φ (s, t)) =
      -(2 / Real.pi) * ((2 : ℝ) ^ (x - 2) * Real.Gamma (1 - x) *
        Real.cos (Real.pi * x / 2) * Real.Gamma (x / 2) ^ 2) := by
    have h1 : (∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), Φ (s, t)) =
        -(2 / Real.pi) * ∫ s in Ioi (0 : ℝ),
          s ^ (-x) * (Real.log (s + √(1 + s ^ 2)) / √(1 + s ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
      have hi : ∫ t in Ioi (0 : ℝ), Φ (s, t) = s ^ (-x) * lapY0 s := by
        dsimp [Φ, lapY0]; rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
      rw [hi, laplace_besselY_zero hs]; ring
    rw [h1, arsinh_mellin hx]
  have hrhs : (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), Φ (s, t)) =
      Real.Gamma (1 - x) * ∫ t in Ioi (0 : ℝ), t ^ (x - 1) * OMA.S_mo_424317.besselY 0 t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    dsimp [Φ]
    rw [integral_mul_const, gamma_laplace_scale (by linarith [hx.2]) ht, mul_assoc]
  rw [hlhs, hrhs] at hfub
  have hGne : Real.Gamma (1 - x) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hx.2])).ne'
  have hreal : ∫ t in Ioi (0 : ℝ), t ^ (x - 1) * OMA.S_mo_424317.besselY 0 t =
      -(1 / Real.pi) * (2 : ℝ) ^ (x - 1) * Real.cos (Real.pi * x / 2) *
        Real.Gamma (x / 2) ^ 2 := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (x - 2) = (2 : ℝ) ^ (x - 1) := by
      rw [mul_comm, ← Real.rpow_add_one two_pos.ne']; congr 1; ring
    apply mul_left_cancel₀ hGne
    rw [← hfub]
    linear_combination -(1 / Real.pi) * Real.Gamma (1 - x) *
      Real.cos (Real.pi * x / 2) * Real.Gamma (x / 2) ^ 2 * h2
  have hsplit : (∫ t in Ioi (0 : ℝ), t ^ (x - 1) * OMA.S_mo_424317.besselY 0 t) =
      (∫ t in Ioo (0 : ℝ) 1, t ^ (x - 1) * OMA.S_mo_424317.besselY 0 t) +
        ∫ t in Ioi (1 : ℝ), t ^ (x - 1) * OMA.S_mo_424317.besselY 0 t := by
    have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_t.mono_set Ioc_subset_Ioi_self) (hint_t.mono_set (Ioi_subset_Ioi zero_le_one)),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [contF1_eq_raw 0 (by simp [hx.1]), contF2_eq_raw 0 (by simp; linarith [hx.2])]
  have hc1 : rawF1 0 (x : ℂ) =
      ((∫ t in Ioo (0 : ℝ) 1, t ^ (x - 1) * OMA.S_mo_424317.besselY 0 t : ℝ) : ℂ) := by
    unfold rawF1
    refine (setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_).trans integral_ofReal
    have hp : (t : ℂ) ^ ((x : ℂ) - 1) = ((t ^ (x - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.1.le]; push_cast; rfl
    rw [hp, ← Complex.ofReal_mul]; rfl
  have hc2 : rawF2 0 (x : ℂ) =
      ((∫ t in Ioi (1 : ℝ), t ^ (x - 1) * OMA.S_mo_424317.besselY 0 t : ℝ) : ℂ) := by
    unfold rawF2
    refine (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans integral_ofReal
    have hp : (t : ℂ) ^ ((x : ℂ) - 1) = ((t ^ (x - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (lt_trans zero_lt_one ht).le]; push_cast; rfl
    rw [hp, ← Complex.ofReal_mul]; rfl
  rw [hc1, hc2, ← Complex.ofReal_add, ← hsplit, hreal]
  unfold OMA.S_mo_424317.besselYMellinFormula
  have h2c : (((2 : ℝ) ^ (x - 1) : ℝ) : ℂ) = (2 : ℂ) ^ ((x : ℂ) - 1) := by
    rw [Complex.ofReal_cpow zero_le_two]; push_cast; rfl
  simp only [Nat.cast_zero, add_zero, sub_zero, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one, h2c, Complex.ofReal_cos, Complex.ofReal_pow,
    ← Complex.Gamma_ofReal, Complex.ofReal_ofNat]
  rw [show (Real.pi : ℂ) * (x : ℂ) / 2 = (x : ℂ) * (Real.pi : ℂ) / 2 by ring]; ring

/-! ### Section 4: Identity theorem, `n = 1`, three-term induction, and main theorem -/

private lemma isPreconnected_compl_poles (n : ℕ) :
    IsPreconnected (OMA.S_mo_424317.besselYMellinPoles n)ᶜ := by
  have hpath : ∀ z ∈ (OMA.S_mo_424317.besselYMellinPoles n)ᶜ,
      JoinedIn (OMA.S_mo_424317.besselYMellinPoles n)ᶜ z Complex.I := by
    intro z hz
    let z₁ : ℂ := ⟨z.re, 1⟩
    have hseg : ∀ a b : ℂ,
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ (OMA.S_mo_424317.besselYMellinPoles n)ᶜ) →
        JoinedIn (OMA.S_mo_424317.besselYMellinPoles n)ᶜ a b := fun a b h =>
      ⟨{ toFun := fun t => (1 - (t.1 : ℂ)) * a + (t.1 : ℂ) * b
         continuous_toFun := by fun_prop
         source' := by simp
         target' := by simp }, fun t => h t.1 t.2.1 t.2.2⟩
    have hpim : ∀ w : ℂ, w.im ≠ 0 → w ∈ (OMA.S_mo_424317.besselYMellinPoles n)ᶜ :=
      fun w hw ⟨k, hk⟩ => hw (by rw [hk]; simp)
    by_cases hzim : 0 ≤ z.im
    · have hj1 : JoinedIn (OMA.S_mo_424317.besselYMellinPoles n)ᶜ z z₁ :=
        hseg z z₁ fun t ht0 ht1 => by
          rcases eq_or_lt_of_le ht0 with rfl | htp
          · simpa using hz
          · refine hpim _ ?_
            have : ((1 - (t : ℂ)) * z + (t : ℂ) * z₁).im = (1 - t) * z.im + t := by simp [z₁]
            rw [this]; nlinarith
      have hj2 : JoinedIn (OMA.S_mo_424317.besselYMellinPoles n)ᶜ z₁ Complex.I :=
        hseg z₁ Complex.I fun t _ _ => hpim _ (by simp [z₁])
      exact hj1.trans hj2
    · push Not at hzim
      let z₂ : ℂ := ⟨z.re, -1⟩
      let z₃ : ℂ := ⟨(n : ℝ) + 1, -1⟩
      let z₄ : ℂ := ⟨(n : ℝ) + 1, 1⟩
      have hj1 : JoinedIn (OMA.S_mo_424317.besselYMellinPoles n)ᶜ z z₂ :=
        hseg z z₂ fun t ht0 ht1 => by
          rcases eq_or_lt_of_le ht0 with rfl | htp
          · simpa using hz
          · refine hpim _ ?_
            have : ((1 - (t : ℂ)) * z + (t : ℂ) * z₂).im = (1 - t) * z.im - t := by
              simp [z₂]; ring
            rw [this]; nlinarith
      have hj2 : JoinedIn (OMA.S_mo_424317.besselYMellinPoles n)ᶜ z₂ z₃ :=
        hseg z₂ z₃ fun t _ _ => hpim _ (by simp [z₂, z₃]; linarith)
      have hj3 : JoinedIn (OMA.S_mo_424317.besselYMellinPoles n)ᶜ z₃ z₄ :=
        hseg z₃ z₄ fun t _ _ ⟨k, hk⟩ => by
          have hr := congrArg Complex.re hk
          simp [z₃, z₄] at hr
          linarith [Nat.cast_nonneg (α := ℝ) k]
      have hj4 : JoinedIn (OMA.S_mo_424317.besselYMellinPoles n)ᶜ z₄ Complex.I :=
        hseg z₄ Complex.I fun t _ _ => hpim _ (by simp [z₄])
      exact ((hj1.trans hj2).trans hj3).trans hj4
  have hpc : IsPathConnected (OMA.S_mo_424317.besselYMellinPoles n)ᶜ :=
    ⟨Complex.I, fun ⟨k, hk⟩ => by have := congrArg Complex.im hk; simp at this,
      fun {z} hz => (hpath z hz).symm⟩
  exact hpc.isConnected.isPreconnected

private lemma analyticOnNhd_formula (n : ℕ) :
    AnalyticOnNhd ℂ (OMA.S_mo_424317.besselYMellinFormula n)
      (OMA.S_mo_424317.besselYMellinPoles n)ᶜ := by
  have hopen := (isClosed_poles n).isOpen_compl
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hopen
  unfold OMA.S_mo_424317.besselYMellinFormula
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) ^ (w - 1)) z :=
    (differentiableAt_id.sub (differentiableAt_const 1)).const_cpow (Or.inl two_ne_zero)
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ => Complex.cos ((w - (n : ℂ)) * (Real.pi : ℂ) / 2)) z :=
    Complex.differentiableAt_cos.comp z
      (((differentiableAt_id.sub (differentiableAt_const (n : ℂ))).mul
        (differentiableAt_const (Real.pi : ℂ))).div_const 2)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((w + (n : ℂ)) / 2)) z :=
    (Complex.differentiableAt_Gamma _ fun m hm => hz ⟨n + m, by
      push_cast; linear_combination 2 * hm⟩).comp z
      ((differentiableAt_id.add (differentiableAt_const _)).div_const 2)
  have h4 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((w - (n : ℂ)) / 2)) z :=
    (Complex.differentiableAt_Gamma _ fun m hm => hz ⟨m, by
      linear_combination 2 * hm⟩).comp z
      ((differentiableAt_id.sub (differentiableAt_const _)).div_const 2)
  exact (((((differentiableAt_const _).mul h1).mul h2).mul h3).mul h4).differentiableWithinAt

private lemma eq_on_compl_poles_of_real_Ioo {n : ℕ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (OMA.S_mo_424317.besselYMellinPoles n)ᶜ)
    (hg : DifferentiableOn ℂ g (OMA.S_mo_424317.besselYMellinPoles n)ᶜ)
    {a b : ℝ} (hab : a < b)
    (hmid : (((a + b) / 2 : ℝ) : ℂ) ∉ OMA.S_mo_424317.besselYMellinPoles n)
    (heq : ∀ x ∈ Ioo a b, f (x : ℂ) = g (x : ℂ)) :
    ∀ z ∉ OMA.S_mo_424317.besselYMellinPoles n, f z = g z := by
  have hopen := (isClosed_poles n).isOpen_compl
  have hfa := hf.analyticOnNhd hopen
  have hga := hg.analyticOnNhd hopen
  set x₀ : ℝ := (a + b) / 2
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (x₀ : ℂ), f w = g w := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨O, hOo, hxO, hsub⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOo (x₀ : ℂ) hxO
    set δ := min (ε / 2) ((b - a) / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨((x₀ + δ : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩,
      heq (x₀ + δ) ⟨by dsimp [x₀]; linarith [min_le_right (ε / 2) ((b - a) / 4)],
        by dsimp [x₀]; linarith [min_le_right (ε / 2) ((b - a) / 4)]⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hδ]
      linarith [min_le_left (ε / 2) ((b - a) / 4)]
    · intro h; have := Complex.ofReal_injective h; linarith
  exact fun z hz => hfa.eqOn_of_preconnected_of_frequently_eq hga
    (isPreconnected_compl_poles n) hmid hfreq hz

private lemma mellin_besselY_zero :
    ∀ z ∉ OMA.S_mo_424317.besselYMellinPoles 0,
      contF1 0 z + contF2 0 z = OMA.S_mo_424317.besselYMellinFormula 0 z := by
  refine eq_on_compl_poles_of_real_Ioo
    ((differentiableOn_contF1 0).add (differentiable_contF2 0).differentiableOn)
    (analyticOnNhd_formula 0).differentiableOn (a := 0) (b := 1 / 2) (by norm_num) ?_
    (fun x hx => mellin_besselY_zero_real hx)
  rintro ⟨k, hk⟩
  have hr := congrArg Complex.re hk
  simp at hr; norm_num at hr
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma mellin_besselY_one_real {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) (3 / 2)) :
    contF1 1 (x : ℂ) + contF2 1 (x : ℂ) = OMA.S_mo_424317.besselYMellinFormula 1 (x : ℂ) := by
  have hx0 : x - 1 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let P (t : ℝ) : ℝ := -(t ^ (x - 1) * OMA.S_mo_424317.besselY 0 t)
  have hPder : ∀ t : ℝ, 0 < t → HasDerivAt P
      (t ^ (x - 1) * OMA.S_mo_424317.besselY 1 t -
        (x - 1) * (t ^ (x - 2) * OMA.S_mo_424317.besselY 0 t)) t := by
    intro t ht
    have h1 := (Real.hasDerivAt_rpow_const (p := x - 1) (Or.inl ht.ne')).mul
      (hasDerivAt_besselY_zero ht)
    exact h1.neg.congr_deriv (by rw [show x - 1 - 1 = x - 2 by ring]; ring)
  have hibp : ∀ a b : ℝ, 0 < a → a ≤ b →
      P b - P a = (∫ t in Ioc a b, t ^ (x - 1) * OMA.S_mo_424317.besselY 1 t) -
        (x - 1) * ∫ t in Ioc a b, t ^ (x - 2) * OMA.S_mo_424317.besselY 0 t := by
    intro a b ha hab
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (x - 1) * OMA.S_mo_424317.besselY 1 t)
        volume a b :=
      ((continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le ha ht.1).ne').mul
        ((continuousOn_besselY 1).mono fun t ht => lt_of_lt_of_le ha ht.1)
        ).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ (x - 2) * OMA.S_mo_424317.besselY 0 t)
        volume a b :=
      ((continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le ha ht.1).ne').mul
        ((continuousOn_besselY 0).mono fun t ht => lt_of_lt_of_le ha ht.1)
        ).intervalIntegrable_of_Icc hab
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hPder t (lt_of_lt_of_le ha ((Set.uIcc_of_le hab ▸ ht).1)))
      (h1.sub (h2.const_mul _))
    rw [intervalIntegral.integral_sub h1 (h2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab] at hftc
    exact hftc.symm
  have hP0 : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨K, hK0, hK⟩ := besselY0_global_bound
    set δ := x - 1
    have hδ : 0 < δ := hx0.1
    have hlt : Tendsto (fun a : ℝ => K * (1 + 2 / δ) * a ^ (δ / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_rpow_nhds_zero_of_pos (show 0 < δ / 2 by linarith)).mono_left
        nhdsWithin_le_nhds).const_mul (K * (1 + 2 / δ))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlt)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    dsimp [P]
    rw [abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha.1 _)]
    have hlog : 1 + |Real.log a| ≤ (1 + 2 / δ) * a ^ (-(δ / 2)) := by
      rw [abs_of_neg (Real.log_neg ha.1 ha.2)]
      have h1 := Real.add_one_le_exp (-(δ / 2) * Real.log a)
      rw [mul_comm, Real.exp_mul, Real.exp_log ha.1] at h1
      have h2 : -Real.log a ≤ 2 / δ * a ^ (-(δ / 2)) :=
        ((le_div_iff₀ (show 0 < δ / 2 by linarith)).mpr
          (show (-Real.log a) * (δ / 2) ≤ a ^ (-(δ / 2)) by linarith)).trans_eq (by field_simp)
      have h3 : (1 : ℝ) ≤ a ^ (-(δ / 2)) := by
        rw [Real.rpow_neg ha.1.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos ha.1 _)).mpr
          (Real.rpow_le_one ha.1.le ha.2.le (by linarith))
      linarith
    calc a ^ δ * |OMA.S_mo_424317.besselY 0 a|
        ≤ a ^ δ * (K * ((1 + 2 / δ) * a ^ (-(δ / 2)))) :=
          mul_le_mul_of_nonneg_left
            ((hK a ha.1).trans (mul_le_mul_of_nonneg_left hlog hK0.le))
            (Real.rpow_nonneg ha.1.le _)
      _ = K * (1 + 2 / δ) * a ^ (δ / 2) := by
          have : a ^ δ * a ^ (-(δ / 2)) = a ^ (δ / 2) := by
            rw [← Real.rpow_add ha.1]; congr 1; ring
          rw [← this]; ring
  have hPinf : Tendsto P atTop (𝓝 0) := by
    obtain ⟨M, _, hM⟩ := besselY_large_bound 0
    have hlt : Tendsto (fun R : ℝ => M * R ^ (x - 3 / 2)) atTop (𝓝 0) := by
      have hr0 : Tendsto (fun R : ℝ => R ^ (-(3 / 2 - x))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith [hx.2] : 0 < 3 / 2 - x)
      simpa only [neg_sub, mul_zero] using hr0.const_mul M
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlt)
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    dsimp [P]
    rw [abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR0 _)]
    calc R ^ (x - 1) * |OMA.S_mo_424317.besselY 0 R|
        ≤ R ^ (x - 1) * (M * R ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hM R hR).1 (by positivity)
      _ = M * R ^ (x - 3 / 2) := by
          rw [mul_left_comm, ← Real.rpow_add hR0]; congr 2; ring
  have hF1_eq : contF1 1 (x : ℂ) =
      (P 1 : ℂ) + ((x - 1 : ℝ) : ℂ) * contF1 0 (((x - 1 : ℝ) : ℂ)) := by
    rw [contF1_eq_raw 1 (by simp [hx.1]), contF1_eq_raw 0 (by simp [hx0.1])]
    have hlimA : Tendsto (fun a : ℝ =>
        ∫ t in Ioc a 1, (t : ℂ) ^ ((x : ℂ) - 1) * (OMA.S_mo_424317.besselY 1 t : ℂ))
        (𝓝[>] 0) (𝓝 (rawF1 1 (x : ℂ))) := by
      exact tendsto_setIntegral_Ioc_Ioo (integrableOn_mellin1 1 (by simp [hx.1]))
    have hlimB : Tendsto (fun a : ℝ =>
        ∫ t in Ioc a 1, (t : ℂ) ^ (((x - 1 : ℝ) : ℂ) - 1) *
          (OMA.S_mo_424317.besselY 0 t : ℂ))
        (𝓝[>] 0) (𝓝 (rawF1 0 (((x - 1 : ℝ) : ℂ)))) := by
      exact tendsto_setIntegral_Ioc_Ioo (integrableOn_mellin1 0 (by simp [hx0.1]))
    have hlhs : Tendsto (fun a : ℝ => ((P 1 - P a : ℝ) : ℂ) +
        ((x - 1 : ℝ) : ℂ) * ∫ t in Ioc a 1, (t : ℂ) ^ (((x - 1 : ℝ) : ℂ) - 1) *
          (OMA.S_mo_424317.besselY 0 t : ℂ)) (𝓝[>] 0)
        (𝓝 ((P 1 : ℂ) + ((x - 1 : ℝ) : ℂ) * rawF1 0 (((x - 1 : ℝ) : ℂ)))) := by
      have hp : Tendsto (fun a : ℝ => ((P 1 - P a : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (P 1 : ℂ)) := by
        simpa only [Function.comp_def, sub_zero] using
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := P 1)).sub hP0))
      exact hp.add (hlimB.const_mul _)
    refine tendsto_nhds_unique (hlimA.congr' ?_) hlhs
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    have hC := congrArg (fun r : ℝ => (r : ℂ)) (hibp a 1 ha.1 ha.2.le)
    have hc1 : ((∫ t in Ioc a 1, t ^ (x - 1) * OMA.S_mo_424317.besselY 1 t : ℝ) : ℂ) =
        ∫ t in Ioc a 1, (t : ℂ) ^ ((x : ℂ) - 1) * (OMA.S_mo_424317.besselY 1 t : ℂ) := by
      refine (integral_ofReal (𝕜 := ℂ)
        (f := fun t : ℝ => t ^ (x - 1) * OMA.S_mo_424317.besselY 1 t)).symm.trans
        (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
      have hp : (t : ℂ) ^ ((x : ℂ) - 1) = ((t ^ (x - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (lt_trans ha.1 ht.1).le]; push_cast; rfl
      rw [hp, ← Complex.ofReal_mul]; rfl
    have hc2 : ((∫ t in Ioc a 1, t ^ (x - 2) * OMA.S_mo_424317.besselY 0 t : ℝ) : ℂ) =
        ∫ t in Ioc a 1, (t : ℂ) ^ (((x - 1 : ℝ) : ℂ) - 1) *
          (OMA.S_mo_424317.besselY 0 t : ℂ) := by
      refine (integral_ofReal (𝕜 := ℂ)
        (f := fun t : ℝ => t ^ (x - 2) * OMA.S_mo_424317.besselY 0 t)).symm.trans
        (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
      have hp : (t : ℂ) ^ (((x - 1 : ℝ) : ℂ) - 1) = ((t ^ (x - 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (lt_trans ha.1 ht.1).le]; congr 1; push_cast; ring
      rw [hp, ← Complex.ofReal_mul]; rfl
    push_cast [hc1, hc2] at hC ⊢; linear_combination -hC
  have hF2_eq : contF2 1 (x : ℂ) =
      -(P 1 : ℂ) + ((x - 1 : ℝ) : ℂ) * contF2 0 (((x - 1 : ℝ) : ℂ)) := by
    rw [contF2_eq_raw 0 (by simp; linarith [hx0.2])]
    have hlimA := tendsto_contF2 1 (z := (x : ℂ)) (by simp; linarith [hx.2])
    have hlimB : Tendsto (fun R : ℝ =>
        ∫ t in Ioc (1 : ℝ) R, (t : ℂ) ^ (((x - 1 : ℝ) : ℂ) - 1) *
          (OMA.S_mo_424317.besselY 0 t : ℂ))
        atTop (𝓝 (rawF2 0 (((x - 1 : ℝ) : ℂ)))) := by
      refine (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
        (integrableOn_mellin2 0 (by simp; linarith [hx0.2])) tendsto_id).congr' ?_
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
      exact intervalIntegral.integral_of_le hR
    have hlhs : Tendsto (fun R : ℝ => ((P R - P 1 : ℝ) : ℂ) +
        ((x - 1 : ℝ) : ℂ) * ∫ t in Ioc (1 : ℝ) R, (t : ℂ) ^ (((x - 1 : ℝ) : ℂ) - 1) *
          (OMA.S_mo_424317.besselY 0 t : ℂ)) atTop
        (𝓝 (-(P 1 : ℂ) + ((x - 1 : ℝ) : ℂ) * rawF2 0 (((x - 1 : ℝ) : ℂ)))) := by
      have hp : Tendsto (fun R : ℝ => ((P R - P 1 : ℝ) : ℂ)) atTop (𝓝 (-(P 1 : ℂ))) := by
        simpa only [Function.comp_def, zero_sub, Complex.ofReal_neg] using
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (hPinf.sub (tendsto_const_nhds (x := P 1))))
      exact hp.add (hlimB.const_mul _)
    refine tendsto_nhds_unique (hlimA.congr' ?_) hlhs
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR
    have hC := congrArg (fun r : ℝ => (r : ℂ)) (hibp 1 R zero_lt_one hR)
    have hc1 : ((∫ t in Ioc (1 : ℝ) R, t ^ (x - 1) * OMA.S_mo_424317.besselY 1 t : ℝ) : ℂ) =
        ∫ t in Ioc (1 : ℝ) R, (t : ℂ) ^ ((x : ℂ) - 1) * (OMA.S_mo_424317.besselY 1 t : ℂ) := by
      refine (integral_ofReal (𝕜 := ℂ)
        (f := fun t : ℝ => t ^ (x - 1) * OMA.S_mo_424317.besselY 1 t)).symm.trans
        (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
      have hp : (t : ℂ) ^ ((x : ℂ) - 1) = ((t ^ (x - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (lt_trans zero_lt_one ht.1).le]; push_cast; rfl
      rw [hp, ← Complex.ofReal_mul]; rfl
    have hc2 : ((∫ t in Ioc (1 : ℝ) R, t ^ (x - 2) * OMA.S_mo_424317.besselY 0 t : ℝ) : ℂ) =
        ∫ t in Ioc (1 : ℝ) R, (t : ℂ) ^ (((x - 1 : ℝ) : ℂ) - 1) *
          (OMA.S_mo_424317.besselY 0 t : ℂ) := by
      refine (integral_ofReal (𝕜 := ℂ)
        (f := fun t : ℝ => t ^ (x - 2) * OMA.S_mo_424317.besselY 0 t)).symm.trans
        (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
      have hp : (t : ℂ) ^ (((x - 1 : ℝ) : ℂ) - 1) = ((t ^ (x - 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (lt_trans zero_lt_one ht.1).le]; congr 1; push_cast; ring
      rw [hp, ← Complex.ofReal_mul]; rfl
    push_cast [hc1, hc2] at hC ⊢; linear_combination -hC
  rw [hF1_eq, hF2_eq, show (P 1 : ℂ) + ((x - 1 : ℝ) : ℂ) * contF1 0 (((x - 1 : ℝ) : ℂ)) +
    (-(P 1 : ℂ) + ((x - 1 : ℝ) : ℂ) * contF2 0 (((x - 1 : ℝ) : ℂ))) =
    ((x - 1 : ℝ) : ℂ) * (contF1 0 (((x - 1 : ℝ) : ℂ)) + contF2 0 (((x - 1 : ℝ) : ℂ))) by ring,
    mellin_besselY_zero_real hx0]
  unfold OMA.S_mo_424317.besselYMellinFormula
  have hw : (((x - 1 : ℝ) : ℂ)) / 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [hx0.1]
  have hG : Complex.Gamma (((x : ℂ) + 1) / 2) =
      (((x - 1 : ℝ) : ℂ) / 2) * Complex.Gamma ((((x - 1 : ℝ) : ℂ)) / 2) := by
    rw [show ((x : ℂ) + 1) / 2 = (((x - 1 : ℝ) : ℂ)) / 2 + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hw]
  have h2p : (2 : ℂ) ^ ((x : ℂ) - 1) = 2 * (2 : ℂ) ^ ((((x - 1 : ℝ) : ℂ)) - 1) := by
    rw [mul_comm, ← cpow_add_one_ne two_ne_zero]; congr 1; push_cast; ring
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
  rw [hG, h2p, show ((x : ℂ) - 1) = (((x - 1 : ℝ) : ℂ)) by push_cast; rfl]; ring

private lemma mellin_besselY_one :
    ∀ z ∉ OMA.S_mo_424317.besselYMellinPoles 1,
      contF1 1 z + contF2 1 z = OMA.S_mo_424317.besselYMellinFormula 1 z := by
  refine eq_on_compl_poles_of_real_Ioo
    ((differentiableOn_contF1 1).add (differentiable_contF2 1).differentiableOn)
    (analyticOnNhd_formula 1).differentiableOn (a := 1) (b := 3 / 2) (by norm_num) ?_
    (fun x hx => mellin_besselY_one_real hx)
  rintro ⟨k, hk⟩
  have hr := congrArg Complex.re hk
  simp at hr; norm_num at hr
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma formula_recurrence {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∉ OMA.S_mo_424317.besselYMellinPoles (n + 1)) :
    2 * (n : ℂ) * OMA.S_mo_424317.besselYMellinFormula n (z - 1) -
      OMA.S_mo_424317.besselYMellinFormula (n - 1) z =
      OMA.S_mo_424317.besselYMellinFormula (n + 1) z := by
  unfold OMA.S_mo_424317.besselYMellinFormula
  have hnc : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hnc1 : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
  rw [hnc, hnc1]
  set α : ℂ := (z - (n : ℂ)) * (Real.pi : ℂ) / 2
  have hc1 : Complex.cos ((z - 1 - (n : ℂ)) * (Real.pi : ℂ) / 2) = Complex.sin α := by
    rw [show (z - 1 - (n : ℂ)) * (Real.pi : ℂ) / 2 = α - (Real.pi : ℂ) / 2 by
      dsimp [α]; ring, Complex.cos_sub_pi_div_two]
  have hc2 : Complex.cos ((z - ((n : ℂ) - 1)) * (Real.pi : ℂ) / 2) = -Complex.sin α := by
    rw [show (z - ((n : ℂ) - 1)) * (Real.pi : ℂ) / 2 = α + (Real.pi : ℂ) / 2 by
      dsimp [α]; ring, Complex.cos_add_pi_div_two]
  have hc3 : Complex.cos ((z - ((n : ℂ) + 1)) * (Real.pi : ℂ) / 2) = Complex.sin α := by
    rw [show (z - ((n : ℂ) + 1)) * (Real.pi : ℂ) / 2 = α - (Real.pi : ℂ) / 2 by
      dsimp [α]; ring, Complex.cos_sub_pi_div_two]
  rw [hc1, hc2, hc3]
  set u : ℂ := (z + (n : ℂ) - 1) / 2
  set v : ℂ := (z - (n : ℂ) - 1) / 2
  have hu0 : u ≠ 0 := fun h => hz ⟨n, by push_cast; dsimp [u] at h; linear_combination 2 * h⟩
  have hv0 : v ≠ 0 := fun h => hz ⟨0, by push_cast; dsimp [v] at h; linear_combination 2 * h⟩
  have hGu : Complex.Gamma ((z + ((n : ℂ) + 1)) / 2) = u * Complex.Gamma u := by
    rw [show (z + ((n : ℂ) + 1)) / 2 = u + 1 by dsimp [u]; ring, Complex.Gamma_add_one _ hu0]
  have hGv : Complex.Gamma ((z - ((n : ℂ) - 1)) / 2) = v * Complex.Gamma v := by
    rw [show (z - ((n : ℂ) - 1)) / 2 = v + 1 by dsimp [v]; ring, Complex.Gamma_add_one _ hv0]
  have h2p : (2 : ℂ) ^ (z - 1) = 2 * (2 : ℂ) ^ (z - 1 - 1) := by
    rw [mul_comm, ← cpow_add_one_ne two_ne_zero]; congr 1; ring
  rw [show (z - 1 + (n : ℂ)) / 2 = u by dsimp [u]; ring,
    show (z - 1 - (n : ℂ)) / 2 = v by dsimp [v]; ring,
    show (z + ((n : ℂ) - 1)) / 2 = u by dsimp [u]; ring,
    show (z - ((n : ℂ) + 1)) / 2 = v by dsimp [v]; ring, hGu, hGv, h2p]
  have huv : (n : ℂ) + v = u := by dsimp [u, v]; ring
  linear_combination (-(2 / (Real.pi : ℂ)) * (2 : ℂ) ^ (z - 1 - 1) * Complex.sin α *
    Complex.Gamma u * Complex.Gamma v) * huv

private lemma sub_one_not_pole {n : ℕ} {z : ℂ}
    (hz : z ∉ OMA.S_mo_424317.besselYMellinPoles (n + 1)) :
    z - 1 ∉ OMA.S_mo_424317.besselYMellinPoles n := by
  rintro ⟨k, hk⟩
  exact hz ⟨k, by push_cast; linear_combination hk⟩

private lemma not_pole_pred {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∉ OMA.S_mo_424317.besselYMellinPoles (n + 1)) :
    z ∉ OMA.S_mo_424317.besselYMellinPoles (n - 1) := by
  rintro ⟨k, hk⟩
  exact hz ⟨k + 1, by rw [Nat.cast_sub hn] at hk; push_cast; linear_combination hk⟩

private lemma mellin_besselY_all :
    ∀ n : ℕ, ∀ z ∉ OMA.S_mo_424317.besselYMellinPoles n,
      contF1 n z + contF2 n z = OMA.S_mo_424317.besselYMellinFormula n z
  | 0 => mellin_besselY_zero
  | 1 => mellin_besselY_one
  | m + 2 => by
    set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    have ih1 := mellin_besselY_all n
    have ih0 := mellin_besselY_all m
    have hF1_rec : ∀ z ∉ OMA.S_mo_424317.besselYMellinPoles (n + 1),
        contF1 (n + 1) z = 2 * (n : ℂ) * contF1 n (z - 1) - contF1 m z := by
      refine eq_on_compl_poles_of_real_Ioo (differentiableOn_contF1 (n + 1))
        (fun z hz => (((differentiableOn_contF1 n (z - 1) (sub_one_not_pole hz)).comp z
          ((differentiableAt_id.sub (differentiableAt_const 1)).differentiableWithinAt)
          (fun w hw => sub_one_not_pole hw)).const_mul (2 * (n : ℂ))).sub
          ((differentiableOn_contF1 m).mono (fun w hw => by
            simpa [n] using not_pole_pred hn hw) z hz))
        (a := ((n + 1 : ℕ) : ℝ)) (b := ((n + 2 : ℕ) : ℝ)) (by push_cast; linarith) ?_ ?_
      · rintro ⟨k, hk⟩
        have hr := congrArg Complex.re hk
        simp at hr; linarith [Nat.cast_nonneg (α := ℝ) k]
      · intro x hx
        have hxn1 : ((n + 1 : ℕ) : ℝ) < x := hx.1
        have hxn : (n : ℝ) < x - 1 := by push_cast at hxn1; linarith
        have hxm : (m : ℝ) < x := by dsimp [n] at hxn1; push_cast at hxn1; linarith
        rw [contF1_eq_raw (n + 1) (by push_cast at hxn1 ⊢; simpa using hxn1),
          contF1_eq_raw n (by simp [hxn]),
          contF1_eq_raw m (by simp [hxm])]
        unfold rawF1
        have hcon : ∫ t in Ioo (0 : ℝ) 1,
            (t : ℂ) ^ ((x : ℂ) - 1) * (OMA.S_mo_424317.besselY (n + 1) t : ℂ) =
            ∫ t in Ioo (0 : ℝ) 1,
              (2 * (n : ℂ) * ((t : ℂ) ^ ((x : ℂ) - 1 - 1) *
                (OMA.S_mo_424317.besselY n t : ℂ)) -
                (t : ℂ) ^ ((x : ℂ) - 1) * (OMA.S_mo_424317.besselY m t : ℂ)) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hrec := besselY_recurrence hn ht.1
          have hnm : n - 1 = m := rfl
          rw [hnm] at hrec; rw [hrec]
          have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
          have hp : (t : ℂ) ^ ((x : ℂ) - 1) = (t : ℂ) ^ ((x : ℂ) - 1 - 1) * (t : ℂ) := by
            rw [← cpow_add_one_ne htC]; congr 1; ring
          push_cast; rw [hp]; field_simp
        rw [hcon, integral_sub ((integrableOn_mellin1 n (by simp [hxn])).const_mul _)
          (integrableOn_mellin1 m (by simp [hxm])), integral_const_mul]
    have hF2_rec : ∀ z : ℂ,
        contF2 (n + 1) z = 2 * (n : ℂ) * contF2 n (z - 1) - contF2 m z := by
      have ha : AnalyticOnNhd ℂ (contF2 (n + 1)) univ :=
        (differentiable_contF2 (n + 1)).differentiableOn.analyticOnNhd isOpen_univ
      have hb : AnalyticOnNhd ℂ
          (fun w => 2 * (n : ℂ) * contF2 n (w - 1) - contF2 m w) univ :=
        ((((differentiable_contF2 n).comp (differentiable_id.sub
          (differentiable_const 1))).const_mul (2 * (n : ℂ))).sub
          (differentiable_contF2 m)).differentiableOn.analyticOnNhd isOpen_univ
      have hev : contF2 (n + 1) =ᶠ[𝓝 (0 : ℂ)]
          fun w => 2 * (n : ℂ) * contF2 n (w - 1) - contF2 m w := by
        filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
          (show (0 : ℂ).re < 1 / 2 by simp)] with w (hw : w.re < 1 / 2)
        have hw1 : (w - 1).re < 1 / 2 := by simp; linarith
        rw [contF2_eq_raw (n + 1) hw, contF2_eq_raw n hw1, contF2_eq_raw m hw]
        unfold rawF2
        have hcon : ∫ t in Ioi (1 : ℝ),
            (t : ℂ) ^ (w - 1) * (OMA.S_mo_424317.besselY (n + 1) t : ℂ) =
            ∫ t in Ioi (1 : ℝ),
              (2 * (n : ℂ) * ((t : ℂ) ^ (w - 1 - 1) * (OMA.S_mo_424317.besselY n t : ℂ)) -
                (t : ℂ) ^ (w - 1) * (OMA.S_mo_424317.besselY m t : ℂ)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := lt_trans zero_lt_one ht
          have hrec := besselY_recurrence hn ht0
          have hnm : n - 1 = m := rfl
          rw [hnm] at hrec; rw [hrec]
          have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
          have hp : (t : ℂ) ^ (w - 1) = (t : ℂ) ^ (w - 1 - 1) * (t : ℂ) := by
            rw [← cpow_add_one_ne htC]; congr 1; ring
          push_cast; rw [hp]; field_simp
        rw [hcon, integral_sub ((integrableOn_mellin2 n hw1).const_mul _)
          (integrableOn_mellin2 m hw), integral_const_mul]
      have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (0 : ℂ),
          contF2 (n + 1) w = 2 * (n : ℂ) * contF2 n (w - 1) - contF2 m w :=
        (hev.filter_mono nhdsWithin_le_nhds).frequently
      exact fun z => ha.eqOn_of_preconnected_of_frequently_eq hb isPreconnected_univ
        (mem_univ 0) hfreq (mem_univ z)
    intro z hz
    have h0z : z ∉ OMA.S_mo_424317.besselYMellinPoles m := not_pole_pred hn hz
    rw [hF1_rec z hz, hF2_rec z,
      show 2 * (n : ℂ) * contF1 n (z - 1) - contF1 m z +
        (2 * (n : ℂ) * contF2 n (z - 1) - contF2 m z) =
        2 * (n : ℂ) * (contF1 n (z - 1) + contF2 n (z - 1)) -
          (contF1 m z + contF2 m z) by ring,
      ih1 (z - 1) (sub_one_not_pole hz), ih0 z h0z]
    exact formula_recurrence hn hz

end Mathoverflow424317

theorem OMA.solution : type_of% @OMA.S_mo_424317.main := fun n _ =>
  ⟨Mathoverflow424317.contF1 n, Mathoverflow424317.contF2 n,
   Mathoverflow424317.differentiableOn_contF1 n,
   Mathoverflow424317.meromorphicAt_contF1 n,
   fun _ hz => Mathoverflow424317.contF1_eq_raw n hz,
   Mathoverflow424317.differentiable_contF2 n,
   fun _ hz => Mathoverflow424317.tendsto_contF2 n hz,
   Mathoverflow424317.mellin_besselY_all n⟩
