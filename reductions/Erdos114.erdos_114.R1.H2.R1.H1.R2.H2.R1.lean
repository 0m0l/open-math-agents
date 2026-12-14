import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2 (small critical-value diameters).

Follows Step 1 of the proof of Proposition prop:uniform-circle-transfer in Zhang
(arXiv:2611.12830). Put x = 1/n and tau0 = 1/(128 n^2). The critical values of q lie on the
unit circle and have diameter 2 delta at most 1/(64 n^2), so delta is at most tau0.

- H1 (finite length): the lemniscate of a monic nonconstant polynomial has finite
  one-dimensional Hausdorff measure. This makes the real form of the length comparison
  in H2 meaningful.
- H2 (lem:short-arc-normalization with lem:curvature256): rotate a farthest pair of critical
  values of q to exp(+-i gamma) and put tau = tan(gamma/2), so 0 < tau and tau is at most tau0.
  Straightening the arc gives a centered monic F of degree n whose critical values are real,
  lie in [-1, 1] and include both endpoints, with q equal (up to target rotation and source
  translation, which keep the lemniscate length) to 1 + 2 i tau F_{i tau}((2 i tau)^(-x) z).
  Then eq:curvature256 bounds the line deficit of F along the real axis:
  Delta(F, R) - (2 tau)^(-x) (length(z^n - 1) - length(q)) is at most
  64 n^2 tau + 8 n^(3/2) tau^(1 - x).

The main theorem applies the line-deficit hypothesis to F with target line R (w0 = 0,
psi = 0), so Delta(F, R) > 4/5. For n at least 28 the error term is at most 5/8 < 4/5,
because 128 n^2 is at most 2^n. Hence length(q) < length(z^n - 1) in the real form, and
H1 turns this into the inequality of lengths.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1

open Polynomial MeasureTheory Set

/-- Finite length of the lemniscate of a monic nonconstant polynomial. -/
def H1 : Prop :=
  ∀ p : ℂ[X], p.Monic → 1 ≤ p.natDegree → Erdos114.lemniscateLength p ≠ ⊤

/-- Short-arc normalization and the curvature bound eq:curvature256 for small diameters. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ 1 / (64 * (n : ℝ) ^ 2)) →
    ∃ (τ : ℝ) (F : ℂ[X]), 0 < τ ∧ τ ≤ 1 / (128 * (n : ℝ) ^ 2) ∧
      F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
      (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) ∧
      (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
      ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) -
        (2 * τ) ^ (-(1 / (n : ℝ))) * ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
          (Erdos114.lemniscateLength q).toReal) ≤
        64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ))

lemma pow_bound (n : ℕ) (hn : 28 ≤ n) : 128 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show 2 ^ (m + 1) = 2 ^ m * 2 from pow_succ 2 m]
    nlinarith [ih, Nat.mul_le_mul hm hm]

lemma err_bound (n : ℕ) (hn : 28 ≤ n) (τ : ℝ) (hτ : 0 < τ)
    (hτ0 : τ ≤ 1 / (128 * (n : ℝ) ^ 2)) :
    64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) ≤ 5 / 8 := by
  have hn' : (28 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hτ0pos : (0 : ℝ) < 1 / (128 * (n : ℝ) ^ 2) := by positivity
  have h2pow : (128 : ℝ) * (n : ℝ) ^ 2 ≤ 2 ^ n := by exact_mod_cast pow_bound n hn
  have hhalf : ((1 : ℝ) / 2) ^ n ≤ 1 / (128 * (n : ℝ) ^ 2) := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) h2pow
  have hτ0x : (1 : ℝ) / 2 ≤ (1 / (128 * (n : ℝ) ^ 2)) ^ (1 / (n : ℝ)) := by
    have h := Real.rpow_le_rpow (by positivity) hhalf (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    rw [one_div (n : ℝ)] at h ⊢
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by omega)] at h
  have hx1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnpos]
    linarith
  have hpow1 : τ ^ (1 - 1 / (n : ℝ)) ≤ 2 * (1 / (128 * (n : ℝ) ^ 2)) := by
    calc τ ^ (1 - 1 / (n : ℝ)) ≤ (1 / (128 * (n : ℝ) ^ 2)) ^ (1 - 1 / (n : ℝ)) :=
          Real.rpow_le_rpow hτ.le hτ0 (by linarith)
      _ = (1 / (128 * (n : ℝ) ^ 2)) / (1 / (128 * (n : ℝ) ^ 2)) ^ (1 / (n : ℝ)) := by
          rw [Real.rpow_sub hτ0pos, Real.rpow_one]
      _ ≤ (1 / (128 * (n : ℝ) ^ 2)) / (1 / 2) := by gcongr
      _ = 2 * (1 / (128 * (n : ℝ) ^ 2)) := by ring
  have hn32 : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by linarith)
      (show (3 : ℝ) / 2 ≤ 2 by norm_num)
    rw [Real.rpow_two] at h
    exact h
  have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have e1 : 64 * (n : ℝ) ^ 2 * τ ≤ 1 / 2 := by
    calc 64 * (n : ℝ) ^ 2 * τ ≤ 64 * (n : ℝ) ^ 2 * (1 / (128 * (n : ℝ) ^ 2)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  have e2 : 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) ≤ 1 / 8 := by
    calc 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ))
        ≤ 8 * (n : ℝ) ^ 2 * (2 * (1 / (128 * (n : ℝ) ^ 2))) := by gcongr
      _ = 1 / 8 := by field_simp; ring
  linarith

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 n hn hdef q hq hdq hunit hmulti hsmall
  obtain ⟨τ, F, hτ, hτ0, hFm, hFd, hFc, hFre, ⟨a, ha, hFa⟩, ⟨b, hb, hFb⟩, hineq⟩ :=
    h2 n hn q hq hdq hunit hmulti hsmall
  have hdiam : ∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧
      ‖F.eval x - F.eval y‖ = 2 := ⟨a, b, ha, hb, by rw [hFa, hFb]; norm_num⟩
  have hle : ∀ x y : ℂ, F.derivative.IsRoot x → F.derivative.IsRoot y →
      ‖F.eval x - F.eval y‖ ≤ 2 := by
    intro x y hx hy
    obtain ⟨hxi, hxr⟩ := hFre x hx
    obtain ⟨hyi, hyr⟩ := hFre y hy
    have hxy : F.eval x - F.eval y = (((F.eval x).re - (F.eval y).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hxi, hyi]
    rw [hxy, Complex.norm_real, Real.norm_eq_abs]
    have hx' := abs_le.mp hxr
    have hy' := abs_le.mp hyr
    rw [abs_le]
    constructor <;> linarith
  have hΔ := hdef F hFm hFd hFc hdiam hle 0 0
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
    sub_zero] at hΔ
  have herr := err_bound n hn τ hτ hτ0
  have hc : 0 < (2 * τ) ^ (-(1 / (n : ℝ))) := Real.rpow_pos_of_pos (by linarith) _
  have hAB : (Erdos114.lemniscateLength q).toReal <
      (Erdos114.lemniscateLength (X ^ n - 1)).toReal := by
    by_contra hneg'
    have hneg := not_lt.mp hneg'
    have hprod := mul_nonneg hc.le (sub_nonneg.mpr hneg)
    rw [mul_sub] at hprod hineq
    linarith
  by_cases htop : Erdos114.lemniscateLength (X ^ n - 1) = ⊤
  · rw [htop]
    exact le_top
  · have hqfin := h1 q hq (by omega)
    exact (ENNReal.toReal_le_toReal hqfin htop).mp hAB.le

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1
