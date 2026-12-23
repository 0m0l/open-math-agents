import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H1 (prop:new-mass with the k = 1 coefficient bound)

Follows Zhang (arXiv:2611.12830), Proposition prop:new-mass and the proof of
prop:uniform-circle-transfer. Put x = 1/n, b = (1 - x)/2, the constant
U_n = 2 pi - 2 pi Gamma(-x)/Gamma(b)^2 of eq:universal-constant, the squared constant
H^2 = -Gamma(-x)/Gamma(b)^2 of rem:exterior-constant-normalizations, and the model length
J(x) = 2^x B(1/2, x/2) of z^n - 1.
- H1 (analytic core: lem:mobius-deformation, lem:circle-line-limit, prop:new-mass,
  lem:exterior-coefficients with k = 1, lem:affine-second-coefficient,
  cor:universal-length-bound): for every monic q of degree n at least 28 with critical
  values on the unit circle (not all equal), the boundary Mobius family F, its line
  deficit D and E = sum over k at least 1 of the energies E_k satisfy
  length(q) + E + mean D at most U_n, E nonnegative, and, for diameter d below 2/9,
  E at least 2 pi b^2 y^2 with y = abs h_n(q) at least b sqrt(1 - (d/2)^2) - (d/2) H.
- H2 (model length): the lemniscate of z^n - 1 has length at least J(1/n).
- H3 (gamma numerics, eq:beta-gap and eq:exterior-constant-normalizations): for n at
  least 28, J is positive, U_n - J is below 739/1000, and H^2 is at most n/pi.
The main theorem combines them; the d below 2/9 bound uses only b at least 27/56,
sqrt(1 - (d/2)^2) at least 392/405, pi above 3 and y^2 at least y/2 - 1/16.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1

open Polynomial MeasureTheory Set

private lemma key (n : ℕ) (hn : 28 ≤ n) (d E y g : ℝ) (hd0 : 0 ≤ d) (hd : d < 2 / 9)
    (hg : g ≤ n / Real.pi)
    (hyl : (1 - 1 / (n : ℝ)) / 2 * Real.sqrt (1 - (d / 2) ^ 2) - d / 2 * Real.sqrt g ≤ y)
    (hyE : 2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2) ^ 2 * y ^ 2 ≤ E) :
    (4 / 3 : ℝ) * ((1 / 2) * (7 / 15 - Real.sqrt (n / Real.pi) * (d / 2)) - 1 / 16) ≤ E := by
  have hnr : (28 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 / (n : ℝ) ≤ 1 / 28 := one_div_le_one_div_of_le (by norm_num) hnr
  have hb1 : (27 / 56 : ℝ) ≤ (1 - 1 / (n : ℝ)) / 2 := by linarith
  have hc : (392 / 405 : ℝ) ≤ Real.sqrt (1 - (d / 2) ^ 2) := by
    have h1 : Real.sqrt ((392 / 405 : ℝ) ^ 2) ≤ Real.sqrt (1 - (d / 2) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hs : Real.sqrt g ≤ Real.sqrt (n / Real.pi) := Real.sqrt_le_sqrt hg
  have hbc : (7 / 15 : ℝ) ≤ (1 - 1 / (n : ℝ)) / 2 * Real.sqrt (1 - (d / 2) ^ 2) := by
    have := mul_le_mul hb1 hc (by norm_num) (by linarith)
    linarith
  have hyl' : 7 / 15 - Real.sqrt (n / Real.pi) * (d / 2) ≤ y := by
    have : d / 2 * Real.sqrt g ≤ d / 2 * Real.sqrt (n / Real.pi) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    linarith
  have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hbb := mul_le_mul hb1 hb1 (by norm_num) (by linarith)
  have hpb := mul_le_mul_of_nonneg_right hpi (sq_nonneg ((1 - 1 / (n : ℝ)) / 2))
  have hb2 : (4 / 3 : ℝ) ≤ 2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2) ^ 2 := by nlinarith
  have hy2 : (4 / 3 : ℝ) * y ^ 2 ≤ 2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2) ^ 2 * y ^ 2 :=
    mul_le_mul_of_nonneg_right hb2 (sq_nonneg y)
  nlinarith [sq_nonneg (y - 1 / 4)]

/-- prop:new-mass with explicit U_n, and the k = 1 bound through h_n (analytic core). -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    ∃ (F : ℝ → ℂ[X]) (D : ℝ → ℝ) (E : ℝ),
      (∀ t : ℝ, D t = (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * (F t).eval (Complex.exp ((θ : ℂ) *
          Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ))) ∧
      0 ≤ E ∧
      (∀ t : ℝ, (∀ x : ℂ, q.derivative.IsRoot x →
          Complex.exp ((t : ℂ) * Complex.I) * q.eval x ≠ 1) →
        (F t).Monic ∧ (F t).natDegree = n ∧ ∀ x : ℂ, q.derivative.IsRoot x →
          ∃ y : ℂ, (F t).derivative.IsRoot y ∧
            (F t).eval y = q.eval x / (1 - Complex.exp ((t : ℂ) * Complex.I) * q.eval x)) ∧
      IntegrableOn D (Set.Ioo 0 (2 * Real.pi)) ∧
      Erdos114.lemniscateLength q ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
        Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 - E -
        (1 / (2 * Real.pi)) * ∫ t in Set.Ioo 0 (2 * Real.pi), D t) ∧
      ∀ d : ℝ, (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧
          ‖q.eval x - q.eval y‖ = d) →
        (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y → ‖q.eval x - q.eval y‖ ≤ d) →
        d < 2 / 9 →
        ∃ y : ℝ, 0 ≤ y ∧
          (1 - 1 / (n : ℝ)) / 2 * Real.sqrt (1 - (d / 2) ^ 2) - d / 2 *
            Real.sqrt (-(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2))
            ≤ y ∧
          2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2) ^ 2 * y ^ 2 ≤ E

/-- The lemniscate of z^n - 1 has length at least 2^(1/n) B(1/2, 1/(2n)). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ENNReal.ofReal (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
      Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Gamma numerics for n at least 28: J positive, U_n - J below 739/1000, H^2 at most n/pi. -/
def H3 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
    0 < 2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
      Real.Gamma ((1 + 1 / (n : ℝ)) / 2) ∧
    2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 -
      2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2) < 739 / 1000 ∧
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ n / Real.pi

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 h3 n hn q hq hdq hunit hmulti hle
  obtain ⟨F, D, E, hD, hE, hF, hint, hlen, hy⟩ := h1 n hn q hq hdq hunit hmulti
  obtain ⟨hJ, hUJ, hH⟩ := h3 n hn
  refine ⟨F, D, E, hD, hE, hF, hint, ?_, ?_⟩
  · have hc := (h2 n (by omega)).trans (hle.trans hlen)
    rw [ENNReal.ofReal_le_ofReal_iff'] at hc
    rcases hc with hc | hc <;> linarith
  · intro d hd1 hd2 hd3
    obtain ⟨y, -, hyl, hyE⟩ := hy d hd1 hd2 hd3
    have hd0 : 0 ≤ d := by
      obtain ⟨a, c, -, -, hac⟩ := hd1
      rw [← hac]
      exact norm_nonneg _
    exact key n hn d E y _ hd0 hd3 hH hyl hyE

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1
