import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2 (universal bound on the
degree-n exterior coefficient for monic polynomials with critical values in the closed unit disk).

Let n >= 28 and let Q be a monic polynomial of degree n whose critical values all lie in the
closed unit disk. Put y = norm(hInt n Q) / (2 pi) and g = Gamma(-1/n) / Gamma((1 - 1/n)/2)^2.
- H1 (lem:exterior-parseval, Kuznetsova-Tkachev): the exterior conformal map f_Q gives
  2 pi (1 + y^2) <= lemniscateLength Q.
- H2 (cor:universal-length-bound): lemniscateLength Q <= 2 pi - 2 pi g.

Combining H1 and H2 gives 2 pi (1 + y^2) <= 2 pi - 2 pi g, hence y^2 <= -g and y <= sqrt(-g).
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Set

/-- Exterior Parseval lower bound on lemniscate length via the degree-n exterior coefficient. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    ENNReal.ofReal (2 * Real.pi * (1 + (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi)) ^ 2)) ≤
    Erdos114.lemniscateLength Q

/-- Universal upper bound on lemniscate length for monic polynomials with critical values in the closed unit disk. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
      Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn Q hQ hdQ hcrit
  have hlow := h1 n hn Q hQ hdQ hcrit
  have hhigh := h2 n hn Q hQ hdQ hcrit
  have hle : ENNReal.ofReal (2 * Real.pi * (1 + (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi)) ^ 2)) ≤
      ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
        Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) :=
    le_trans hlow hhigh
  set y : ℝ := ‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi)
  set g : ℝ := Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hy_nonneg : 0 ≤ y := div_nonneg (norm_nonneg _) h2pi_pos.le
  have ha_pos : 0 < 2 * Real.pi * (1 + y ^ 2) := by positivity
  have hreal : 2 * Real.pi * (1 + y ^ 2) ≤ 2 * Real.pi - 2 * Real.pi * g := by
    have hb_nonneg : 0 ≤ 2 * Real.pi - 2 * Real.pi * g := by
      by_contra hb_neg
      push Not at hb_neg
      have hzero : ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * g) = 0 :=
        ENNReal.ofReal_of_nonpos hb_neg.le
      have hpos : (0 : ENNReal) < ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2)) :=
        ENNReal.ofReal_pos.mpr ha_pos
      have hle' : ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2)) ≤
          ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * g) := by
        simpa [y, g, mul_div_assoc] using hle
      rw [hzero] at hle'
      exact not_lt_of_ge hle' hpos
    have hle' : ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2)) ≤
        ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * g) := by
      simpa [y, g, mul_div_assoc] using hle
    exact (ENNReal.ofReal_le_ofReal_iff hb_nonneg).mp hle'
  have hy_sq : y ^ 2 ≤ -g := by
    have hmul : 2 * Real.pi * y ^ 2 ≤ 2 * Real.pi * (-g) := by linarith
    exact le_of_mul_le_mul_left hmul h2pi_pos
  have hsqrt : Real.sqrt (y ^ 2) ≤ Real.sqrt (-g) := Real.sqrt_le_sqrt hy_sq
  rwa [Real.sqrt_sq hy_nonneg] at hsqrt

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1
