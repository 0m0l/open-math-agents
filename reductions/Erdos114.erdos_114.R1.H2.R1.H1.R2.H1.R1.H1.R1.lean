import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H1.R1.H1 (analytic core of prop:new-mass and the
lower bound for y = abs h_n(q)).

Follows Zhang (arXiv:2611.12830). Put x = 1/n and b = (1 - x)/2. For a monic q of degree n,
the exterior coefficient h_n of the centered translate of q (lem:exterior-parseval) is the
coefficient of 1/z in the Laurent expansion at infinity of q(z)^b (q'(z)/n)^(1/2), with the
branches normalized at infinity. Indeed, substitute w = phi(z) = q(z)^(1/n) in
h_n = (2 pi i)^(-1) times the contour integral of w^(n-1) sqrt(f'(w)); then
phi^(n-1) sqrt(phi') = q^b (q'/n)^(1/2). Write the integrand as
z^(n-1) (q(z)/z^n)^b (q'(z)/(n z^(n-1)))^(1/2), with principal powers. Both ratios lie in the
open disk of radius 1 about 1 when abs z is larger than the sum S of the abs values of the
lower coefficients of q. So the integral over the circle of radius R = S + 2 (the sum of the
abs values of all coefficients, plus 1) is 2 pi i h_n. Thus Y below is abs h_n.
- H1 (lem:mobius-deformation, lem:circle-line-limit, prop:new-mass, lem:exterior-coefficients
  with k = 1): the boundary Mobius family F and its line deficit D exist, and
  length(q) + 2 pi b^2 Y^2 + mean D is at most U_n. This uses E_1 at least 2 pi b^2 Y^2 and
  E_k nonnegative for k at least 2.
- H2 (lem:affine-second-coefficient, cor:universal-length-bound, lem:exterior-parseval): when
  the critical values have diameter d below 2/9, Y is at least b sqrt(1 - (d/2)^2) - (d/2) H
  with H^2 = -Gamma(-x)/Gamma(b)^2. After a rotation the critical values lie in the disk of
  center c = sqrt(1 - (d/2)^2) and radius d/2; then h_n(q) = b c + (d/2) h_n(Q) for a centered
  monic Q with critical values in the closed unit disk, and abs h_n(Q) is at most H.
The main theorem takes E = 2 pi b^2 Y^2 and y = Y.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1

open Polynomial MeasureTheory Set

/-- Mobius family, line deficit, and the mass bound with the k = 1 energy 2 pi b^2 abs(h_n)^2. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    ∃ (F : ℝ → ℂ[X]) (D : ℝ → ℝ),
      (∀ t : ℝ, D t = (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * (F t).eval (Complex.exp ((θ : ℂ) *
          Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ))) ∧
      (∀ t : ℝ, (∀ x : ℂ, q.derivative.IsRoot x →
          Complex.exp ((t : ℂ) * Complex.I) * q.eval x ≠ 1) →
        (F t).Monic ∧ (F t).natDegree = n ∧ ∀ x : ℂ, q.derivative.IsRoot x →
          ∃ y : ℂ, (F t).derivative.IsRoot y ∧
            (F t).eval y = q.eval x / (1 - Complex.exp ((t : ℂ) * Complex.I) * q.eval x)) ∧
      IntegrableOn D (Set.Ioo 0 (2 * Real.pi)) ∧
      Erdos114.lemniscateLength q ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
        Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 -
        2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2) ^ 2 * (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
          (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
          (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
          (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1)‖ / (2 * Real.pi)) ^ 2 -
        (1 / (2 * Real.pi)) * ∫ t in Set.Ioo 0 (2 * Real.pi), D t)

/-- For critical value diameter d below 2/9: abs h_n(q) is at least b sqrt(1 - (d/2)^2) - (d/2) H. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    ∀ d : ℝ, (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧
        ‖q.eval x - q.eval y‖ = d) →
      (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y → ‖q.eval x - q.eval y‖ ≤ d) →
      d < 2 / 9 →
      (1 - 1 / (n : ℝ)) / 2 * Real.sqrt (1 - (d / 2) ^ 2) - d / 2 *
          Real.sqrt (-(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2))
        ≤ ‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
          (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
          (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
          (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1)‖ / (2 * Real.pi)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 n hn q hq hdq hunit hmulti
  obtain ⟨F, D, hD, hF, hint, hlen⟩ := h1 n hn q hq hdq hunit hmulti
  refine ⟨F, D, _, hD, ?_, hF, hint, hlen, ?_⟩
  · positivity
  · intro d hd1 hd2 hd3
    exact ⟨_, by positivity, h2 n hn q hq hdq hunit d hd1 hd2 hd3, le_rfl⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1
