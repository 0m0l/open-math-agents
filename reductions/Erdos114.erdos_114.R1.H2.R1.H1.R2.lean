import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1 (uniform circle transfer, n at least 28)

Follows the proof of Proposition prop:uniform-circle-transfer in Zhang (arXiv:2611.12830).
Let 2 delta be the diameter of the critical values of q, x = 1/n, tau0 = 1/(128 n^2),
q0 = 739/800, and xi = exp(i t) on the unit circle.

The split factors out the shared input prop:new-mass (eq:circle-gap-28) as a certificate:
a Mobius boundary family F_xi (monic, degree n, critical values M_xi(v) = v/(1 - xi v)),
its averaged line deficit D, and E = sum over k at least 1 of the energies E_k.
- H1 (prop:new-mass, eq:circle-gap-28, lem:exterior-coefficients with k = 1,
  lem:affine-second-coefficient): if the lemniscate length of q is at least that of
  z^n - 1, then such a certificate exists with E + mean D below 739/1000, E nonnegative,
  and, when delta is below 1/9, E at least (4/3)((1/2)(7/15 - sqrt(n/pi) delta) - 1/16).
- H2 (Step 1, small diameters, lem:curvature256): delta at most tau0. This regime uses
  the short-arc normalization and the curvature bound, not prop:new-mass.
- H3 (Step 1 large diameters and Step 2 intermediate diameters): for delta above tau0
  no certificate exists. Scaling the line-deficit hypothesis to F_xi and Jensen give
  mean D at least (4/5) delta^x. If delta is at least q0^n this is at least 739/1000.
  Otherwise E + mean D is at least the concave g_n(delta), whose endpoint values on
  the interval from tau0 to q0^n exceed 739/1000. H3 uses no lemniscate length and no flow.
The main theorem: case on small diameters (H2); otherwise argue by contradiction with H1
and H3.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2

open Polynomial MeasureTheory Set

/-- prop:new-mass in the form eq:circle-gap-28, with the k = 1 coefficient bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    Erdos114.lemniscateLength (X ^ n - 1) ≤ Erdos114.lemniscateLength q →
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
      E + (1 / (2 * Real.pi)) * ∫ t in Set.Ioo 0 (2 * Real.pi), D t < 739 / 1000 ∧
      ∀ d : ℝ, (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧
          ‖q.eval x - q.eval y‖ = d) →
        (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y → ‖q.eval x - q.eval y‖ ≤ d) →
        d < 2 / 9 →
        (4 / 3 : ℝ) * ((1 / 2) * (7 / 15 - Real.sqrt (n / Real.pi) * (d / 2)) - 1 / 16) ≤ E

/-- Small diameters: all critical values within distance 1/(64 n^2) (Step 1, lem:curvature256). -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧ ‖F.eval x - F.eval y‖ = 2) →
      (∀ x y : ℂ, F.derivative.IsRoot x → F.derivative.IsRoot y → ‖F.eval x - F.eval y‖ ≤ 2) →
      ∀ w₀ : ℂ, ∀ ψ : ℝ, (4 : ℝ) / 5 <
        (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
            (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
        ‖q.eval x - q.eval y‖ ≤ 1 / (64 * (n : ℝ) ^ 2)) →
      Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Diameters above 1/(64 n^2): the certificate of H1 cannot exist (Steps 1 and 2). -/
def H3 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧ ‖F.eval x - F.eval y‖ = 2) →
      (∀ x y : ℂ, F.derivative.IsRoot x → F.derivative.IsRoot y → ‖F.eval x - F.eval y‖ ≤ 2) →
      ∀ w₀ : ℂ, ∀ ψ : ℝ, (4 : ℝ) / 5 <
        (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
            (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧
        1 / (64 * (n : ℝ) ^ 2) < ‖q.eval x - q.eval y‖) →
    ∀ (F : ℝ → ℂ[X]) (D : ℝ → ℝ) (E : ℝ),
      (∀ t : ℝ, D t = (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * (F t).eval (Complex.exp ((θ : ℂ) *
          Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ))) →
      0 ≤ E →
      (∀ t : ℝ, (∀ x : ℂ, q.derivative.IsRoot x →
          Complex.exp ((t : ℂ) * Complex.I) * q.eval x ≠ 1) →
        (F t).Monic ∧ (F t).natDegree = n ∧ ∀ x : ℂ, q.derivative.IsRoot x →
          ∃ y : ℂ, (F t).derivative.IsRoot y ∧
            (F t).eval y = q.eval x / (1 - Complex.exp ((t : ℂ) * Complex.I) * q.eval x)) →
      IntegrableOn D (Set.Ioo 0 (2 * Real.pi)) →
      E + (1 / (2 * Real.pi)) * ∫ t in Set.Ioo 0 (2 * Real.pi), D t < 739 / 1000 →
      (∀ d : ℝ, (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧
          ‖q.eval x - q.eval y‖ = d) →
        (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y → ‖q.eval x - q.eval y‖ ≤ d) →
        d < 2 / 9 →
        (4 / 3 : ℝ) * ((1 / 2) * (7 / 15 - Real.sqrt (n / Real.pi) * (d / 2)) - 1 / 16) ≤ E) →
      False

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn hdef q hq hdq hunit hmulti
  by_cases hS : ∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ 1 / (64 * (n : ℝ) ^ 2)
  · exact h2 n hn hdef q hq hdq hunit hmulti hS
  · have hM : ∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧
        1 / (64 * (n : ℝ) ^ 2) < ‖q.eval x - q.eval y‖ := by
      by_contra hc
      apply hS
      intro x y hx hy
      by_contra hxy
      exact hc ⟨x, y, hx, hy, lt_of_not_ge hxy⟩
    by_contra hcon
    have hle : Erdos114.lemniscateLength (X ^ n - 1) ≤ Erdos114.lemniscateLength q :=
      (lt_of_not_ge hcon).le
    obtain ⟨F, D, E, hD, hE, hF, hint, hlt, hEd⟩ := h1 n hn q hq hdq hunit hmulti hle
    exact h3 n hn hdef q hq hdq hunit hM F D E hD hE hF hint hlt hEd

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2
