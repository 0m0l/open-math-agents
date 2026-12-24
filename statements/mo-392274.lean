import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Explicit scattering eigenfunctions, weak (distributional) eigenvalue equation,
and scattering-matrix unitarity for the 1D Schrödinger operator with a
rectangular potential barrier (MathOverflow 392274):
  H = -(hbar^2 / (2 m)) d^2/dx^2 + V_0 * 1_{[-a, a]}(x).

For every hbar > 0, m > 0, a > 0, V_0 in R, and energy E > 0 (covering all
three regimes E > V_0, E = V_0, and 0 < E < V_0 with k = sqrt(2 m E) / hbar),
we prove the existence of transmission and reflection amplitudes t, r in C
and left- and right-incident scattering eigenfunctions psi_+, psi_- : R -> C
such that:
1. Both psi_+ and psi_- are C^1 on all of R (matching value and first
   derivative across x = +-a) and satisfy the classical ODE
   -(hbar^2 / (2 m)) psi''(x) + V(x) psi(x) = E psi(x) for every x != +-a.
2. Asymptotically, psi_+(x) = e^{ikx} + r e^{-ikx} on (-infty, -a) and
   t e^{ikx} on (a, infty), and symmetrically psi_-(x) = psi_+(-x).
3. Both psi_+ and psi_- are weak (distributional) eigenfunctions of H against
   every C_c^2(R; C) test function: integral psi (H phi) = E integral psi phi,
   with the interface terms at +-a cancelling identically.
4. The scattering matrix [[t, r], [r, t]] is unitary: |t|^2 + |r|^2 = 1 and
   t * conj(r) + r * conj(t) = 0, and the free limit V_0 = 0 recovers t = 1,
   r = 0, and psi_+(x) = e^{ikx}.
5. For V_0 >= 0, H is strictly positive on every nonzero C_c^2(R; C) function
   (ruling out bound states with E <= 0).

Note: this formalizes the explicit scattering eigenfunction family, its
rigorous weak-solution (rigged-space) formulation, and scattering-matrix
unitarity; it does not formalize the full L^2(R) Plancherel/completeness
theorem for the generalized Fourier transform.
-/

namespace OMA.S_mo_392274

open MeasureTheory Complex

noncomputable def barrierPotential (a V₀ x : ℝ) : ℝ :=
  if |x| ≤ a then V₀ else 0

noncomputable def schrodingerOp (hbar m a V₀ : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv φ) x +
    (barrierPotential a V₀ x : ℂ) * φ x

def IsTestFun (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 φ ∧ HasCompactSupport φ

theorem main :
    (∀ (hbar m a V₀ E : ℝ), 0 < hbar → 0 < m → 0 < a → 0 < E →
      let k : ℝ := Real.sqrt (2 * m * E) / hbar
      ∃ (t r : ℂ) (ψp ψm : ℝ → ℂ),
        (∀ x, ψm x = ψp (-x)) ∧
        ContDiff ℝ 1 ψp ∧ ContDiff ℝ 1 ψm ∧
        (∀ x, x ≠ -a → x ≠ a →
          DifferentiableAt ℝ (deriv ψp) x ∧
          schrodingerOp hbar m a V₀ ψp x = (E : ℂ) * ψp x) ∧
        (∀ x, x ≠ -a → x ≠ a →
          DifferentiableAt ℝ (deriv ψm) x ∧
          schrodingerOp hbar m a V₀ ψm x = (E : ℂ) * ψm x) ∧
        (∀ x, x < -a → ψp x = exp (I * k * x) + r * exp (-I * k * x)) ∧
        (∀ x, a < x → ψp x = t * exp (I * k * x)) ∧
        (∀ φ : ℝ → ℂ, IsTestFun φ →
          ∫ x, ψp x * schrodingerOp hbar m a V₀ φ x = (E : ℂ) * ∫ x, ψp x * φ x) ∧
        (∀ φ : ℝ → ℂ, IsTestFun φ →
          ∫ x, ψm x * schrodingerOp hbar m a V₀ φ x = (E : ℂ) * ∫ x, ψm x * φ x) ∧
        ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1 ∧
        t * starRingEnd ℂ r + r * starRingEnd ℂ t = 0 ∧
        (V₀ = 0 → t = 1 ∧ r = 0 ∧ ∀ x, ψp x = exp (I * k * x))) ∧
    (∀ (hbar m a V₀ : ℝ), 0 < hbar → 0 < m → 0 < a → 0 ≤ V₀ →
      ∀ φ : ℝ → ℂ, IsTestFun φ → (∃ x, φ x ≠ 0) →
        0 < (∫ x, starRingEnd ℂ (φ x) * schrodingerOp hbar m a V₀ φ x).re) := by
  sorry

end OMA.S_mo_392274
