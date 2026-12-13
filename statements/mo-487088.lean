import Mathlib

/-!
# Möbius sums twisted by a simple critical-line zero

Source: https://mathoverflow.net/questions/487088
Credit: @romechenko

At a simple critical-line zero, the residue of the reciprocal zeta
function gives a lower bound on the limsup of the norm on the log scale.
It also determines the coefficient if a logarithmic asymptotic exists.
A logarithmic upper bound at even one such zero implies the full Riemann
hypothesis through convergence of the shifted Dirichlet series.
-/

namespace OMA.S_mo_487088

open Filter
open scoped BigOperators

noncomputable def twistedSum (ρ : ℂ) (x : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ ρ

theorem main :
    ∀ ρ : ℂ, ρ.re = 1 / 2 → riemannZeta ρ = 0 → deriv riemannZeta ρ ≠ 0 →
      (∀ C : ℝ, 0 ≤ C → C < ‖(deriv riemannZeta ρ)⁻¹‖ →
        ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ 1 < x ∧
          C * Real.log x < ‖twistedSum ρ x‖) ∧
      ((∃ C : ℝ, 0 ≤ C ∧
          ∀ᶠ x : ℕ in atTop, ‖twistedSum ρ x‖ ≤ C * Real.log x) →
        RiemannHypothesis) ∧
      (∀ L : ℂ, Tendsto (fun x : ℕ => twistedSum ρ x / (Real.log x : ℂ)) atTop (nhds L) →
        L = (deriv riemannZeta ρ)⁻¹) := by
  sorry

end OMA.S_mo_487088
